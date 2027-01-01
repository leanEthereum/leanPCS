import Lean

/-! The declarations of `VerifierCircuit.Proof.*` that are not in the dependency closure of the given roots.

Run from the package directory, with the modules built:

    lake env lean --run tools/Unused.lean ROOT...

A root is a declaration name, or `@Module` for each declaration of a module of the directory. The closure follows the
constants of the type and the value of each declaration. An auxiliary constant (equation lemma, `match`, recursor,
constructor, projection, private name) counts with the declaration that owns it.

Some modules of the directory declare the same name and no module imports both. The tool loads the modules in groups
without such a clash and keys each declaration by its module. It reads the built olean files and builds nothing. A
module without an olean, or with an import without one, is left out, and standard error names it.

The output has three sections. The first has one line for each unused declaration (module, name, kind, first line,
last line). The second has one line for each module with an unused declaration (module, declarations, unused
declarations, unused lines), sorted by unused lines. The third has the modules where no declaration is used, with the
line count of the file. A declaration of kind `syntax` is a parser, macro or elaborator, which a tactic script can use
with no term that shows it. -/

open Lean

namespace Unused

def proofDir : System.FilePath := "VerifierCircuit" / "Proof"

def proofModules : IO (Array Name) := do
  let files ← proofDir.readDir
  return files.filterMap (fun f => (f.fileName.dropSuffix? ".lean").map
    (fun stem => `VerifierCircuit.Proof ++ Name.mkSimple stem.toString)) |>.qsort Name.lt

def hasRange (env : Environment) (n : Name) : Bool :=
  (declRangeExt.find? (level := .server) env n).isSome

/-- The longest constant that is a prefix of `n`, private to `n`'s module or to `m`, or not private. -/
partial def parent? (env : Environment) (m n : Name) : Option Name :=
  let up := n.getPrefix
  let user := privateToUserName up
  let candidates := [up, user, ((privatePrefix? n).map (· ++ user)).getD .anonymous, mkPrivateNameCore m user]
  if up.isAnonymous then none else candidates.find? env.contains <|> parent? env m up

/-- The declaration with a source range that owns the constant `n` of module `m`. -/
partial def owner (env : Environment) (m n : Name) : Name :=
  match env.find? n, env.getProjectionFnInfo? n, parent? env m n with
  | some (.ctorInfo c), _, _ => owner env m c.induct
  | _, some info, _ => owner env m info.ctorName
  | _, _, some p => if hasRange env n && !isAuxRecursor env n && !isNoConfusion env n then n else owner env m p
  | _, _, none => n

def syntaxTypes : List Name :=
  [``ParserDescr, ``TrailingParserDescr, ``Macro, ``Elab.Term.TermElab, ``Elab.Tactic.Tactic,
    ``Elab.Command.CommandElab]

def kind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.defnInfo d) =>
    if Meta.isInstanceCore env n then "instance"
    else if syntaxTypes.contains d.type.getAppFn.constName then "syntax"
    else "def"
  | some (.inductInfo _) => if isStructure env n then "structure" else "inductive"
  | some (.opaqueInfo _) => "opaque"
  | some (.axiomInfo _) => "axiom"
  | some _ => "other"
  | none => "missing"

/-- The constants that `n` uses directly. -/
def uses (env : Environment) (n : Name) : NameSet :=
  match env.find? n with
  | some c@(.ctorInfo v) => c.getUsedConstantsAsSet.insert v.induct
  | some c => c.getUsedConstantsAsSet
  | none => {}

/-- A declaration and its module. -/
abbrev Key := Name × Name

/-- The facts of the declarations of the directory that the tool reads from an environment. A declaration has a
source range. A constant without one whose owner the tool does not find counts in no module. -/
structure Facts where
  owner : Std.HashMap Key Key := {}
  uses : Std.HashMap Key (Array Key) := {}
  /-- The kind and the source range of each declaration. -/
  info : Std.HashMap Key (String × DeclarationRange) := {}
  declarations : Std.HashMap Name (Array Name) := {}

/-- Adds the declarations of `mods` in `env`. -/
def Facts.add (facts : Facts) (env : Environment) (mods : Array Name) (inProof : Name → Bool) : Facts := Id.run do
  let moduleOf (n : Name) : Name := env.header.moduleNames[(env.getModuleIdxFor? n).get!]!
  let mut facts := facts
  for m in mods do
    let mut declarations : NameSet := {}
    for c in env.header.moduleData[(env.header.moduleNames.idxOf? m).get!]!.constNames do
      let o := Unused.owner env m c
      facts := { facts with
        owner := facts.owner.insert (m, c) (moduleOf o, o)
        uses := facts.uses.insert (m, c) ((Unused.uses env c).toArray.filter inProof |>.map fun u => (moduleOf u, u)) }
      if let some r := declRangeExt.find? (level := .server) env o then
        if moduleOf o == m && !declarations.contains o then
          declarations := declarations.insert o
          facts := { facts with info := facts.info.insert (m, o) (Unused.kind env o, r.range) }
    facts := { facts with declarations := facts.declarations.insert m (declarations.toArray.qsort Name.lt) }
  return facts

def Facts.closure (facts : Facts) (roots : Array Key) : Std.HashSet Key := Id.run do
  let mut seen : Std.HashSet Key := {}
  let mut todo := roots.toList
  while true do
    let k :: rest := todo | break
    todo := rest
    if seen.contains k then continue
    seen := seen.insert k
    for u in facts.uses.getD k #[] do
      unless seen.contains u do todo := u :: todo
  return seen

/-- The files of each module in the search path. The packages split `LeanPCS` over several roots, and `findOLean`
takes one root for each package, so the files go to `importModules` directly. An earlier root wins. -/
def artifacts : IO (NameMap ImportArtifacts) := do
  let mut arts := {}
  for root in (← searchPathRef.get).reverse do
    unless ← root.isDir do continue
    for olean in ← root.walkDir do
      unless olean.extension == some "olean" do continue
      let parts ← #[olean, olean.addExtension "server", olean.addExtension "private"].filterM (·.pathExists)
      let ir ← #[olean.withExtension "ir.sig", olean.withExtension "ir"].filterM (·.pathExists)
      arts := arts.insert (← moduleNameOfFileName olean root) (.ofArrays #[parts, ir])
  return arts

/-- The imports of a module in the directory, and its names with the type of each theorem. -/
abbrev Header := Array Name × Array (Name × Option Expr)

/-- The header of each module of `mods` that has an olean, read from the olean files. -/
def headers (arts : NameMap ImportArtifacts) (mods : Array Name) : IO (NameMap Header) := do
  let mut out := {}
  for m in mods do
    if let some a := arts.find? m then
      let parts ← readModuleDataParts (a.oleanParts (inServer := true))
      let imports := (parts[0]?.map (·.1.imports.map (·.module))).getD #[] |>.filter mods.contains
      let names : NameMap (Option Expr) := parts.foldl (fun s p => p.1.constants.foldl (fun s c =>
        s.insert c.name (if c matches .thmInfo _ then some c.type else none)) s) {}
      out := out.insert m (imports, names.toArray)
  return out

/-- The modules whose imports in the directory all have an olean. -/
def loadable (headers : NameMap Header) : NameSet := Id.run do
  let mut ok : NameSet := {}
  let mut changed := true
  while changed do
    changed := false
    for (m, imports, _) in headers do
      if !ok.contains m && imports.all ok.contains then
        ok := ok.insert m
        changed := true
  return ok

/-- The modules of the directory that `m` imports, `m` included. -/
partial def below (headers : NameMap Header) (m : Name) (seen : NameSet := {}) : NameSet :=
  if seen.contains m then seen
  else ((headers.find? m).map (·.1)).getD #[] |>.foldl (fun s i => below headers i s) (seen.insert m)

/-- Groups of the top modules such that the modules below each group declare each name once. Equal theorems, such as
the equation lemmas that several modules make, are no clash, as in `importModules`. -/
def groups (headers : NameMap Header) (tops : Array Name) : Array (Array Name) := Id.run do
  let mut out : Array (Array Name × NameSet × NameMap (Name × Option Expr)) := #[]
  for t in tops do
    let mods := below headers t
    let names (m : Name) := ((headers.find? m).map (·.2)).getD #[]
    let clash (g : Array Name × NameSet × NameMap (Name × Option Expr)) := mods.toArray.any fun m =>
      !g.2.1.contains m && (names m).any fun (c, type) => (g.2.2.find? c).any fun (o, prior) =>
        o != m && (type.isNone || type != prior)
    let i := (out.findIdx? (!clash ·)).getD out.size
    let g := out.getD i (#[], {}, {})
    let declared := mods.toArray.filter (!g.2.1.contains ·) |>.foldl (fun s m =>
      (names m).foldl (fun s (c, type) => s.insert c (m, type)) s) g.2.2
    out := if i < out.size then out.set! i (g.1.push t, g.2.1 ++ mods, declared) else out.push (#[t], mods, declared)
  return out.map (·.1)

def lineCount (file : System.FilePath) : IO Nat :=
  return (← IO.FS.readFile file).splitOn "\n" |>.length |>.pred

end Unused

open Unused in
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let proofs ← proofModules
  let arts ← artifacts
  let headers ← headers arts proofs
  let ok := loadable headers
  let imports := proofs.filter ok.contains
  for m in proofs do
    match arts.find? m |>.bind (·.olean?) with
    | none => IO.eprintln s!"no olean, left out: {m}"
    | some olean =>
      if !ok.contains m then IO.eprintln s!"an import has no olean, left out: {m}"
      else if (← olean.metadata).modified < (← (proofDir / s!"{m.getString!}.lean").metadata).modified then
        IO.eprintln s!"stale olean: {m}"
  let imported : NameSet := imports.foldl (fun s m => s ++ (headers.get! m).1.foldl (·.insert ·) {}) {}
  let mut facts : Facts := {}
  for group in groups headers (imports.filter (!imported.contains ·)) do
    let env ← importModules (group.map ({ module := · })) {} (arts := arts)
    let inProof (n : Name) : Bool := (env.getModuleIdxFor? n).any fun i => ok.contains env.header.moduleNames[i]!
    facts := facts.add env (env.header.moduleNames.filter fun m => ok.contains m && !facts.declarations.contains m)
      inProof
  let byName : Std.HashMap Name (Array Key) := facts.uses.fold (fun s k _ => s.alter k.2 (·.getD #[] |>.push k)) {}
  for (n, ks) in byName do
    if ks.size > 1 && ks.any facts.info.contains then IO.eprintln s!"declared in {ks.size} modules: {n}"
  let mut roots := #[]
  for a in args do
    if let some m := a.dropPrefix? "@" then
      let some ds := facts.declarations[m.toString.toName]? | do
        IO.eprintln s!"root module not loaded: {m}"
        continue
      roots := roots ++ ds.map (m.toString.toName, ·)
    else
      let some ks := byName[a.toName]? | do
        IO.eprintln s!"unknown root: {a}"
        return 1
      roots := roots ++ ks
  let usedOwners : Std.HashSet Key := (facts.closure roots).fold (fun s k => s.insert (facts.owner.getD k k)) {}
  IO.println "# unused declarations: module, name, kind, first line, last line"
  let mut summary := #[]
  for m in imports do
    let ds := facts.declarations.getD m #[]
    let unused := ds.filter (fun d => !usedOwners.contains (m, d)) |>.map fun d => (d, facts.info[(m, d)]!)
    let lines := unused.foldl (fun l (_, _, r) => l + r.endPos.line - r.pos.line + 1) 0
    for (d, kind, r) in unused.qsort fun a b => a.2.2.pos.line < b.2.2.pos.line do
      IO.println s!"{m}\t{privateToUserName d}\t{kind}\t{r.pos.line}\t{r.endPos.line}"
    summary := summary.push (m, ds.size, unused.size, lines)
  IO.println "# modules: module, declarations, unused declarations, unused lines"
  for (m, n, u, l) in summary.qsort (fun a b => a.2.2.2 > b.2.2.2) do
    if u > 0 then IO.println s!"{m}\t{n}\t{u}\t{l}"
  IO.println "# dead modules: module, file lines"
  for (m, n, u, _) in summary do
    if n == u then IO.println s!"{m}\t{← lineCount (proofDir / s!"{m.getString!}.lean")}"
  return 0
