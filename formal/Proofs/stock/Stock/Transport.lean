module

public meta import Lean

/-! # Checking a pinned proof over the local specification

The projects give their data types different names. This command substitutes local declaration names
in the pinned terms. It submits each dependent definition, inductive and theorem to Lean's kernel.
Unchanged terms outside the pin are imported normally.
-/

public meta section
namespace Stock.Transport
open Lean Elab Command

private def namespaces : List (Name × Name) :=
  [(`Rpm, `LeanPCS.Security.Rpm), (`LeanVM.Parameters.Whir, `LeanPCS.Spec.Verifier.Whir),
   (`LeanVM.Protocol.Compile, `LeanPCS.Spec.Verifier.Compile), (`LeanVM.Protocol.Verifier, `LeanPCS.Spec.Verifier),
   (`LeanVM.Protocol.KeccakHash, `LeanPCS.Spec.Keccak), (`LeanVM.Protocol.KeccakHash, `LeanPCS.Spec.Field),
   (`LeanVM.Protocol.Verifier, `LeanPCS.Spec.Field), (`LeanVM.Semantics.Keccak, `LeanPCS.Spec.Keccak.F1600),
   (`LeanVM.Semantics, `LeanPCS.Spec.Keccak), (`LeanVM.Semantics, `LeanPCS.Spec.LeanIsa),
   (`LeanVM.Parameters, `LeanPCS.Spec.Field), (`LeanVM.Parameters, `LeanPCS.Spec.LeanIsa),
   (`LeanVM.Parameters, `LeanPCS.Spec.Keccak), (`LeanVM.Arithmetization, `LeanPCS.Spec.LeanIsa),
   (`LeanVM.Protocol, `LeanPCS.Spec.Keccak), (`LeanVM, `LeanPCS.Spec.Keccak), (`LeanVM, `LeanPCS.Spec.LeanIsa)]

private def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i ↦ env.header.moduleNames[i.toNat]!).getD .anonymous

private def localName (env : Environment) (n : Name) : Option Name := do
  let m := moduleOf env n
  guard ((`Spec).isPrefixOf m || m == `Security.Probability)
  namespaces.findSome? fun (a, b) ↦ do
    guard (a.isPrefixOf n)
    let candidate := n.replacePrefix a b
    guard (env.contains candidate)
    return candidate

/-- The module roots of upstream's package. -/
private def upstream (m : Name) : Bool :=
  [`Common, `Fast, `LeanVM, `Security, `Spec].any (·.isPrefixOf m)

private def image (n : Name) := `Stock.Image ++ n

private abbrev Names := Std.HashMap Name Name

private partial def rewriteTerm (names : Names) (e : Expr) : Expr :=
  e.replace fun
    | .const n us => (names[n]?).map fun n' ↦ .const n' us
    | .proj n i b => some (.proj (names.getD n n) i (rewriteTerm names b))
    | _ => none

private abbrev Copy := StateRefT Names CoreM

/-- An exposed definition can contain a hidden proof of an index bound. Reuse it when the
type is unchanged, otherwise prove the bound on the transported data. -/
private def modelProof (ci : ConstantInfo) (cv : ConstantVal) : TermElabM Expr := do
  unless ← Meta.isProp cv.type do throwError "stock definition body unavailable: {ci.name}"
  if Kernel.isDefEqGuarded (← getEnv) {} ci.type cv.type then
    return mkConst ci.name (ci.levelParams.map Level.param)
  let proof ← `(by
    intros
    first
    | rfl
    | exact Nat.two_pow_pos _
    | apply Nat.one_lt_two_pow; rename_i h; exact Nat.ne_of_gt h.1
    | omega)
  let value ← Term.elabTermEnsuringType proof cv.type
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars value

private partial def copyDecl (src : Environment) (n : Name) : Copy Unit := do
  if (← get).contains n then return
  let m := moduleOf src n
  if !upstream m && m != `Stock.Reference then return
  if let some loc := localName src n then
    modify (·.insert n loc)
    return
  let some ci := src.find? n | throwError "stock source declaration missing: {n}"
  if (← getEnv).contains (image n) then
    modify (·.insert n (image n))
    return
  if let .recInfo v := ci then
    for i in v.all do copyDecl src i
    return
  if let .ctorInfo v := ci then
    copyDecl src v.induct
    return
  modify (·.insert n (image n))
  if let .inductInfo v := ci then
    let mut types := []
    for i in v.all do
      let ind := (← getConstInfoInduct i)
      modify (·.insert i (image i))
      modify (·.insert (mkRecName i) (mkRecName (image i)))
      for c in ind.ctors do modify (·.insert c (image c))
    for i in v.all do
      let ind := (← getConstInfoInduct i)
      let mut ctors := []
      for dep in ind.type.getUsedConstants do copyDecl src dep
      for c in ind.ctors do
        let ctor := (← getConstInfoCtor c)
        for dep in ctor.type.getUsedConstants do copyDecl src dep
        ctors := ctors ++ [⟨image c, rewriteTerm (← get) ctor.type⟩]
      types := types ++ [⟨image i, rewriteTerm (← get) ind.type, ctors⟩]
    addDecl (.inductDecl v.levelParams v.numParams types false)
    return
  for dep in ci.getUsedConstantsAsSet do copyDecl src dep
  let sub := rewriteTerm (← get)
  let cv := { ci.toConstantVal with name := image n, type := sub ci.type }
  let decl ← match ci with
    | .defnInfo d => pure <| .defnDecl { d with toConstantVal := cv, value := sub d.value, all := [cv.name] }
    | .thmInfo t => pure <| .thmDecl { t with toConstantVal := cv, value := sub t.value, all := [cv.name] }
    | .opaqueInfo o => pure <| .opaqueDecl { o with toConstantVal := cv, value := sub o.value, all := [cv.name] }
    | .axiomInfo _ =>
      -- Only the specification needs index proofs. Require the pinned proof bodies elsewhere.
      unless (`Spec).isPrefixOf m do throwError "stock proof body unavailable: {n} from {m}"
      let value ← (modelProof ci cv).run'.run'
      pure <| .thmDecl { toConstantVal := cv, value }
    | _ => throwError "stock proof body unavailable: {n} from {m}"
  addDecl decl (forceExpose := true)

elab "stock_transport " ids:ident+ : command => liftCoreM do
  let src ← getEnv
  let _ ← (ids.forM fun id ↦ copyDecl src id.getId).run {}
  pure ()

private partial def checkModel (src : Environment) (n : Name) :
    StateRefT (Std.HashSet Name) Copy Unit := do
  if (← get).contains n then return
  let m := moduleOf src n
  unless (`Spec).isPrefixOf m || (`Security).isPrefixOf m do return
  modify (·.insert n)
  let some ci := src.find? n | throwError "stock model declaration missing: {n}"
  let deps := match ci with
    | .defnInfo _ | .opaqueInfo _ => ci.getUsedConstantsAsSet
    | _ => ci.type.getUsedConstantsAsSet
  for dep in deps do checkModel src dep
  if let .inductInfo ind := ci then
    for ctor in ind.ctors do checkModel src ctor
  let some loc := localName src n | return
  for dep in deps do liftM (m := Copy) (copyDecl src dep)
  let names ← liftM (m := Copy) get
  let some localInfo := src.find? loc | throwError "stock model target missing: {loc}"
  let env ← getEnv
  unless Kernel.isDefEqGuarded env {} (rewriteTerm names ci.type) localInfo.type do
    throwError "stock model type differs: {n} and {loc}"
  match ci, localInfo with
  | .defnInfo d, .defnInfo _ =>
    let localConst := mkConst loc (ci.levelParams.map Level.param)
    unless Kernel.isDefEqGuarded env {} (rewriteTerm names d.value) localConst do
      throwError "stock model value differs: {n} and {loc}"
  | .inductInfo a, .inductInfo b =>
    unless a.ctors.map (fun c ↦ (localName src c).getD .anonymous) == b.ctors do
      throwError "stock model constructors differ: {n} and {loc}"
  | .ctorInfo a, .ctorInfo b =>
    unless a.cidx == b.cidx do throwError "stock model constructor index differs: {n}"
  | .recInfo _, .recInfo _ | .thmInfo _, .thmInfo _ => pure ()
  | .axiomInfo _, .axiomInfo _ =>
    -- A plain import omits theorem bodies. Their types were compared above. Definitions must still be exposed.
    unless ← (Meta.isProp localInfo.type).run' do throwError "stock model definition body unavailable: {n}"
  | _, _ => throwError "stock model declaration kind differs: {n} and {loc}"

/-- Check the computational definitions reused from the chain against their pinned bodies. -/
elab "stock_check_model " ids:ident+ : command => liftCoreM do
  let src ← getEnv
  let _ ← ((ids.forM fun id ↦ checkModel src id.getId).run {}).run {}
  pure ()

end Stock.Transport
end
