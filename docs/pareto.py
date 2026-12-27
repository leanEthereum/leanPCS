# Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
"""The recursion's prover-time / gas frontier (docs/pareto.md) as an SVG, without dependencies.

`python3 -I docs/pareto.py docs/pareto.csv docs/pareto.svg "<machine>"`, the machine named in the caption. The CSV's
columns: `label,kind,seconds,gas,pos`, `kind` `deployed` or `prototype`, `pos` where the label goes (`ne`, `nw`, `se`,
`sw`; empty: `ne`); the points that no other point beats in both time and gas are joined by the frontier.
"""

import csv
import math
import sys

W, H = 760, 500
LEFT, RIGHT, TOP, BOTTOM = 84, 24, 72, 64
SURFACE, INK, INK2, GRID = "#ffffff", "#191919", "#666666", "#e6e6e6"
COLOR = {"deployed": "#257de0", "prototype": "#f47230"}
NAME = {"deployed": "deployed (2.a, 2.b)", "prototype": "prototype"}


def nice_step(span, ticks):
    raw = span / ticks
    mag = 10 ** len(str(int(raw))) / 10 if raw >= 1 else 0.1
    while mag > raw:
        mag /= 10
    for m in (1, 2, 2.5, 5, 10):
        if m * mag >= raw:
            return m * mag
    return 10 * mag


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def main(src, out, machine):
    rows = [dict(r, seconds=float(r["seconds"]), gas=float(r["gas"])) for r in csv.DictReader(open(src))]
    xs, ys = [r["seconds"] for r in rows], [r["gas"] / 1000 for r in rows]
    xstep = nice_step(max(xs), 6)
    xmax = xstep * (int(max(xs) * 1.08 / xstep) + 1)
    # Gas on a logarithmic scale (it spans more than a decade), ticks at 1, 2, 5 times a power of ten (in K).
    ymin, ymax = min(ys) / 1.6, max(ys) * 1.25
    yticks = [m * 10**e for e in range(0, 5) for m in (1, 2, 5) if ymin <= m * 10**e <= ymax]
    pw, ph = W - LEFT - RIGHT, H - TOP - BOTTOM
    X = lambda v: LEFT + v / xmax * pw
    Y = lambda v: TOP + ph - (math.log(v) - math.log(ymin)) / (math.log(ymax) - math.log(ymin)) * ph
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" '
         f'font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif" font-size="12">',
         f'<rect width="{W}" height="{H}" fill="{SURFACE}"/>',
         f'<text x="{LEFT}" y="22" font-size="15" font-weight="600" fill="{INK}">The recursion at 8 signatures: '
         f'prover time against gas</text>',
         f'<text x="{LEFT}" y="40" fill="{INK2}">Prover time: the proofs from the trace plus the aggregation of their '
         f'openings ({esc(machine)}, 8 threads).</text>',
         f'<text x="{LEFT}" y="56" fill="{INK2}">Gas: what the proof frame pays (the larger of standard and floor, '
         f'plus PCS_GAS).</text>']
    t = 0.0
    while t <= xmax + 1e-9:
        o.append(f'<line x1="{X(t):.1f}" y1="{TOP}" x2="{X(t):.1f}" y2="{TOP + ph}" stroke="{GRID}"/>')
        o.append(f'<text x="{X(t):.1f}" y="{TOP + ph + 18}" text-anchor="middle" fill="{INK2}">{t:g}</text>')
        t += xstep
    for g in yticks:
        o.append(f'<line x1="{LEFT}" y1="{Y(g):.1f}" x2="{LEFT + pw}" y2="{Y(g):.1f}" stroke="{GRID}"/>')
        o.append(f'<text x="{LEFT - 8}" y="{Y(g) + 4:.1f}" text-anchor="end" fill="{INK2}">{g:g}K</text>')
    o.append(f'<line x1="{LEFT}" y1="{TOP + ph}" x2="{LEFT + pw}" y2="{TOP + ph}" stroke="{INK2}"/>')
    o.append(f'<text x="{LEFT + pw / 2}" y="{H - 18}" text-anchor="middle" fill="{INK}">prover time (s)</text>')
    o.append(f'<text transform="translate(20 {TOP + ph / 2}) rotate(-90)" text-anchor="middle" fill="{INK}">'
             f'gas paid (log scale)</text>')
    # The frontier: the points no other point beats in both coordinates, by time.
    def beaten(r):
        return any(q is not r and q["seconds"] <= r["seconds"] and q["gas"] <= r["gas"] for q in rows)

    front = sorted((r for r in rows if not beaten(r)), key=lambda r: r["seconds"])
    path = " ".join(f'{X(r["seconds"]):.1f},{Y(r["gas"] / 1000):.1f}' for r in front)
    o.append(f'<polyline points="{path}" fill="none" stroke="{INK2}" stroke-width="2" stroke-dasharray="4 4"/>')
    for r in rows:
        cx, cy = X(r["seconds"]), Y(r["gas"] / 1000)
        o.append(f'<circle cx="{cx:.1f}" cy="{cy:.1f}" r="5" fill="{COLOR[r["kind"]]}" stroke="{SURFACE}" '
                 f'stroke-width="2"><title>{esc(r["label"])}: {r["seconds"]:.2f} s, {int(r["gas"]):,} gas</title>'
                 f'</circle>')
        pos = r.get("pos") or "ne"
        dx, anchor = (9, "start") if pos[1] == "e" else (-9, "end")
        dy = -7 if pos[0] == "n" else 22
        o.append(f'<text x="{cx + dx:.1f}" y="{cy + dy:.1f}" text-anchor="{anchor}" fill="{INK}">{esc(r["label"])}</text>')
        o.append(f'<text x="{cx + dx:.1f}" y="{cy + dy + 15:.1f}" text-anchor="{anchor}" fill="{INK2}">'
                 f'{r["seconds"]:.2f} s, {int(r["gas"]):,} gas</text>')
    lx = LEFT + pw - 190
    for k, kind in enumerate(("deployed", "prototype")):
        o.append(f'<circle cx="{lx}" cy="{TOP + 12 + 18 * k}" r="5" fill="{COLOR[kind]}"/>')
        o.append(f'<text x="{lx + 10}" y="{TOP + 16 + 18 * k}" fill="{INK}">{NAME[kind]}</text>')
    o.append(f'<line x1="{lx - 6}" y1="{TOP + 48}" x2="{lx + 6}" y2="{TOP + 48}" stroke="{INK2}" stroke-width="2" '
             f'stroke-dasharray="4 4"/>')
    o.append(f'<text x="{lx + 10}" y="{TOP + 52}" fill="{INK}">frontier</text>')
    o.append("</svg>")
    open(out, "w").write("\n".join(o) + "\n")


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2], sys.argv[3])
