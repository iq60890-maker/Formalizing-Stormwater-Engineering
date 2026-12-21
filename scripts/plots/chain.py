"""Stage B (Chain) whole-chain figures: one black-and-white PNG per picture, formulas only.

Usage (run by scripts/check.sh from the repository root, after the export step):
    python3 scripts/plots/chain.py docs/Chain/figures

Pictures
  chain_flowchart.png           what the chain computes, rain to outlet (a flowchart, not a proof graph)
  chain_network_guarantees.png  the proved properties of the whole chain
  chain_network_reuse.png       which results of Modules 1, 3 and 6 (Stage A) the chain is built on
  chain_network_rounding.png    what computer rounding can do, stage by stage
  chain_network_benchmarks.png  the published examples and the proved results they are checked with
  chain_network_assumptions.png which assumption each guarantee needs, and which check supplies it

In the four networks taken from the code, an arrow A -> B means that the Lean statement or proof
of B uses A, directly or through helper lemmas that are not drawn (read from build/decls.json, so
the compiler, not the author, decides the arrows); arrows implied by a longer path are dropped.
The assumptions picture is read from the theorem statements and says so in its title.

Shapes (no colour): rectangle = formula or computation (definition); rounded, bold = theorem;
double border = check against a published example; dashed = result of an earlier module;
ellipse = assumption.
"""
import json
import shutil
import subprocess
import sys
from pathlib import Path

DECLS = Path("build/decls.json")
FONT = "DejaVu Sans"


def load():
    data = json.loads(DECLS.read_text())
    return {d["name"]: d for d in data["declarations"]}


# ---------------------------------------------------------------- labels (formulas, not names)
C = "Chain."
F = "Chain.FloatModel."
L = {
    # Step 1
    C + "incComposite_nonneg": "ΔQᵢ ≥ 0 at every step\n(rising rain table, valid CN)",
    C + "sum_incComposite": "Σ ΔQᵢ = Q(Pₙ)\nstep runoffs add up to the storm runoff",
    C + "incComposite_le_rain": "ΔQᵢ ≤ ΔPᵢ\nno step yields more runoff than its rain",
    C + "incSubarea_nonneg": "subarea ΔQᵢ ≥ 0 at every step",
    C + "sum_incSubarea": "Σ ΔQᵢ = Σ wₖ Q(Pₙ, CNₖ)\n(separate subareas)",
    # Step 2
    C + "composite_le_qSub": "0 ≤ P ≤ 10/(1+λ)  ⇒\nQ(P, Σwₖ CNₖ) ≤ Σ wₖ Q(P, CNₖ)",
    C + "guard_ok_cum": "GUARD ok  ⇒  at every row\ncomposite-CN runoff ≤ subarea runoff\n(every valid CN mix)",
    C + "guard_ok_running": "GUARD ok  ⇒  running totals\nΣⱼ<ᵢ ΔQᶜⱼ ≤ Σⱼ<ᵢ ΔQˢⱼ",
    C + "guard_exceeds_sharp": "GUARD exceeds  ⇒  some mix CN₁ < CN₂\ngets MORE runoff from the composite CN\n(the bound cannot be raised)",
    C + "guard_ok_iff": "GUARD ok  ⇔  the order holds\nfor every mix at every row",
    # Step 3
    C + "uhOrdinates_mem": "every ordinate 0 ≤ q(kΔt) ≤ qp",
    C + "uhVal_lipschitz": "|q(t) − q(t′)| ≤ K·qp/Tp·|t − t′|\n(K = steepest table segment)",
    C + "neh_peak": "NRCS curve: q(Tp) = qp",
    C + "neh_zero_after": "NRCS curve: q(t) = 0 for t > 5Tp",
    C + "neh_lipschitz": "NRCS curve: |Δq| ≤ 1.9·qp/Tp·|Δt|",
    # Step 4
    C + "excessOf_nonneg": "step runoff p(k) ≥ 0\n(either method)",
    C + "sum_excessOf": "Σ p(k) = D\n(the storm's runoff depth)",
    C + "convAt_nonneg": "p ≥ 0, u ≥ 0  ⇒  I(n) = Σ p(k)u(n−k) ≥ 0",
    C + "inflow_volume": "Σ Δt(Iⱼ + Iⱼ₊₁)/2 = (Σ p)·(Δt Σ u)\ninflow volume = depth × UH volume",
    C + "route_mass_balance": "pond mass balance for I = p * u\n|in − out − ΔV| ≤ Δt Σ ρ",
    C + "chain_flows_nonneg": "FLOWS NEVER NEGATIVE\nI(n) ≥ 0 and O(n) ≥ 0, rain to outlet",
    C + "rain_to_outlet": "MASS BALANCE, RAIN TO OUTLET\n|D·Vu − Σ Δt(Oⱼ + Oⱼ₊₁)/2 − (V(h_N) − V(h₀))| ≤ Δt Σ ρ",
    C + "step_peak": "one pond step: ψ, φ, Q never fall\n⇒ O₂ ≤ max(I₁, I₂, O₁) + ρ",
    C + "route_peak": "whole route: O(n) ≤ max I + max ρ",
    C + "chain_peak": "PEAK OUTFLOW ≤ PEAK INFLOW\n(+ largest residual), if Δt ≤ 2ΔV/ΔQ",
    C + "peak_needs_dt_limit": "COUNTEREXAMPLE: V = h, Q = 10h, Δt = 1\ninflow ≤ 1 but outflow 10/9\n(the Δt condition is needed)",
    C + "pondCheck_sound": "POND CHECK at the table rows  ⇒\nψ, φ, Q never fall and Q ≥ 0\nat every level in [lo, hi]",
    # links to earlier modules
    C + "qOf_real": "computed Q(P) = Module 1's Q(P)",
    C + "sOf_real": "computed S = Module 1's S = 1000/CN − 10",
    C + "incComposite_eq_incQ": "ΔQᵢ = Module 1's incremental runoff",
    C + "tpOf_real": "Tp = ΔD/2 + 0.6Tc is Module 3's",
    C + "qpOf_real": "qp = 484·A·Q/Tp is Module 3's",
    C + "convAt_real": "list sum Σ p(k)u(n−k)\n= Module 3's convolution",
    C + "uhVal": "q(t) = qp · r(t/Tp)\nr read from the table by straight lines",
    C + "runChain": "THE CHAIN RUN\nrain table → ΔQ → q(kΔt) → I(n) → pond",
    # rounding
    F + "rq_lip_x": "|Q(x) − Q(y)| ≤ |x − y|\nrainfall error not amplified",
    F + "rq_lip_S": "|Q(S) − Q(S′)| ≤ |S − S′|\nretention error not amplified",
    F + "sOf_eval_err": "rounded S = fl(fl(1000/CN) − 10)",
    F + "tpOf_eval_err": "rounded Tp within 4u·Tp",
    F + "qOf_eval_err": "RUNOFF WITH ROUNDING\n|Q̃ − Q| ≤ e_t + e_S + 8u|P − λ̃S̃|",
    F + "uh_eval_err": "UH ORDINATE WITH ROUNDING\n≤ (1+u)(e_q(1+Ke_x+e_ρ) + qp(Ke_x+e_ρ)) + u·qp",
    F + "rsum_err": "rounded sum of n terms\n≤ (1+u)ⁿ Σe + ((1+u)ⁿ − 1) Σ|a|",
    F + "conv_eval_err": "FLOOD HYDROGRAPH WITH ROUNDING\nI(n): ≤ (1+u)ⁿ⁺¹ Σ[product errors]\n+ ((1+u)ⁿ⁺¹ − 1) Σ|p·u|",
    F + "rhs_eval_err_in": "pond known side (I₁+I₂)/2 + φ\nwith inexact inflow",
    F + "rounded_vs_exact_run": "FLOAT ROUTE vs EXACT ROUTE\n|ψ(h̃_N) − ψ(g_N)| ≤ Σ(ρ̃/(1−u) + η + η_r + σ)\n|ΔO| ≤ 2 × that",
    F + "mul_eval_err": "rounded product of\ninexact numbers",
    F + "add_eval_err": "rounded sum of\ninexact numbers",
    # benchmarks
    C + "ex161_col3": "NEH Ex 16-1, Table 16-3\n20 of 21 runoff rows match (0.01 in);\n4.8 h: exact 2.5294, printed 2.54",
    C + "ex161_exact": "Ex 16-1 step runoffs: all ≥ 0,\nΣ = Q(5.00) = 3.3681 in, within 0.012 in",
    C + "ex161_guard": "Ex 16-1, 5.00 in: guard ok\n(bound 25/3 = 8.33 in)",
    C + "ha100_ok": "Heavenly Acres, 7.49 in (100-yr):\nok, composite ≤ subarea at all 21 rows",
    C + "ha1000_exceeds": "Heavenly Acres, 9.62 in (1000-yr):\nexceeds; order reversed in rows 18-20",
    C + "ex161_close": "Ex 16-1, Table 16-4(a): 27 UH ordinates\nwithin 4.9 ft³/s (0.34% of peak)",
    C + "ex161_volume": "Ex 16-1 UH volume 2,972.3 ft³/s·h\n= one inch + 0.13%",
    C + "ex161_flood": "Ex 16-1, Table 16-4(d): 46 ordinates\nwithin 7.13 ft³/s; peak 2,351.8 vs 2,356",
    C + "ex171_chain_solver": "NEH Ex 17-1 through the chain's solver:\n19 outflows within 0.85 ft³/s",
    C + "ex172_pondCheck": "NEH Ex 17-2 reservoir passes the\npond check at Δt = 0.5 and 0.1 day",
    C + "e2e_pondCheck": "end to end: reservoir passes\nthe pond check at Δt = 0.3 h",
    C + "e2e_check": "END TO END: Ex 16-1 storm → Ex 17-2 reservoir\nO ≥ 0, peak 140.5 ft³/s at 9.6 h;\n10,011.00 = 1,232.40 out + 8,778.60 stored",
    C + "e2e_peak": "end to end: O ≤ inflow peak,\nderived from the theorem",
    C + "incComposite": "ΔQᵢ = Q(Pᵢ₊₁) − Q(Pᵢ)",
    C + "guard": "guard: P(1+λ) ≤ 10 ?",
    C + "convAt": "I(n) = Σₖ p(k)·u(n−k)",
    C + "pondCheck": "pond check at the table rows",
    C + "cumComposite": "cumulative runoff Q(Pᵢ)\nat every row (composite CN)",
    # earlier modules (dashed)
    "NRCS.Q": "Module 1: Q = (P − λS)²/(P − λS + S)",
    "NRCS.S": "Module 1: S = 1000/CN − 10",
    "NRCS.incQ": "Module 1: incremental runoff\nQ(Pᵢ₊₁) − Q(Pᵢ)",
    "NRCS.incQ_le_incP": "Module 1: ΔQᵢ ≤ ΔPᵢ",
    "NRCS.Q_mono_P": "Module 1: more rain, more runoff",
    "NRCS.composite_CN_le": "Module 1 (Step 7b): P ≤ 10/(1+λ)  ⇒\ncomposite-CN runoff ≤ area-weighted runoff",
    "NRCS.composite_CN_gt_exists": "Module 1 (Step 7b): P > 10/(1+λ)  ⇒\nsome mix reverses the order",
    "UH.conv": "Module 3: convolution\nI(n) = Σ p(k)u(n−k)",
    "UH.conv_nonneg": "Module 3: p, u ≥ 0 ⇒ I ≥ 0",
    "UH.sum_conv_eq_mul": "Module 3: Σ I = (Σ p)(Σ u)",
    "UH.timeToPeakTc": "Module 3: Tp = ΔD/2 + 0.6Tc",
    "UH.peak484": "Module 3: qp = 484·A·Q/Tp",
    "UH.volume": "Module 3: UH volume Δt Σ u",
    "Routing.Table.lookup": "Stage A: table lookup\n(straight lines between rows)",
    "Routing.Table.seg_lipschitz": "Stage A: a table reading changes\nat most (steepest slope) × Δx",
    "Routing.Table.validate_ok": "Stage A: a validated table has\nrising x and checked rows",
    "Routing.Solver.route": "Stage A: pond route, eq. 17-3\nψ(h₂) = (I₁+I₂)/2 + φ(h₁), bisection",
    "Routing.Solver.route_ok": "Stage A: every routed level satisfies\neq. 17-3 within its residual ρ",
    "Routing.Solver.approx_mass_balance": "Stage A: |in − out − ΔV| ≤ Δt Σ ρ",
    "Routing.Solver.psi_diff_le": "Stage A: two routes never drift apart\n(errors carried, not enlarged)",
    "Routing.Solver.Q_sub_le": "Stage A: |ΔQ| ≤ 2|Δψ|",
    "Routing.Pond.psi_eq_phi_add": "Stage A: ψ = φ + Q",
    "Routing.FloatModel.Rounded": "Stage A: rounding model\nfl(x) = x(1+δ), |δ| ≤ u = 2⁻⁵³",
    "Routing.FloatModel.rounded_step_resid'": "Stage A: a rounded bisection\nstep is still certified",
    "Routing.FloatModel.round_err": "Stage A: rounding an\ninexact result",
    "Routing.FloatModel.five_factor": "Stage A: five roundings ≤ 6u",
    "UH.floodList": "Module 3: printed Table 16-4(d)",
    "UH.uhList": "Module 3: printed Table 16-4(a)",
    "Routing.ex171Out": "Stage A: printed Table 17-7",
    "Routing.ex172E": "Stage A: Ex 17-2 reservoir\n(Table 17-11)",
}


def esc(s):
    return s.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n")


def compressed_edges(decls, nodes):
    """A -> B for A, B in `nodes` when B uses A directly or only through undrawn Chain helpers."""
    edges = set()
    for b in nodes:
        seen, stack = set(), list(decls[b]["deps"])
        while stack:
            d = stack.pop()
            if d in seen or d == b:
                continue
            seen.add(d)
            if d in nodes:
                edges.add((d, b))
            elif d.startswith("Chain.") and d in decls:
                stack.extend(decls[d]["deps"])
    # drop arrows implied by a longer path
    succ = {n: {b for a, b in edges if a == n} for n in nodes}

    def reach(a, b):
        stack, seen = [x for x in succ[a] if x != b], set()
        while stack:
            x = stack.pop()
            if x == b:
                return True
            if x not in seen:
                seen.add(x)
                stack.extend(succ[x])
        return False

    return {(a, b) for a, b in edges if not reach(a, b)}


def node_attrs(decls, n, bench):
    lab = esc(L[n])
    if not n.startswith("Chain."):
        return f'shape=box, style=dashed, fontsize=10, label="{lab}"'
    if n in bench:
        return f'shape=box, peripheries=2, label="{lab}"'
    if decls[n]["kind"] == "theorem":
        return f'shape=box, style="rounded,bold", penwidth=1.8, label="{lab}"'
    return f'shape=box, label="{lab}"'


HEAD = ('bgcolor="white"; pad=0.3; nodesep=0.35; ranksep=0.55; '
        f'fontname="{FONT}"; labelloc=t; fontsize=18;')
NODE = f'node [fontname="{FONT}", fontsize=11, color=black, fontcolor=black, penwidth=1.2];'
EDGE = 'edge [color=black, arrowsize=0.7];'
KEY = ("Arrow A → B: the Lean proof of B uses A (read from the compiled code).\n"
       "Rectangle = formula · rounded bold = theorem · double = published example · "
       "dashed = earlier module")


def render(dot_text, out_png, unflatten=True):
    src = dot_text.encode()
    if unflatten and shutil.which("unflatten"):
        src = subprocess.run(["unflatten", "-l", "3", "-f"], input=src, check=True,
                             capture_output=True).stdout
    subprocess.run(["dot", "-Tpng", "-Gdpi=150", "-o", str(out_png)], input=src, check=True)


def network(decls, out, fname, title, nodes, bench=(), rankdir="LR", clusters=None):
    nodes = [n for n in nodes if n in decls]
    missing = [n for n in nodes if n not in L]
    if missing:
        raise SystemExit(f"no label for {missing}")
    E = compressed_edges(decls, set(nodes))
    g = ["digraph G {", HEAD, f"rankdir={rankdir};",
         f'label="{esc(title)}\\n{esc(KEY)}";', NODE, EDGE]
    placed = set()
    for i, (cname, members) in enumerate((clusters or {}).items()):
        g.append(f'subgraph cluster_{i} {{ label="{esc(cname)}"; fontsize=13; style=dotted; color=black;')
        for n in members:
            if n in nodes:
                g.append(f'"{n}" [{node_attrs(decls, n, bench)}];')
                placed.add(n)
        g.append("}")
    for n in nodes:
        if n not in placed:
            g.append(f'"{n}" [{node_attrs(decls, n, bench)}];')
    for a, b in sorted(E):
        style = "dashed" if not a.startswith("Chain.") else "solid"
        g.append(f'"{a}" -> "{b}" [style={style}];')
    g.append("}")
    render("\n".join(g), out / f"{fname}.png", unflatten=False)
    return E


# ---------------------------------------------------------------- the pictures
def flowchart(out):
    """What the chain computes (follows runChain). Inputs: plain text; computations: boxes;
    checks that can refuse: diamonds-as-boxes with a bold border; outputs: rounded."""
    g = ["digraph G {", HEAD, "rankdir=TB;",
         'label="Stage B: rain to outlet, what one run computes (NEH 630 Ch. 16 and 17)\\n'
         'Plain text = input · rectangle = formula · rounded = output · bold = check\\n'
         '(the rainfall and unit-hydrograph checks stop the run; the guard and the pond check only report)";', NODE, EDGE]
    inputs = {
        "in_rain": "rainfall table P₀ = 0 ≤ P₁ ≤ … ≤ Pₙ (in)\nat steps of ΔD (h)",
        "in_ws": "land covers (wₖ, CNₖ), λ",
        "in_uh": "area A (mi²), Tc (h), PRF = 484,\nNRCS table (t/Tp, q/qp)",
        "in_pond": "pond: V(h) (ft³/s·h), Q(h) (ft³/s),\nlevels lo ≤ h₀ ≤ hi",
    }
    for k, v in inputs.items():
        g.append(f'"{k}" [shape=plaintext, label="{esc(v)}"];')
    boxes = {
        "chk_rain": ("bold", "CHECK the rainfall table\nnot empty, starts ≥ 0, never falls"),
        "s": ("", "S = 1000/CN − 10,  Iₐ = λS"),
        "q": ("", "Q(P) = (P − λS)²/(P − λS + S) if P > λS, else 0"),
        "dq": ("", "step runoff  p(k) = Q(Pₖ₊₁) − Q(Pₖ)\ncomposite CN_c = Σ wₖCNₖ  or  subareas Σ wₖ Q(P, CNₖ)"),
        "guard": ("bold", "GUARD  P(1 + λ) ≤ 10 ?\n(P = storm depth, last row)"),
        "tp": ("", "Tp = ΔD/2 + 0.6 Tc,   qp = 484·A/Tp per inch"),
        "chk_uh": ("bold", "CHECK unit-hydrograph input\nTp > 0, Δt > 0, table starts at t = 0"),
        "uh": ("", "unit hydrograph  u(j) = qp · r(jΔt/Tp)\nr read from the table by straight lines"),
        "conv": ("", "flood hydrograph (pond inflow)\nI(n) = Σₖ≤ₙ p(k) · u(n − k)"),
        "chk_pond": ("bold", "POND CHECK, run before routing\nψ, φ, Q never fall; Q ≥ 0  (Δt ≤ 2ΔV/ΔQ)\nif it passes, the peak and mass-balance theorems apply"),
        "route": ("", "pond step (eq. 17-3), solved for h₂ by bisection\nV(h₂)/Δt + Q(h₂)/2 = (I₁ + I₂)/2 + V(h₁)/Δt − Q(h₁)/2"),
    }
    for k, (st, v) in boxes.items():
        extra = ', style=bold, penwidth=2.2' if st else ''
        g.append(f'"{k}" [shape=box{extra}, label="{esc(v)}"];')
    outs = {
        "o_flag": "ok / exceeds, with P and 10/(1+λ)",
        "o_hyd": "inflow I(t), outflow O(t), level h(t),\npeak outflow, peak level, residual ρ of every step",
        "o_err": "or: the first stage that refused, and why\n(never a made-up number)",
    }
    for k, v in outs.items():
        g.append(f'"{k}" [shape=box, style=rounded, label="{esc(v)}"];')
    for a, b in [("in_rain", "chk_rain"), ("chk_rain", "dq"), ("in_ws", "s"), ("s", "q"),
                 ("q", "dq"), ("in_rain", "guard"), ("in_ws", "guard"), ("guard", "o_flag"),
                 ("in_uh", "tp"), ("tp", "chk_uh"), ("chk_uh", "uh"), ("in_uh", "uh"),
                 ("dq", "conv"), ("uh", "conv"), ("conv", "route"), ("in_pond", "chk_pond"),
                 ("chk_pond", "route"), ("route", "o_hyd")]:
        g.append(f'"{a}" -> "{b}";')
    for a in ("chk_rain", "chk_uh", "route"):
        g.append(f'"{a}" -> "o_err" [style=dashed, label=" refuses", fontsize=9, fontname="{FONT}"];')
    g.append('{rank=same; "in_rain"; "in_ws"; "in_uh"; "in_pond";}')
    g.append("}")
    render("\n".join(g), out / "chain_flowchart.png", unflatten=False)


def assumptions(out):
    """Assumption -> guarantee, read from the theorem statements (hypotheses), and
    check -> assumption where a proved check supplies the hypothesis."""
    A = {
        "a_rain": "rainfall table never falls,\nstarts at 0",
        "a_mix": "valid CN mix: wₖ ≥ 0, Σwₖ = 1,\n0 < CNₖ ≤ 100",
        "a_lam": "λ ≥ 0 (the guard result\nalso needs λ < 1)",
        "a_P": "storm depth P ≤ 10/(1+λ)",
        "a_duh": "NRCS table: times rise from (0, 0),\nratios in [0, 1]; A, PRF ≥ 0",
        "a_psi": "ψ = V/Δt + Q/2 never falls",
        "a_phi": "φ = V/Δt − Q/2 never falls\n(Δt ≤ 2ΔV/ΔQ)",
        "a_Q0": "outflow Q(h) ≥ 0",
        "a_Q": "outflow Q(h) never falls",
        "a_V": "storage V(h) never falls",
        "a_long": "route runs until the flood\nhydrograph has ended",
        "a_round": "rounding model: fl(x) = x(1+δ), |δ| ≤ 2⁻⁵³\n(IEEE double, no overflow)",
    }
    G = {
        "g_neg": "FLOWS NEVER NEGATIVE\nI ≥ 0, O ≥ 0",
        "g_mass": "MASS BALANCE, RAIN TO OUTLET\nwithin Δt Σ ρ",
        "g_peak": "PEAK OUTFLOW ≤ PEAK INFLOW\n(+ largest residual)",
        "g_guard": "composite-CN runoff ≤ subarea runoff\nat every row, every mix (VOLUME only)",
        "g_float": "computer result within a proved\nbound of the exact result",
    }
    K = {
        "k_rain": "rainfall table check\n(run refuses a bad table)",
        "k_guard": "storm-depth guard\n(ok / exceeds)",
        "k_neh": "NRCS Table 16-2 checked:\n51 rows, ratios in [0, 1]",
        "k_pond": "pond check at the table rows\n(proved sound on all of [lo, hi])",
        "k_riser": "Stage A: storage from Module 4 and\nriser from Module 5 ⇒ V and ψ rise",
        "k_test": "not proved: assumed of the hardware;\nFloat test runs agree with it",
    }
    needs = {
        "g_neg": ["a_rain", "a_mix", "a_duh", "a_psi", "a_Q0"],
        "g_mass": ["a_rain", "a_mix", "a_lam", "a_duh", "a_psi", "a_long"],
        "g_peak": ["a_psi", "a_phi", "a_Q"],
        "g_guard": ["a_rain", "a_mix", "a_lam", "a_P"],
        "g_float": ["a_round", "a_V", "a_Q"],
    }
    supplies = {
        "k_rain": ["a_rain"], "k_guard": ["a_P"], "k_neh": ["a_duh"],
        "k_pond": ["a_psi", "a_phi", "a_Q", "a_Q0"], "k_riser": ["a_psi", "a_V"],
        "k_test": ["a_round"],
    }
    g = ["digraph G {", HEAD, "rankdir=LR; ranksep=1.1;",
         'label="Stage B: which assumption each guarantee needs (read from the theorem statements)\\n'
         'Left: checks that supply an assumption (dashed arrow) · middle: assumptions (ellipses) · '
         'right: guarantees (rounded bold)";', NODE, EDGE]
    for k, v in K.items():
        g.append(f'"{k}" [shape=box, label="{esc(v)}"];')
    for k, v in A.items():
        g.append(f'"{k}" [shape=ellipse, label="{esc(v)}"];')
    for k, v in G.items():
        g.append(f'"{k}" [shape=box, style="rounded,bold", penwidth=1.8, label="{esc(v)}"];')
    for k, vs in supplies.items():
        for v in vs:
            g.append(f'"{k}" -> "{v}" [style=dashed];')
    for k, vs in needs.items():
        for v in vs:
            g.append(f'"{v}" -> "{k}";')
    g.append("}")
    render("\n".join(g), out / "chain_network_assumptions.png", unflatten=False)


def main():
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/Chain/figures")
    out.mkdir(parents=True, exist_ok=True)
    if not shutil.which("dot"):
        print("  (graphviz `dot` not found; skipping Chain figures)")
        return
    decls = load()
    flowchart(out)

    network(decls, out, "chain_network_guarantees",
            "Stage B: what is proved about the whole chain, rain to outlet", [
                C + "incComposite_nonneg", C + "sum_incComposite", C + "incComposite_le_rain",
                C + "incSubarea_nonneg", C + "sum_incSubarea",
                C + "composite_le_qSub", C + "guard_ok_cum", C + "guard_ok_running",
                C + "guard_exceeds_sharp", C + "guard_ok_iff",
                C + "uhOrdinates_mem", C + "uhVal_lipschitz", C + "neh_peak", C + "neh_zero_after",
                C + "neh_lipschitz",
                C + "excessOf_nonneg", C + "sum_excessOf", C + "convAt_nonneg", C + "inflow_volume",
                C + "route_mass_balance", C + "chain_flows_nonneg", C + "rain_to_outlet",
                C + "step_peak", C + "route_peak", C + "chain_peak", C + "peak_needs_dt_limit",
                C + "pondCheck_sound",
            ])

    network(decls, out, "chain_network_reuse",
            "Stage B is built on the earlier modules: the chain's formulas ARE theirs", [
                C + "qOf_real", C + "sOf_real", C + "incComposite_eq_incQ", C + "incComposite_le_rain",
                C + "composite_le_qSub", C + "guard_exceeds_sharp",
                C + "tpOf_real", C + "qpOf_real", C + "uhVal", C + "uhVal_lipschitz",
                C + "convAt_real", C + "convAt_nonneg", C + "inflow_volume",
                C + "route_mass_balance", C + "chain_flows_nonneg", C + "runChain",
                "NRCS.Q", "NRCS.S", "NRCS.incQ", "NRCS.incQ_le_incP", "NRCS.composite_CN_le",
                "NRCS.composite_CN_gt_exists",
                "UH.timeToPeakTc", "UH.peak484", "UH.conv", "UH.conv_nonneg", "UH.sum_conv_eq_mul",
                "Routing.Table.lookup", "Routing.Table.seg_lipschitz", "Routing.Solver.route",
                "Routing.Solver.route_ok", "Routing.Solver.approx_mass_balance",
            ], clusters={
                "Module 1: NRCS curve number": ["NRCS.Q", "NRCS.S", "NRCS.incQ", "NRCS.incQ_le_incP",
                                                "NRCS.composite_CN_le", "NRCS.composite_CN_gt_exists"],
                "Module 3: unit hydrograph": ["UH.timeToPeakTc", "UH.peak484", "UH.conv",
                                              "UH.conv_nonneg", "UH.sum_conv_eq_mul"],
                "Module 6 / Stage A: tables and pond routing": [
                    "Routing.Table.lookup", "Routing.Table.seg_lipschitz", "Routing.Solver.route",
                    "Routing.Solver.route_ok", "Routing.Solver.approx_mass_balance"],
            })

    network(decls, out, "chain_network_rounding",
            "Stage B on computer arithmetic: what rounding can do at each stage", [
                F + "rq_lip_x", F + "rq_lip_S", F + "sOf_eval_err", F + "tpOf_eval_err",
                F + "qOf_eval_err", F + "mul_eval_err", F + "add_eval_err", F + "uh_eval_err",
                F + "rsum_err", F + "conv_eval_err", F + "rhs_eval_err_in",
                F + "rounded_vs_exact_run",
                "Routing.FloatModel.Rounded", "Routing.FloatModel.round_err",
                "Routing.FloatModel.five_factor", "Routing.FloatModel.rounded_step_resid'",
                "Routing.Solver.psi_diff_le", "Routing.Solver.Q_sub_le",
            ])

    bench = {C + n for n in ["ex161_col3", "ex161_exact", "ex161_guard", "ha100_ok",
                             "ha1000_exceeds", "ex161_close", "ex161_volume", "ex161_flood",
                             "ex171_chain_solver", "ex172_pondCheck", "e2e_pondCheck",
                             "e2e_check", "e2e_peak"]}
    network(decls, out, "chain_network_benchmarks",
            "Stage B checked against published examples (exact fractions, checked by Lean's kernel)",
            sorted(bench) + [C + "cumComposite", C + "incComposite", C + "guard", C + "uhVal", C + "convAt",
                             C + "pondCheck", C + "runChain", C + "pondCheck_sound",
                             C + "route_peak", "UH.floodList", "UH.uhList", "Routing.ex171Out",
                             "Routing.ex172E"],
            bench=bench)

    assumptions(out)


if __name__ == "__main__":
    main()
