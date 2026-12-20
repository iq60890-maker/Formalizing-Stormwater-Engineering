"""Figures for the weirs and orifices module (docs/Outlets/figures/).

Each function mirrors a Lean definition in StormwaterLean/Outlets/ and each figure names the
theorems it illustrates. PNG only, one graph per image.

Usage:  python3 scripts/plots/outlets.py [output_dir]
"""
import math
import sys
from pathlib import Path

import numpy as np

from style import SERIES, TEXT_2, caption, plt
from style import save as _save


def save(fig, out, name):
    _save(fig, out, name, formats=("png",))


G = 32.2  # ft/s², as in EFH Ch. 3


# --- the formulas, exactly as defined in Lean ---------------------------------
def orificeQ(Cd, a, g, h):
    return Cd * a * np.sqrt(2 * g * h)


def weirQ(Cw, L, H):
    return Cw * L * np.power(H, 1.5)


def transitionHead(Cw, L, Cd, a, g):
    return Cd * a * math.sqrt(2 * g) / (Cw * L)


def contractedQ(L, H):
    return 3.33 * np.power(H, 1.5) * (L - 0.2 * H)


def villemonte(r):
    return np.power(1 - np.power(r, 1.5), 0.385)


def vnotchEFH(H):
    return 2.52 * np.power(H, 2.47)


# --- figures -------------------------------------------------------------------
def fig_riser(out):
    # Illustrative riser (not a published example): 2-ft circular crest, C_w = 3.33 on the
    # circumference, the same 2-ft opening as an orifice with C_d = 0.6.
    D, Cw, Cd = 2.0, 3.33, 0.6
    L, a = math.pi * D, math.pi * D ** 2 / 4
    hs = transitionHead(Cw, L, Cd, a, G)
    h = np.linspace(0, 3, 400)
    W, O = weirQ(Cw, L, h), orificeQ(Cd, a, G, h)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(h, W, color=SERIES[0], ls="--", lw=1.5, label="weir capacity  C_w L h^{3/2}")
    ax.plot(h, O, color=SERIES[1], ls="--", lw=1.5, label="orifice capacity  C_d a √(2gh)")
    ax.plot(h, np.minimum(W, O), color="#191919", lw=2.5, label="governing discharge (smaller)")
    ax.axvline(hs, color=TEXT_2, lw=1, ls=":")
    ax.text(hs + 0.04, 5, f"h* = C_d a √(2g)/(C_w L) = {hs:.2f} ft", color=TEXT_2, fontsize=9)
    ax.set_xlabel("head above riser crest h (ft)")
    ax.set_ylabel("discharge (ft³/s)")
    ax.set_title("Riser: weir control below h*, orifice control above")
    ax.legend(loc="upper left")
    caption(ax, "Illustrative riser: 2-ft diameter, C_w = 3.33, C_d = 0.6, g = 32.2 ft/s². "
            "Lean: control_riser, weir_eq_orifice_iff,\ncontrol_riser_strictMonoOn, "
            "control_riser_continuousOn (Outlets/Stages.lean).")
    save(fig, out, "outlets_riser_control")


def fig_contracted(out):
    L = 1.0
    H = np.linspace(0, 6, 500)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(H, weirQ(3.33, L, H), color=SERIES[0], lw=1.5, ls="--",
            label="no contractions  3.33 L H^{3/2}")
    ax.plot(H, contractedQ(L, H), color=SERIES[1], label="contracted  3.33 H^{3/2}(L − 0.2H)")
    ax.axvline(3 * L, color=TEXT_2, lw=1, ls=":")
    ax.axvline(5 * L, color=TEXT_2, lw=1, ls=":")
    ax.text(3 * L + 0.05, 1, "H = 3L: maximum", color=TEXT_2, fontsize=9)
    ax.text(5 * L + 0.05, 1, "H = 5L: zero", color=TEXT_2, fontsize=9)
    ax.set_ylim(-5, 45)
    ax.set_xlabel("head H (ft), crest length L = 1 ft")
    ax.set_ylabel("discharge (ft³/s)")
    ax.set_title("Contracted weir formula rises only up to H = 3L")
    ax.legend(loc="upper left")
    caption(ax, "EFH Ch. 3 K(3)(ii) and eq. 3-26. Lean: contractedQ_eq, contractedQ_lt_weirQ, "
            "contractedQ_strictMonoOn,\ncontractedQ_strictAntiOn, contractedQ_pos_iff "
            "(Outlets/Weir.lean).")
    save(fig, out, "outlets_contracted")


def fig_villemonte(out):
    r = np.linspace(0, 1, 500)
    # the 10 % ratio by bisection (Lean proves it is unique and in (0.38, 0.40))
    lo, hi = 0.38, 0.40
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if villemonte(mid) > 0.9 else (lo, mid)
    rs = (lo + hi) / 2
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(r, villemonte(r), color=SERIES[0], label="(1 − r^{3/2})^{0.385}  (EFH eq. 3-28)")
    ax.axhline(0.9, color=TEXT_2, lw=1, ls=":")
    ax.plot([rs], [0.9], "o", color=SERIES[1], ms=7, label=f"10 % reduction at r* ≈ {rs:.3f}")
    ax.plot([0.4], [villemonte(0.4)], "s", color=SERIES[2], ms=7,
            label=f"r = 0.4: factor {villemonte(0.4):.3f}")
    ax.plot([0.45], [0.875], "x", color="#191919", ms=9, mew=2,
            label="EFH example, read from Fig. 3-48: 0.875")
    ax.plot([0.45], [villemonte(0.45)], "o", color=SERIES[3], ms=6,
            label=f"EFH example, eq. 3-28: {villemonte(0.45):.4f}")
    ax.set_xlabel("submergence ratio r = H₂/H₁")
    ax.set_ylabel("Q_submerged / Q_free")
    ax.set_title("Villemonte factor: one ratio gives exactly 10 % less flow")
    ax.legend(loc="lower left")
    caption(ax, "Lean: villemonte_strictAntiOn, villemonte_zero, villemonte_one, "
            "villemonte_04_lt, villemonte_038_gt,\nvillemonte_ten_percent "
            "(Outlets/Submergence.lean); villemonte_045_bounds, gabion_figure_reading "
            "(Outlets/Example.lean).")
    save(fig, out, "outlets_villemonte")


def fig_vnotch(out):
    H = np.linspace(0.05, 2.5, 400)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(H, vnotchEFH(H) / (2.52 * np.power(H, 2.5)), color=SERIES[0],
            label="2.52 H^{2.47} ÷ 2.52 H^{5/2}  =  H^{−0.03}")
    ax.axhline(1, color=TEXT_2, lw=1, ls=":")
    ax.axvline(1, color=TEXT_2, lw=1, ls=":")
    ax.set_xlabel("head above the V-notch vertex H (ft)")
    ax.set_ylabel("EFH eq. 3-31 ÷ theoretical 5/2-power law")
    ax.set_title("90° V-notch: exponent 2.47 gives less flow above H = 1 ft")
    ax.legend(loc="upper right")
    caption(ax, "Lean: vnotch_by_integration, vnotchQ_ninety, vnotch_Cd_of_252, "
            "vnotchEFH_lt_iff (Outlets/Weir.lean).")
    save(fig, out, "outlets_vnotch")


# --- NEH 630 Table 17-10 (as in Example.lean) ----------------------------------
T1710 = [  # elevation, weir1, orifice1, weir2, orifice2, total (None = blank)
    (580.0, 0.0, None, None, None, 0.0), (580.7, 4.1, None, None, None, 4.1),
    (581.2, 11.6, None, None, None, 11.6), (581.7, 21.3, None, None, None, 21.3),
    (582.2, 32.8, None, None, None, 32.8), (582.7, 45.8, None, None, None, 45.8),
    (583.2, 60.3, 0.0, None, None, 60.3), (583.7, 75.3, 89.5, None, None, 75.3),
    (584.2, 92.8, 101.0, None, None, 92.8), (585.0, 122.6, 114.6, None, None, 114.6),
    (586.0, 162.0, 133.0, None, None, 133.0), (587.0, 206.0, 149.0, 0.0, 0.0, 149.0),
    (587.5, None, 159.0, 44.6, 343.0, 203.6), (588.0, None, 163.0, 126.0, 347.0, 289.0),
    (588.5, None, 170.0, 232.0, 353.0, 353.0), (589.0, None, 176.0, 357.0, 357.0, 357.0),
    (589.5, None, 182.0, 499.0, 361.0, 361.0), (590.0, None, None, 656.0, 365.0, 365.0),
    (590.2, None, None, 722.0, 367.0, 367.0), (591.0, None, None, None, 374.0, 374.0),
    (592.0, None, None, None, 382.0, 382.0), (595.0, None, None, None, 401.0, 401.0),
    (600.0, None, None, None, 432.0, 432.0),
]


def fig_table1710(out):
    fig, ax = plt.subplots(figsize=(7, 4.8))
    names = ["weir #1", "orifice #1", "weir #2", "orifice #2 (conduit)"]
    for k, (name, col) in enumerate(zip(names, SERIES)):
        # the printed 0.0 at the first row of an orifice column marks where the column starts
        # (t1710_onset), so it is not drawn as a capacity
        pts = [(r[k + 1], r[0]) for r in T1710
               if r[k + 1] is not None and not (k in (1, 3) and r[k + 1] == 0.0)]
        ax.plot([p[0] for p in pts], [p[1] for p in pts], color=col, lw=1.2, ls="--",
                marker="o", ms=3.5, label=name)
    ax.plot([r[5] for r in T1710], [r[0] for r in T1710], color="#191919", lw=2.5,
            label="total PS discharge (printed)")
    ax.axhline(585.0, color=TEXT_2, lw=0.8, ls=":")
    ax.axhline(588.5, color=TEXT_2, lw=0.8, ls=":")
    ax.text(450, 584.4, "585: stage 1 weir → orifice", color=TEXT_2, fontsize=8.5)
    ax.text(450, 588.0, "588.5: conduit governs", color=TEXT_2, fontsize=8.5)
    ax.set_xlim(-10, 800)
    ax.set_xlabel("discharge (ft³/s)")
    ax.set_ylabel("elevation (ft)")
    ax.set_title("NEH 630 Table 17-10: total = smaller capacity at each control")
    ax.legend(loc="upper left")
    caption(ax, "Every printed total follows min(weir, orifice) for stage 1 and "
            "min(stage 1 + weir #2, orifice #2) for both stages.\nLean: t1710_stage1, "
            "t1710_switch1, t1710_stage2, t1710_switch2, t1710_conduit, t1710_onset, "
            "t1710_total_monotone (Outlets/Example.lean).")
    save(fig, out, "outlets_table1710")


def fig_riser_slope(out):
    """Black and white: slope of the riser rating vs level, with the Lipschitz bound."""
    Cw, L, Cd, a = 3.1, 4 * math.pi, 0.6, 4 * math.pi  # 48-inch riser
    hs = transitionHead(Cw, L, Cd, a, G)
    K = 1.5 * Cw * L * math.sqrt(hs)
    h = np.linspace(-0.5, 4.0, 2000)
    H = np.maximum(h, 0.0)
    weir_slope = 1.5 * Cw * L * np.sqrt(H)
    with np.errstate(divide="ignore"):
        orif_slope = np.where(H > 0, Cd * a * math.sqrt(2 * G) / (2 * np.sqrt(np.where(H > 0, H, 1))), np.inf)
    riser_slope = np.where(H <= hs, weir_slope, orif_slope)
    riser_slope = np.where(h <= 0, 0.0, riser_slope)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(h[h > 0], orif_slope[h > 0], color="black", lw=1.2, ls=":",
            label="orifice alone: slope → ∞ at the crest")
    ax.plot(h, riser_slope, color="black", lw=1.8, label="riser rating min(weir, orifice)")
    ax.axhline(K, color="black", lw=1, ls="--", label=f"bound (3/2)·C_w·L·√h* = {K:.1f} ft²/s")
    ax.axvline(hs, color="black", lw=0.6, ls="-.")
    ax.annotate(f"h* = {hs:.2f} ft\nweir → orifice", xy=(hs, 45), xytext=(hs + 0.1, 45), fontsize=8.5)
    ax.annotate("no flow\nbelow\nthe crest", xy=(-0.25, 0), xytext=(-0.46, 6), fontsize=8.5)
    ax.set_xlim(-0.5, 4.0)
    ax.set_ylim(0, 160)
    ax.set_xlabel("water level above the crest (ft)")
    ax.set_ylabel("dQ/dh: change in outflow per foot of level (ft²/s)")
    ax.set_title("Riser rating: its slope never exceeds (3/2)·C_w·L·√h*")
    ax.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="black")
    caption(ax, "48-inch riser: C_w = 3.1, L = 12.57 ft, C_d = 0.6, a = 12.57 ft². A level error δ "
            "gives an outflow error of at most 72.8·δ ft³/s.\nLean: riserQ_lipschitz, "
            "control_riser_sub_le, weirQ_sub_le, orificeQ_sub_le, riserQ_of_le (Outlets/Riser.lean).")
    save(fig, out, "outlets_riser_slope")


def main():
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/Outlets/figures")
    fig_riser(out)
    fig_contracted(out)
    fig_villemonte(out)
    fig_vnotch(out)
    fig_table1710(out)
    fig_riser_slope(out)


if __name__ == "__main__":
    main()
