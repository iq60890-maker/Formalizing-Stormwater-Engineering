"""Figures for the unit hydrograph module (docs/UnitHydrograph/figures/).

Each function mirrors a Lean definition in StormwaterLean/UnitHydrograph/ and each figure
names the theorems it illustrates. Units as in NEH 630 Ch. 16: hours, mi², inches, ft³/s.

Usage:  python3 scripts/plots/uh.py [output_dir]
"""
import math
import sys
from pathlib import Path

import numpy as np

from style import SERIES, TEXT_2, caption, plt
from style import save as _save


def save(fig, out, name):
    """Module 3 figures are saved as PNG only (Eswar's request: no SVG duplicates)."""
    _save(fig, out, name, formats=("png",))

# --- the formulas, exactly as defined in Lean ---------------------------------
CONV = 5280 ** 2 / 12 / 3600  # convFactor = 1936/3 = 645.33


def tri(qp, Tp, Tr, t):
    return qp * np.maximum(0, np.minimum(t / Tp, (Tp + Tr - t) / Tr))


def prf(Tp, Tr):
    return CONV * 2 / (1 + Tr / Tp)


def dD_over_Tc(r):
    """dD_formula: ΔD / Tc for an inflection at r·Tp."""
    return (0.6 * r - 1) / (1 - r / 2)


def gammaDUH(m, x):
    return np.exp(m) * x ** m * np.exp(-m * x)


def conv(p, u):
    n = len(p) + len(u) - 1
    return [sum(p[k] * u[i - k] for k in range(len(p)) if 0 <= i - k < len(u)) for i in range(n)]


# --- NEH 630 Chapter 16 data (as in Dimensionless.lean and Example.lean) -------
DUH = [0, .03, .1, .19, .31, .47, .66, .82, .93, .99, 1, .99, .93, .86, .78, .68, .56, .46, .39,
       .33, .28, .2435, .207, .177, .147, .127, .107, .092, .077, .066, .055, .0475, .04, .0345,
       .029, .025, .021, .018, .015, .013, .011, .0098, .0086, .0074, .0062, .005, .004, .003,
       .002, .001, 0]
UH = [0, 140, 439, 923, 1332, 1455, 1378, 1166, 873, 601, 436, 324, 235, 171, 124, 90, 65, 47,
      35, 25, 18, 14, 11, 7, 4, 1, 0]
EXCESS = [x / 100 for x in [0, 12, 27, 33, 26, 18, 12, 6, 0, 0, 1, 5, 11, 25, 36, 42, 31, 24,
                            19, 9]]
FLOOD = [0, 0, 17, 90, 275, 590, 978, 1334, 1566, 1629, 1528, 1310, 1056, 842, 730, 769, 989,
         1358, 1783, 2142, 2346, 2356, 2179, 1863, 1494, 1144, 845, 611, 441, 320, 232, 168, 122,
         89, 65, 47, 34, 25, 17, 11, 7, 4, 2, 1, 0, 0]


# --- figures -------------------------------------------------------------------
def fig_triangle(out):
    x = np.linspace(0, 5, 501)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(np.arange(51) / 10, DUH, color=SERIES[0], marker="o", ms=2.5,
            label="NEH Table 16-1 (curvilinear DUH)")
    ax.plot(x, tri(1, 1, 5 / 3, x), color=SERIES[1], label="triangle, Tr = (5/3) Tp")
    ax.fill_between(x[x <= 1], 0, tri(1, 1, 5 / 3, x[x <= 1]), color=SERIES[1], alpha=0.15)
    ax.text(0.72, 0.08, "3/8 of the\nvolume", color=SERIES[1], ha="center", fontsize=9)
    ax.set_xlabel("t / Tp")
    ax.set_ylabel("q / qp")
    ax.set_title("The 484 triangle and the curvilinear unit hydrograph")
    ax.legend(loc="upper right")
    caption(ax, "Lean: tri_volume, risingFraction_eq_volumes, prf_484, fraction_38_iff, "
                "duhRatios_peak, table_rising_share")
    save(fig, out, "uh_triangle")


def fig_prf(out):
    r = np.linspace(0.2, 6, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(r, prf(1, r), color=SERIES[0])
    ax.axhline(2 * CONV, color=TEXT_2, lw=1, ls="--")
    ax.text(6, 2 * CONV, "upper bound 2 × 645.33 = 1290.67", color=TEXT_2, ha="right",
            va="bottom")
    for rr, lab, c in [(5 / 3, "Tr/Tp = 5/3: PRF = 484 exactly", SERIES[1]),
                       (2 * CONV / 300 - 1, "PRF = 300 (flat terrain)", SERIES[2])]:
        ax.plot([rr], [prf(1, rr)], "o", color=c)
        ax.annotate(lab, (rr, prf(1, rr)), xytext=(12, 8), textcoords="offset points", color=c)
    ax.set_ylim(0, 1400)
    ax.set_xlabel("recession ratio Tr / Tp")
    ax.set_ylabel("peak rate factor")
    ax.set_title("A longer recession means a lower peak rate factor")
    caption(ax, "Lean: prf_eq_fraction, prf_strictAnti_Tr, prf_lt, prf_five_thirds, prf_167, "
                "fraction_of_prf")
    save(fig, out, "uh_prf")


def fig_inflection(out):
    r = np.linspace(1.4, 1.9, 300)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(r, dD_over_Tc(r), color=SERIES[0])
    ax.axhline(0, color=TEXT_2, lw=1)
    ax.axvline(5 / 3, color=TEXT_2, lw=1, ls="--")
    ax.text(5 / 3, 1.5, " r = 5/3: ΔD = 0", color=TEXT_2)
    pts = [(1.7, "NEH: r = 1.7, ΔD = (2/15) Tc", SERIES[1], (1.71, -0.2)),
           (1 + 1 / math.sqrt(3.7), "gamma DUH, m = 3.7: r = 1.52", SERIES[2], (1.41, 0.35)),
           (1.55, "Table 16-1 steepest drop: r ≈ 1.55", SERIES[3], (1.56, -0.62))]
    for rr, lab, c, xy in pts:
        ax.plot([rr], [dD_over_Tc(rr)], "o", color=c)
        ax.annotate(lab, (rr, dD_over_Tc(rr)), xytext=xy, textcoords="data", color=c,
                    arrowprops=dict(arrowstyle="-", color=c, lw=0.8))
    ax.set_xlabel("inflection point of the recession, r = t / Tp")
    ax.set_ylabel("unit duration ΔD / Tc")
    ax.set_title("ΔD = 0.133 Tc needs the inflection beyond 5/3 Tp")
    caption(ax, "Lean: dD_of_inflection, dD_formula, dD_pos_iff, dD_eq_of_17, duhRatios_steepest")
    save(fig, out, "uh_inflection")


def fig_example(out):
    q = conv(EXCESS, UH)
    t = np.arange(len(q)) * 0.3
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(t, q, color=SERIES[0], label="Lean: conv excessEx uhEx (exact)")
    ax.plot(np.arange(len(FLOOD)) * 0.3, FLOOD, "o", ms=3.5, color=SERIES[1],
            label="NEH Table 16-4(d), published")
    ax.plot(np.arange(len(UH)) * 0.3, UH, color=SERIES[2], lw=1.5, label="unit hydrograph (1 in)")
    ax.set_xlabel("time (h)")
    ax.set_ylabel("discharge (ft³/s)")
    ax.set_title("NEH Example 16-1 reproduced: peak 2356 ft³/s at 6.3 h")
    ax.legend(loc="center right")
    caption(ax, "Lean: example161_ordinates, example161_ordinates_round, example161_peak, "
                "example161_volume")
    save(fig, out, "uh_example161")


def duh(t_over_tp):
    """Table 16-1 ratios at 0.1 Tp spacing, linearly interpolated (zero beyond 5 Tp)."""
    return np.interp(t_over_tp, np.arange(51) / 10, DUH, right=0.0)


def fig_subareas(out):
    """NEH 630 Figure 16-2(b): unit hydrographs of sub-areas C2 and C1 and their sum."""
    t = np.linspace(0, 22, 881)
    areas = [("C2: 2.0 mi², Tc 1.5 h", 2.0, 0.2, 1.5, SERIES[0]),
             ("C1: 2.6 mi², Tc 6.0 h", 2.6, 0.8, 6.0, SERIES[2])]
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    total = np.zeros_like(t)
    for lab, A, dD, Tc, c in areas:
        Tp = dD / 2 + 0.6 * Tc
        q = 484 * A / Tp * duh(t / Tp)
        total += q
        ax.plot(t, q, color=c, label=f"{lab}: Tp {Tp:.1f} h, qp {484 * A / Tp:.0f} ft³/s")
    ax.plot(t, total, color=SERIES[1], ls="--", label="combined unit hydrograph (sum)")
    ax.set_xlabel("time (h)")
    ax.set_ylabel("discharge (ft³/s per inch)")
    ax.set_title("Sub-area unit hydrographs add up (NEH Figure 16-2, area C)")
    ax.legend(loc="upper right")
    caption(ax, "Lean: conv_add_right, peak484_Tc, peak484_strictAnti_Tc, timeToPeakTc_eq")
    save(fig, out, "uh_subareas")


def fig_gamma(out):
    x = np.linspace(0, 5, 501)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for i, m in enumerate([1, 2, 3.7, 5]):
        lab = f"m = {m}" + (" (PRF 484)" if m == 3.7 else "")
        ax.plot(x, gammaDUH(m, x), color=SERIES[i], label=lab)
    ax.set_xlabel("t / Tp")
    ax.set_ylabel("q / qp")
    ax.set_title("Gamma equation: every shape factor peaks at 1 when t = Tp")
    ax.legend(loc="upper right")
    caption(ax, "Lean: gammaDUH_one, gammaDUH_le_one, gammaDUH_lt_one, gammaDUH_nonneg")
    save(fig, out, "uh_gamma")


def main():
    out = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("docs/UnitHydrograph/figures")
    for f in (fig_triangle, fig_prf, fig_inflection, fig_example, fig_subareas, fig_gamma):
        f(out)


if __name__ == "__main__":
    main()
