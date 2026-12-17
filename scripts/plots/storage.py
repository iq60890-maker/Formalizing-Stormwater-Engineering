"""Figures for the stage-storage module (docs/StageStorage/figures/).

Each function mirrors a Lean definition in StormwaterLean/StageStorage/ and each figure names
the theorems it illustrates. PNG only, one graph per image (Eswar's request).

Usage:  python3 scripts/plots/storage.py [output_dir]
"""
import math
import sys
from pathlib import Path

import numpy as np

from style import SERIES, TEXT_2, caption, plt
from style import save as _save


def save(fig, out, name):
    _save(fig, out, name, formats=("png",))


# --- the formulas, exactly as defined in Lean ---------------------------------
def avgEndArea(A1, A2, d):
    return (A1 + A2) / 2 * d


def frustum(A1, A2, d):
    return d / 3 * (A1 + A2 + math.sqrt(A1 * A2))


def basinArea(L, W, p, q, z):
    return (L + p * z) * (W + q * z)


def basinVolume(L, W, p, q, D):
    return L * W * D + (L * q + W * p) * D ** 2 / 2 + p * q * D ** 3 / 3


# --- NEH 630 Table 17-1 (as in Example.lean) -----------------------------------
ELEV = [570, 572, 574, 576, 580, 585, 590, 595, 600]
AREA = [0, 9.64, 27.09, 54.5, 88.75, 124.59, 182.6, 228.67, 271.35]
PRINTED = [0, 9.64, 46.37, 127.96, 414.46, 947.81, 1715.79, 2743.96, 3994.01]


def accumulate(f):
    acc = [0.0]
    for i in range(len(ELEV) - 1):
        acc.append(acc[-1] + f(AREA[i], AREA[i + 1], ELEV[i + 1] - ELEV[i]))
    return acc


def fig_table171(out):
    aea, fru = accumulate(avgEndArea), accumulate(frustum)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(aea, ELEV, color=SERIES[0], marker="o", ms=8, label="average end area (Lean `accumulated`)")
    ax.plot(PRINTED, ELEV, ls="none", marker="x", ms=9, mew=2, color=TEXT_2,
            label="NEH 630 Table 17-1, column 6 (printed)")
    ax.text(0.02, 0.97, f"Total at 600 ft: {aea[-1]:,.2f} acre-ft, exactly as printed.\n"
            f"Frustum (conic) on the same contours: {fru[-1]:,.2f} acre-ft (0.5 % less).",
            transform=ax.transAxes, va="top", fontsize=9, color=TEXT_2)
    ax.set_xlabel("accumulated storage (acre-ft)")
    ax.set_ylabel("elevation (ft)")
    ax.set_title("NEH 630 Table 17-1 reproduced by average end area")
    ax.legend(loc="lower right")
    caption(ax, "Lean: t171_col6, t171_total, t171_frustum_total_lt, accumulated_mono, "
                "frustum_le_avgEndArea")
    save(fig, out, "ss_table171")


def fig_ratio(out):
    r = np.linspace(0, 1, 401)  # smaller area / larger area
    ratio = (1 + r) / 2 / ((1 + r + np.sqrt(r)) / 3)
    fig, ax = plt.subplots(figsize=(7, 4.2))
    ax.plot(r, ratio, color=SERIES[0])
    ax.axhline(1.5, color=TEXT_2, lw=0.8, ls="--")
    ax.axhline(1.0, color=TEXT_2, lw=0.8, ls="--")
    ax.annotate("cone (one area zero): 3/2", xy=(0, 1.5), xytext=(0.18, 1.44), fontsize=9,
                color=TEXT_2, arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.annotate("prism (equal areas): 1", xy=(1, 1.0), xytext=(0.62, 1.06), fontsize=9,
                color=TEXT_2, arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.set_xlim(0, 1)
    ax.set_ylim(0.95, 1.55)
    ax.set_xlabel("ratio of the two contour areas, smaller / larger")
    ax.set_ylabel("average end area ÷ frustum volume")
    ax.set_title("Average end area overestimates a sloped layer by 0 to 50 %")
    caption(ax, "Lean: avgEndArea_sub_frustum, frustum_le_avgEndArea, frustum_eq_avgEndArea_iff,\n"
                "avgEndArea_le_three_halves_frustum, avgEndArea_cone")
    save(fig, out, "ss_aea_over_frustum")


def fig_layers(out):
    n = np.arange(1, 21)
    s1, s2, d = 0.0, 1.0, 1.0
    true = frustum(s1 ** 2, s2 ** 2, d)
    err = []
    for k in n:
        st = [s1 + (s2 - s1) * i / k for i in range(k + 1)]
        err.append(sum(avgEndArea(st[i] ** 2, st[i + 1] ** 2, d / k) for i in range(k)) - true)
    err = np.array(err) / true * 100
    fig, ax = plt.subplots(figsize=(7, 4.2))
    ax.plot(n, 100 * 3 * (s2 - s1) ** 2 / (6 * n ** 2) / (s2 ** 2), color=SERIES[0],
            label="formula d(s₂−s₁)²/(6n²), as % of the cone volume")
    ax.plot(n, err, ls="none", marker="o", ms=8, color=SERIES[1],
            label="table built from n + 1 contours")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xticks([1, 2, 5, 10, 20])
    ax.set_xticklabels(["1", "2", "5", "10", "20"])
    ax.set_xlabel("number of equal layers n (contour interval = depth / n)")
    ax.set_ylabel("average-end-area overestimate (%)")
    ax.set_title("A cone-shaped pond: halving the contour interval quarters the error")
    ax.legend(loc="upper right")
    caption(ax, "Lean: avgEndArea_layers_error, frustum_exact, slopedArea, layerStage")
    save(fig, out, "ss_layers_error")


def fig_powerlaw(out):
    k = np.linspace(0, 4, 401)
    fig, ax = plt.subplots(figsize=(7, 4.2))
    ax.plot(k, 1 / (k + 1), color=SERIES[0])
    for kk, label, dx, dy in [(1.0, "k = 1: 1/2", 0.25, 0.04), (1.5, "k = 3/2: NRCS 0.4 rule", 0.3, 0.05),
                              (2.0, "k = 2: cone, 1/3", 0.3, 0.04)]:
        ax.plot([kk], [1 / (kk + 1)], marker="o", ms=8, color=SERIES[1])
        ax.annotate(label, xy=(kk, 1 / (kk + 1)), xytext=(kk + dx, 1 / (kk + 1) + dy), fontsize=9,
                    color=TEXT_2, arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.set_xlim(0, 4)
    ax.set_ylim(0, 1.05)
    ax.set_xlabel("exponent k in area = A_top · (depth / D)^k")
    ax.set_ylabel("capacity ÷ (A_top × D)")
    ax.set_title("Where the 0.4 rule sits among pond shapes")
    caption(ax, "Lean: storage_powerLaw, powerLaw_factor, factor_eq_04_iff, factor_cone,\n"
                "factor_strictAnti, frustum_cone_eq_powerLaw")
    save(fig, out, "ss_powerlaw")


def fig_basin(out):
    L, W, p, q, D = 100, 40, 6, 4, 12
    z = np.linspace(0, D, 200)
    fig, ax = plt.subplots(figsize=(7, 4.2))
    true = basinArea(L, W, p, q, z)
    chord = basinArea(L, W, p, q, 0) + (basinArea(L, W, p, q, D) - basinArea(L, W, p, q, 0)) * z / D
    ax.fill_between(z, true, chord, color=SERIES[1], alpha=0.25, lw=0)
    ax.plot(z, true, color=SERIES[0], label="true surface area (L + p z)(W + q z)")
    ax.plot(z, chord, color=SERIES[1], ls="--", label="straight line assumed by average end area")
    ax.plot([0, D / 2, D], [basinArea(L, W, p, q, t) for t in (0, D / 2, D)], ls="none",
            marker="o", ms=8, color=SERIES[0])
    ax.annotate("bottom, mid-depth and top areas:\nprismoidal formula, exact 107,904 ft³",
                xy=(D / 2, basinArea(L, W, p, q, D / 2)), xytext=(0.6, 11500), fontsize=9,
                color=TEXT_2, arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.annotate("shaded = overestimate\np q D³/6 = 6,912 ft³", xy=(4.5, 7600), xytext=(7.5, 4500),
                fontsize=9, color=TEXT_2, arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.set_xlabel("depth above pond bottom (ft)")
    ax.set_ylabel("water surface area (ft²)")
    ax.set_title("NEH 650 Ch. 11 excavated pond: area grows as a quadratic")
    ax.legend(loc="upper left")
    caption(ax, "Lean: efh_volume, efh_avgEndArea, basin_prismoidal, basin_storage, "
                "basin_avgEndArea_sub, prismoidal_exact_cubic")
    save(fig, out, "ss_efh_basin")


if __name__ == "__main__":
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/StageStorage/figures")
    fig_table171(out)
    fig_ratio(out)
    fig_layers(out)
    fig_powerlaw(out)
    fig_basin(out)
