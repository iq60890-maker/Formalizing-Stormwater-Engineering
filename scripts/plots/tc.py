"""Figures for the time of concentration module (docs/TimeOfConcentration/figures/).

Each function mirrors a Lean definition in StormwaterLean/TimeOfConcentration/ and each
figure names the theorems it illustrates. Units as in TR-55: ft, ft/s, hours, inches.

Usage:  python3 scripts/plots/tc.py [output_dir]
"""
import sys
from pathlib import Path

import numpy as np

from style import SERIES, TEXT_2, caption, plt, save


# --- the formulas, exactly as defined in Lean ---------------------------------
def Tt(L, V):
    return L / (3600.0 * V)


def sheetTt(n, L, P2, s):
    return 0.007 * (n * L) ** 0.8 / (P2 ** 0.5 * s ** 0.4)


def kwTe(n, L, s, i):
    """Kinematic time of equilibrium (s), Lean: kwTe_eq."""
    return (n * L / (1.49 * np.sqrt(s))) ** 0.6 / i ** 0.4


def manningV(n, R, s, k=1.49):
    return k * R ** (2 / 3) * np.sqrt(s) / n


def shallowV(paved, s):
    return (20.3282 if paved else 16.1345) * np.sqrt(s)


def S(CN):
    return 1000.0 / CN - 10.0


def lagTc(ell, S_, Y):
    return ell ** 0.8 * (S_ + 1) ** 0.7 / (1140.0 * Y ** 0.5)


def agreementLength(K, S_):
    return (6 * K / 19) ** 5 * (S_ + 1) ** 3.5


# --- figures -------------------------------------------------------------------
def fig_sheet_length(out):
    L = np.linspace(0, 300, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for i, (n, lab) in enumerate([(0.011, "smooth surface"), (0.15, "short grass"),
                                  (0.24, "dense grass"), (0.40, "woods, light underbrush")]):
        t = sheetTt(n, L, 3.6, 0.01) * 60
        ax.plot(L, t, color=SERIES[i], label=f"n = {n} ({lab})")
    t100 = sheetTt(0.24, 100, 3.6, 0.01) * 60
    ax.plot([0, 300], [0, 3 * t100], color=TEXT_2, lw=1, ls="--")
    ax.text(300, 3 * t100, "  proportional to L, matched\n  to dense grass at 100 ft", color=TEXT_2,
            fontsize=8.5, va="center")
    ax.set(xlabel="Sheet flow length L (ft)", ylabel="Travel time (min)", xlim=(0, 300),
           ylim=(0, None), title="Step 2: sheet flow time grows like L^0.8, not L")
    ax.legend(loc="upper left")
    caption(ax, "P₂ = 3.6 in, s = 0.01.  Lean: sheetTt_strictMono_L, sheetTt_strictMono_n, "
                "sheetTt_scale_L, sheetTt_subadditive")
    save(fig, out, "tc_sheet_length")


def fig_sheet_split(out):
    k = np.arange(1, 11)
    fig, ax = plt.subplots(figsize=(6.4, 4))
    ax.bar(k, (k ** 0.2 - 1) * 100, color=SERIES[1], width=0.6)
    for kk in (2, 4, 10):
        ax.text(kk, (kk ** 0.2 - 1) * 100 + 1, f"+{(kk ** 0.2 - 1) * 100:.0f}%", ha="center",
                color=TEXT_2, fontsize=9)
    ax.set(xlabel="Number of equal sheet flow segments k", ylabel="Extra travel time (%)",
           xticks=k, title="Step 2: splitting one sheet flow reach inflates its time by k^0.2")
    caption(ax, "k · Tt(L/k) = k^0.2 · Tt(L).  Lean: sheetTt_split_equal, sheetTt_subadditive")
    save(fig, out, "tc_sheet_split")


def fig_kinematic(out):
    L = np.linspace(1, 300, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4))
    ax.plot(L, sheetTt(0.24, L, 3.6, 0.01) / sheetTt(0.24, 100, 3.6, 0.01), color=SERIES[0],
            label="TR-55 Eq. 3-3 (exponent 0.8)")
    ax.plot(L, kwTe(0.24, L, 0.01, 1e-5) / kwTe(0.24, 100, 0.01, 1e-5), color=SERIES[1],
            label="kinematic wave with Manning (exponent 0.6)")
    ax.axvline(100, color=TEXT_2, lw=0.8, ls=":")
    ax.set(xlabel="Flow length L (ft)", ylabel="Travel time relative to L = 100 ft",
           xlim=(0, 300), ylim=(0, None),
           title="Step 2b: both depend on n/√s; they differ in the length exponent")
    ax.legend(loc="upper left")
    caption(ax, "Lean: kwTravelTime_eq, kwTe_eq, kwTe_scale_L, sheetTt_scale_L, "
                "sheetTt_eq_manning_ratio")
    save(fig, out, "tc_kinematic_vs_tr55")


def fig_shallow(out):
    s = np.linspace(0.001, 0.1, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(s, shallowV(True, s), color=SERIES[0], label="paved, V = 20.3282 √s")
    ax.plot(s, shallowV(False, s), color=SERIES[1], label="unpaved, V = 16.1345 √s")
    ss = s[::40]
    ax.plot(ss, manningV(0.025, 0.2, ss, 1.486), "o", color=SERIES[0], mec="white", ms=6,
            label="Manning, k = 1.486, n = 0.025, R = 0.2 ft")
    ax.plot(ss, manningV(0.05, 0.4, ss, 1.486), "s", color=SERIES[1], mec="white", ms=6,
            label="Manning, k = 1.486, n = 0.05, R = 0.4 ft")
    ax.set(xlabel="Slope s (ft/ft)", ylabel="Velocity V (ft/s)", xlim=(0, 0.1), ylim=(0, None),
           title="Step 3: TR-55 shallow flow curves are Manning with k = 1.486")
    ax.legend(loc="upper left", fontsize=8.5)
    caption(ax, "Lean: shallowV_paved_gt_unpaved, shallowV_strictMono_s, "
                "unpaved_coeff_eq_manning_1486, paved_coeff_eq_manning_1486")
    save(fig, out, "tc_shallow_velocity")


def fig_example31(out):
    lean = [sheetTt(0.24, 100, 3.6, 0.01), Tt(1400, shallowV(False, 0.01)),
            Tt(7300, manningV(0.05, 27 / 28.2, 0.005))]
    pub = [0.30, 0.24, 0.99]
    names = ["AB sheet", "BC shallow", "CD channel"]
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for row, vals, lab in [(1, lean, "Lean definitions"), (0, pub, "TR-55 Worksheet 3")]:
        left = 0
        for i, v in enumerate(vals):
            ax.barh(row, v, left=left, color=SERIES[i], height=0.5,
                    edgecolor="white", linewidth=1.5, label=names[i] if row == 1 else None)
            left += v
        ax.text(left + 0.02, row, f"Tc = {left:.3f} h" if row == 1 else f"Tc = {left:.2f} h",
                va="center", color=TEXT_2, fontsize=9)
    ax.set(yticks=[0, 1], yticklabels=["TR-55 Worksheet 3", "Lean definitions"],
           xlabel="Travel time (h)", xlim=(0, 2.4),
           title="Validation: TR-55 Example 3-1 reproduced from the Lean definitions")
    ax.legend(loc="center right", fontsize=8.5)
    caption(ax, "Lean: example31_sheet, example31_shallow, example31_channel, example31_Tc")
    save(fig, out, "tc_example31")


def fig_lag_vs_CN(out):
    cn = np.linspace(40, 100, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for i, ell in enumerate([1000, 3000, 10000]):
        t = lagTc(ell, S(cn), 4.0)
        ax.plot(cn, t, color=SERIES[i], label=f"ℓ = {ell:,} ft")
        ax.plot([100], [t[-1]], "o", color=SERIES[i], mec="white", mew=2, ms=7)
    ax.set(xlabel="Curve number CN", ylabel="Lag-method Tc (h)", xlim=(40, 100),
           ylim=(0, None), title="Step 4: higher CN gives a shorter lag-method Tc")
    ax.legend(loc="upper right")
    caption(ax, "Y = 4 %. Dots: the CN = 100 floor ℓ^0.8/(1140 √Y).  Lean: lagTcCN_strictAnti, "
                "lagTcCN_ge_100, lagTcCN_100")
    save(fig, out, "tc_lag_vs_CN")


def fig_slope_free(out):
    ell = np.logspace(2, 6.3, 400)
    K = 16.1345
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    styles = ["-", "--", ":"]
    for i, s in enumerate([0.005, 0.02, 0.08]):
        r = lagTc(ell, S(75), 100 * s) / Tt(ell, K * np.sqrt(s))
        ax.plot(ell, r, color=SERIES[i], ls=styles[i], lw=2 + (2 - i) * 1.2,
                label=f"s = {s}")
    lstar = agreementLength(K, S(75))
    ax.axhline(1, color=TEXT_2, lw=0.8)
    ax.axvline(lstar, color=TEXT_2, lw=0.8, ls=":")
    ax.text(lstar, 3.5, f"ℓ* = {lstar:,.0f} ft ", ha="right", color=TEXT_2, fontsize=9)
    ax.set(xscale="log", xlabel="Flow length ℓ (ft)",
           ylabel="Lag-method Tc / shallow-flow Tt",
           title="Step 5: the ratio does not depend on slope (three slopes, one curve)")
    ax.legend(loc="upper right")
    caption(ax, "Unpaved, CN = 75, Y = 100 s.  Lean: lagTc_div_Tt_manningType, "
                "Tt_lt_lagTc_iff, lagTc_eq_Tt_iff")
    save(fig, out, "tc_slope_free_ratio")


def fig_agreement_length(out):
    cn = np.linspace(40, 100, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for i, (paved, lab) in enumerate([(False, "unpaved"), (True, "paved")]):
        K = 20.3282 if paved else 16.1345
        ax.plot(cn, agreementLength(K, S(cn)), color=SERIES[i], label=lab)
        floor = (6 * K / 19) ** 5
        ax.axhline(floor, color=SERIES[i], lw=0.8, ls="--")
        ax.text(41, floor * 1.15, f"floor {floor:,.0f} ft", color=TEXT_2, fontsize=8.5)
    ax.set(yscale="log", xlabel="Curve number CN", ylabel="Agreement length ℓ* (ft)",
           xlim=(40, 100),
           title="Step 5: below ℓ*, the lag method gives the longer Tc")
    ax.legend(loc="upper right")
    caption(ax, "ℓ* = (6K/19)^5 (S+1)^3.5.  Lean: agreementLength_strictMono_S, agreementLength_ge,\n"
                "shallowTt_unpaved_lt_lagTcCN, shallowTt_paved_lt_lagTcCN")
    save(fig, out, "tc_agreement_length")


def fig_slope_elasticity(out):
    k = np.linspace(1, 10, 300)

    def path(kk):
        return (sheetTt(0.24, 100, 3.6, 0.01 * kk) + Tt(1400, shallowV(False, 0.01 * kk))
                + Tt(7300, manningV(0.05, 27 / 28.2, 0.005 * kk)))

    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.fill_between(k, k ** -0.5, k ** -0.4, color=SERIES[0], alpha=0.15, lw=0,
                    label="proved band k^−0.5 … k^−0.4")
    ax.plot(k, path(k) / path(1), color=SERIES[1], label="Example 3-1 path")
    ax.set(xlabel="Every slope multiplied by k", ylabel="Tc relative to the original",
           xlim=(1, 10), ylim=(0, 1.05),
           title="Step 3: steeper everywhere means shorter Tc, by a bounded factor")
    ax.legend(loc="upper right")
    caption(ax, "Lean: pathTc_scaleSlope_bounds, pathTc_scaleSlope_le, Segment.time_scaleSlope_bounds")
    save(fig, out, "tc_slope_elasticity")


def main():
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/TimeOfConcentration/figures")
    for f in (fig_sheet_length, fig_sheet_split, fig_kinematic, fig_shallow, fig_example31,
              fig_lag_vs_CN, fig_slope_free, fig_agreement_length, fig_slope_elasticity):
        f(out)
    print(f"  TimeOfConcentration: figures -> {out}")


if __name__ == "__main__":
    main()
