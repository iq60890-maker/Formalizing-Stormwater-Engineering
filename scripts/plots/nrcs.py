"""Figures for the NRCS Curve Number module (docs/NRCS/figures/).

Each function mirrors a Lean definition in StormwaterLean/NRCS/ (Basic.lean, and the
derivative formula of Monotonicity.lean, the increments of TimeSeries.lean, the λ conversion of Lambda.lean) and each
figure names the theorems it illustrates. Units: inches (TR-55).

Usage:  python3 scripts/plots/nrcs.py [output_dir]
"""
import sys
from pathlib import Path

import numpy as np

from style import SERIES, TEXT_2, caption, plt, save


# --- the formulas, exactly as defined in Lean ---------------------------------
def S(CN):
    return 1000.0 / CN - 10.0


def Ia(lam, s):
    return lam * s


def Q(P, lam, s):
    pe = P - Ia(lam, s)
    return np.where(P <= Ia(lam, s), 0.0, pe**2 / np.maximum(pe + s, 1e-12))


def F(P, lam, s):
    return (P - Ia(lam, s)) - Q(P, lam, s)


def dQdP(P, lam, s):
    """Marginal runoff rate Pe(Pe + 2S)/(Pe + S)^2 (Lean: Q_hasDerivAt_P), 0 before Ia."""
    pe = P - Ia(lam, s)
    return np.where(P <= Ia(lam, s), 0.0, pe * (pe + 2 * s) / np.maximum(pe + s, 1e-12) ** 2)


# --- figures -------------------------------------------------------------------
def fig_retention(out):
    cn = np.linspace(30, 100, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4))
    ax.plot(cn, S(cn), color=SERIES[0])
    ax.plot([100], [0], "o", ms=8, color=SERIES[0], mec="white", mew=2)
    ax.annotate("CN = 100 gives S = 0", (100, 0), (78, 4), color=TEXT_2,
                arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    ax.set(xlabel="Curve number CN", ylabel="Potential retention S (in)",
           title="Step 1: higher CN means less retention", ylim=(0, None))
    caption(ax, "S = 1000/CN − 10.  Lean: S_nonneg, S_pos, S_eq_zero_iff, S_strictAnti")
    save(fig, out, "nrcs_S_vs_CN")


def fig_runoff_curves(out):
    P = np.linspace(0, 10, 500)
    fig, ax = plt.subplots(figsize=(6.4, 4.4))
    ax.plot(P, P, color=TEXT_2, lw=1, ls="--")
    ax.text(5.6, 6.6, "Q = P (all rain runs off)", color=TEXT_2, fontsize=9, ha="right")
    for i, cn in enumerate([60, 75, 90, 98]):
        q = Q(P, 0.2, S(cn))
        ax.plot(P, q, color=SERIES[i], label=f"CN {cn}")
        ax.text(10.1, q[-1], f"CN {cn}", color=TEXT_2, va="center", fontsize=9)
    ax.set(xlabel="Rainfall P (in)", ylabel="Runoff Q (in)", xlim=(0, 10),
           ylim=(0, 10), title="Step 2–3: runoff starts after Ia and stays below P")
    ax.legend(loc="upper left")
    caption(ax, "λ = 0.20.  Lean: Q_eq_zero_of_le, Q_pos_of_gt, Q_nonneg, Q_le_P")
    save(fig, out, "nrcs_Q_vs_P")


def fig_water_balance(out):
    cn, lam = 75, 0.2
    s = S(cn)
    P = np.linspace(0, 20, 600)
    ia = np.minimum(P, Ia(lam, s))
    f = np.where(P > Ia(lam, s), F(P, lam, s), 0.0)
    q = Q(P, lam, s)
    fig, ax = plt.subplots(figsize=(6.4, 4.4))
    gap = dict(edgecolor="white", linewidth=1.5)
    ax.stackplot(P, ia, f, q, colors=SERIES[:3], labels=["Initial abstraction Ia",
                 "Retention F", "Runoff Q"], alpha=0.9, **gap)
    ax.axhline(s + Ia(lam, s), color=TEXT_2, lw=1, ls="--")
    ax.text(19.6, s + Ia(lam, s) + 0.3, "Ia + S: the most that can ever be held back",
            color="#191919", fontsize=9, ha="right", va="bottom")
    ax.set(xlabel="Rainfall P (in)", ylabel="Depth (in)", xlim=(0, 20), ylim=(0, 20),
           title=f"Step 3: every inch of rain is accounted for (CN {cn})")
    ax.legend(loc="upper left", bbox_to_anchor=(0, 0.93))
    caption(ax, "P = Ia + F + Q, and F < S.  Lean: water_balance, F_eq, F_nonneg, F_lt_S")
    save(fig, out, "nrcs_water_balance")


def fig_proportionality(out):
    cn, lam = 75, 0.2
    s = S(cn)
    P = np.linspace(Ia(lam, s) + 0.01, 20, 400)
    pe = P - Ia(lam, s)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.plot(pe, F(P, lam, s) / s, color=SERIES[0], label="F / S  (retention ratio)")
    ax.plot(pe, Q(P, lam, s) / pe, color=SERIES[1], ls=(0, (6, 3)),
            label="Q / Pe  (runoff ratio)")
    ax.set(xlabel="Effective rainfall Pe = P − Ia (in)", ylabel="Ratio", ylim=(0, 1),
           title="Step 4: the two ratios coincide, as Mockus assumed")
    ax.legend(loc="lower right")
    caption(ax, f"CN {cn}: the curves lie on top of each other.  Lean: "
                "Q_satisfies_hypothesis, runoff_of_proportionality")
    save(fig, out, "nrcs_proportionality")


def fig_marginal_rate(out):
    P = np.linspace(0, 12, 600)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    ax.axhline(1, color=TEXT_2, lw=1, ls="--")
    ax.text(0.1, 1.02, "dQ/dP = 1: every extra inch of rain would run off", color=TEXT_2,
            fontsize=9, va="bottom")
    for i, cn in enumerate([60, 75, 90, 98]):
        d = dQdP(P, 0.2, S(cn))
        ax.plot(P, d, color=SERIES[i], label=f"CN {cn}")
    ax.set(xlabel="Rainfall P (in)", ylabel="Marginal runoff rate dQ/dP",
           xlim=(0, 12), ylim=(0, 1.1),
           title="Step 5: each extra inch of rain adds less than an inch of runoff")
    ax.legend(loc="lower right")
    caption(ax, "λ = 0.20. The rate starts at 0 (no kink) and stays below 1.  Lean: "
                "Q_hasDerivAt_P, dQdP_pos_lt_one, Q_hasDerivAt_Ia, Q_differentiable")
    save(fig, out, "nrcs_dQdP")


def fig_large_storms(out):
    cn, lam = 75, 0.2
    s = S(cn)
    ia = Ia(lam, s)
    P = np.linspace(0, 40, 800)
    fig, (a1, a2) = plt.subplots(1, 2, figsize=(9.6, 4.2))
    # left: F approaches S, inside the proved error band S - S^2/Pe <= F
    m = P > ia
    a1.axhline(s, color=TEXT_2, lw=1, ls="--")
    a1.text(39.5, s + 0.08, f"S = {s:.2f} in", color=TEXT_2, fontsize=9, ha="right",
            va="bottom")
    lower = np.where(m, s - s**2 / np.maximum(P - ia, 1e-12), np.nan)
    a1.fill_between(P[m], np.maximum(lower[m], 0), s, color=SERIES[0], alpha=0.12, lw=0,
                    label="proved band: S − S²/Pe ≤ F ≤ S")
    a1.plot(P[m], F(P[m], lam, s), color=SERIES[0], label="Retention F")
    a1.set(xlabel="Rainfall P (in)", ylabel="Depth (in)", xlim=(0, 40), ylim=(0, s * 1.15),
           title="F fills up towards S")
    a1.legend(loc="lower right")
    # right: Q approaches the line P - Ia - S, and Q/P -> 1
    a2.plot(P, P - ia - s, color=TEXT_2, lw=1, ls="--", label="asymptote P − Ia − S")
    a2.plot(P, Q(P, lam, s), color=SERIES[1], label="Runoff Q")
    a2.set(xlabel="Rainfall P (in)", ylabel="Runoff Q (in)", xlim=(0, 40), ylim=(0, 40),
           title="Q hugs a line of slope 1")
    a2.legend(loc="upper left")
    fig.suptitle(f"Step 5: very large storms (CN {cn}, λ = {lam:.2f})", x=0.01, y=1.04, ha="left",
                 fontweight="bold")
    caption(a1, "Lean: F_mono_P, S_sub_F_eq, S_sub_F_le, F_le_S, F_tendsto_S, Q_asymptote, "
                "losses_le, runoffCoeff_tendsto_one")
    save(fig, out, "nrcs_large_storms")


def fig_runoff_vs_CN(out):
    cn = np.linspace(40, 100, 600)
    fig, ax = plt.subplots(figsize=(6.4, 4.2))
    for i, p in enumerate([1, 2, 4, 6]):
        q = Q(p, 0.2, S(cn))
        ax.plot(cn, q, color=SERIES[i], label=f"P = {p} in")
        ax.text(100.8, q[-1], f"P = {p} in", color=TEXT_2, va="center", fontsize=9)
    ax.set(xlabel="Curve number CN", ylabel="Runoff Q (in)", xlim=(40, 100), ylim=(0, 6.3),
           title="Step 5: higher curve number, more runoff")
    caption(ax, "λ = 0.20. Flat at 0 until P > Ia, then strictly rising.  Lean: "
                "runoff_mono_CN, runoff_strictMono_CN, Q_anti_S, S_anti")
    save(fig, out, "nrcs_Q_vs_CN")


# --- Step 6: storm time series --------------------------------------------------
# Cumulative-rainfall fractions of a 24-hour storm shaped like the NRCS Type II distribution
# (selected ordinates of TR-55 Table B-2), interpolated to hourly steps.
TYPE_II_HOURS = [0, 2, 4, 6, 8, 10, 11, 11.5, 11.75, 12, 12.5, 13, 14, 16, 20, 24]
TYPE_II_FRAC = [0, .022, .048, .080, .120, .181, .235, .283, .357, .663, .735, .772, .820, .880,
                .952, 1.0]


def incQ(Pcum, lam, s):
    """Lean: incQ. Runoff in each step from cumulative rainfall: Q(P[i+1]) - Q(P[i])."""
    return np.diff(Q(Pcum, lam, s))


def fig_time_series(out):
    cn, lam, total = 75, 0.2, 5.0
    s = S(cn)
    ia = Ia(lam, s)
    t = np.arange(0, 25)
    P = total * np.interp(t, TYPE_II_HOURS, TYPE_II_FRAC)
    P_unif = total * t / 24.0
    dP, dQ = np.diff(P), incQ(P, lam, s)
    fig, (a1, a2, a3) = plt.subplots(1, 3, figsize=(13.2, 4.2),
                                     gridspec_kw=dict(width_ratios=[1.25, 1.25, 0.7]))
    # (a) each hour: rain, and the part of it that runs off
    mid = t[:-1] + 0.5
    a1.bar(mid, dP, width=0.86, color=SERIES[0], alpha=0.35, label="Rain in the hour, ΔP")
    a1.bar(mid, dQ, width=0.86, color=SERIES[0], label="Runoff in the hour, ΔQ")
    a1.set(xlabel="Time (h)", ylabel="Depth per hour (in)", xlim=(0, 24),
           title="Each hour: 0 ≤ ΔQ ≤ ΔP")
    a1.set_xticks(range(0, 25, 4))
    a1.legend(loc="upper right")
    # (b) cumulative: the increments add up to Q(P(t)); timing does not change the total
    a2.axhline(ia, color=TEXT_2, lw=1, ls=":")
    a2.text(23.8, ia + 0.06, f"Ia = {ia:.2f} in", color=TEXT_2, fontsize=9, va="bottom",
            ha="right")
    a2.plot(t, P, color=SERIES[0], label="Rainfall P(t), Type II shape")
    a2.plot(t, np.concatenate([[0], np.cumsum(dQ)]), color=SERIES[1],
            label="Runoff Σ ΔQ (Type II shape)")
    a2.plot(t, Q(P, lam, s), "o", ms=8, color=SERIES[1], mec="white", mew=2, zorder=3,
            label="Q(P(t)) from the TR-55 equation")
    a2.plot(t, P_unif, color=SERIES[0], ls=(0, (5, 3)), lw=1.5, label="Rainfall, uniform")
    a2.plot(t, np.concatenate([[0], np.cumsum(incQ(P_unif, lam, s))]), color=SERIES[1],
            ls=(0, (5, 3)), lw=1.5, label="Runoff, uniform")
    a2.annotate(f"same total runoff\n{Q(total, lam, s):.2f} in", (24, Q(total, lam, s)),
                (23.6, 6.0), color=TEXT_2, fontsize=9, ha="right", va="bottom",
                arrowprops=dict(arrowstyle="-", color=TEXT_2, lw=0.8))
    a2.set(xlabel="Time (h)", ylabel="Cumulative depth (in)", xlim=(0, 24.5), ylim=(0, 7.6),
           title="Increments add up to Q(P)")
    a2.set_xticks(range(0, 25, 4))
    a2.legend(loc="upper left", fontsize=8)
    # (c) treating each hour as its own storm
    correct = dQ.sum()
    shortcut = Q(dP, lam, s).sum()
    a3.bar([0, 1], [correct, shortcut], width=0.6, color=[SERIES[1], SERIES[0]])
    for x, v in ((0, correct), (1, shortcut)):
        a3.text(x, v + 0.05, f"{v:.2f} in", ha="center", va="bottom", fontsize=10)
    a3.set_xticks([0, 1], ["Σ ΔQ\n(cumulative P)", "Σ Q(ΔP)\n(each hour alone)"])
    a3.set(ylabel="Total runoff (in)", ylim=(0, correct * 1.25), title="Shortcut underestimates")
    fig.suptitle(f"Step 6: runoff from a storm time series (CN {cn}, λ = {lam:.2f}, "
                 f"P = {total:.0f} in in 24 h)", x=0.01, y=1.04, ha="left", fontweight="bold")
    caption(a1, "Lean: incQ_nonneg_of_monotone, incQ_le_incP, incQ_eq_zero_of_le,\n"
                "incQ_pos, inc_water_balance")
    caption(a2, "Lean: sum_incQ, sum_incQ_eq_Q, sum_incQ_of_dry,\ntotal_runoff_indep")
    caption(a3, "Lean: Q_superadditive,\nsum_Q_incP_le_sum_incQ")
    save(fig, out, "nrcs_time_series")


# --- Step 7: λ = 0.20 versus λ = 0.05 ---------------------------------------------
def hawkinsS(s):
    """Hawkins et al. (2002) conversion S_0.05 = 1.33 S_0.20^1.15, inches (Lean: hawkinsS)."""
    return 1.33 * s ** 1.15


def S_equiv(P, lam, q):
    """The unique S >= 0 with Q(P, lam, S) = q, for 0 < q <= P (Lean: S_exists_unique_of_Q).
    Solves lam*u^2 + q(1 - lam)u - qP = 0 for u = P - lam*S, then S = (P - u)/lam."""
    u = (-q * (1 - lam) + np.sqrt((q * (1 - lam)) ** 2 + 4 * lam * q * P)) / (2 * lam)
    return (P - u) / lam


def crossover_P(lam1, lam2, s, s1):
    """Storm depth P0 where Q(P, lam1, s1) = Q(P, lam2, s), or None if the curves never cross
    (Lean: single_crossover). P0 = lam2*s + x0, x0 the positive root of
    A x^2 + e(e + 2s) x + e^2 s with A = (1+lam2)s - (1+lam1)s1 and e = lam2*s - lam1*s1."""
    A, e = (1 + lam2) * s - (1 + lam1) * s1, lam2 * s - lam1 * s1
    if A >= 0 or e <= 0:
        return None
    B, C = e * (e + 2 * s), e ** 2 * s
    return lam2 * s + (B + np.sqrt(B ** 2 - 4 * A * C)) / (-2 * A)


def fig_lambda_runoff(out):
    """Step 7 (a): the same S under both ratios, and Hawkins' converted S."""
    cn = 75
    s = S(cn)
    P = np.linspace(0, 8, 400)
    fig, ax = plt.subplots(figsize=(6.4, 4.4))
    ax.plot(P, Q(P, 0.20, s), color=SERIES[0], label="λ = 0.20, S")
    ax.plot(P, Q(P, 0.05, s), color=SERIES[1], label="λ = 0.05, same S")
    ax.plot(P, Q(P, 0.05, hawkinsS(s)), color=SERIES[1], ls=(0, (5, 3)), lw=1.5,
            label="λ = 0.05, S = 1.33·S^1.15 (Hawkins)")
    ax.set(xlabel="Rainfall P (in)", ylabel="Runoff Q (in)", xlim=(0, 8), ylim=(0, None),
           title=f"Smaller λ, more runoff (CN {cn})")
    ax.legend(loc="upper left")
    caption(ax, "Lean: Q_anti_lam, Q_strictAnti_lam, Q_020_le_Q_005")
    save(fig, out, "nrcs_lambda_runoff")


def fig_lambda_equivalent_S(out):
    """Step 7 (b): the exact equivalent retention, as a multiple of S_0.20, against storm size."""
    r = np.geomspace(0.2 + 1e-4, 200, 600)  # P / S_0.20; the ratio depends on P/S only
    q = Q(r, 0.20, 1.0)
    ratio = S_equiv(r, 0.05, q)
    fig, ax = plt.subplots(figsize=(6.4, 4.4))
    ax.axhspan(8 / 7, 4, color=SERIES[2], alpha=0.08, lw=0)
    ax.axhline(4, color=TEXT_2, lw=1, ls=":")
    ax.axhline(8 / 7, color=TEXT_2, lw=1, ls=":")
    ax.text(190, 3.9, "4 (P just above Ia)", color=TEXT_2, fontsize=8.5, ha="right", va="top")
    ax.text(190, 8 / 7 + 0.05, "8/7 (very large storms)", color=TEXT_2, fontsize=8.5,
            ha="right", va="bottom")
    ax.plot(r, ratio, color=SERIES[0], label="exact equivalent S₀.₀₅ / S₀.₂₀")
    for i, c in enumerate((70, 80, 90, 98)):
        h = hawkinsS(S(c)) / S(c)
        ax.axhline(h, color=SERIES[3 + i], lw=1.3, ls=(0, (5, 3)),
                   label=f"Hawkins 1.33·S^0.15, CN {c}: {h:.2f}")
    ax.set_xscale("log")
    ax.set(xlabel="Storm size P / S₀.₂₀ (log scale)", ylabel="S₀.₀₅ / S₀.₂₀", xlim=(0.2, 200),
           ylim=(0.9, 4.3), title="Equivalent S: always 8/7 to 4 times S₀.₂₀")
    ax.legend(loc="center right", fontsize=8.5)
    caption(ax, "Lean: S_conversion_exists_unique_005, S_conversion_bounds_005,\n"
                "hawkins_in_band, hawkins_below_band")
    save(fig, out, "nrcs_lambda_equivalent_S")


def fig_lambda_hawkins_error(out):
    """Step 7 (c): runoff error of Hawkins' conversion, with the single crossover storm P0."""
    P = np.linspace(0, 10, 600)
    fig, ax = plt.subplots(figsize=(6.4, 4.4))
    for i, c in enumerate((70, 80, 90, 98)):
        s = S(c)
        h = hawkinsS(s)
        d = Q(P, 0.05, h) - Q(P, 0.20, s)
        ax.plot(P, d, color=SERIES[3 + i], label=f"CN {c}")
        ax.axhline(1.2 * s - 1.05 * h, color=SERIES[3 + i], lw=0.9, ls=":")
        p0 = crossover_P(0.05, 0.20, s, h)
        if p0 is not None and p0 < 10:
            ax.plot([p0], [0], "o", ms=7, color=SERIES[3 + i], mec="white", mew=1.5, zorder=3)
    ax.axhline(0, color=TEXT_2, lw=1)
    ax.set(xlabel="Rainfall P (in)", ylabel="Q(λ = 0.05, Hawkins S) − Q(λ = 0.20, S) (in)",
           xlim=(0, 10), ylim=(-1.1, 0.25), title="Hawkins' conversion: more runoff, then less")
    ax.legend(loc="lower left", bbox_to_anchor=(0, 0.12))
    caption(ax, "Dots: crossover storm. Dotted: large-storm limit.\n"
                "Lean: hawkins_single_crossover_CN, hawkins_overpredicts_CN,\n"
                "hawkins_large_storm_error")
    save(fig, out, "nrcs_lambda_hawkins_error")


if __name__ == "__main__":
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/NRCS/figures")
    for f in (fig_retention, fig_runoff_curves, fig_water_balance, fig_proportionality,
              fig_marginal_rate, fig_large_storms, fig_runoff_vs_CN, fig_time_series,
              fig_lambda_runoff, fig_lambda_equivalent_S, fig_lambda_hawkins_error):
        f(out)
    print(f"Wrote NRCS figures to {out}")
