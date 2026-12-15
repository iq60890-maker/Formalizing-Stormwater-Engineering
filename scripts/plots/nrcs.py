"""Figures for the NRCS Curve Number module (docs/NRCS/figures/).

Each function mirrors a Lean definition in StormwaterLean/NRCS/ (Basic.lean, and the
derivative formula of Monotonicity.lean) and each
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


if __name__ == "__main__":
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/NRCS/figures")
    for f in (fig_retention, fig_runoff_curves, fig_water_balance, fig_proportionality,
              fig_marginal_rate, fig_large_storms, fig_runoff_vs_CN):
        f(out)
    print(f"Wrote NRCS figures to {out}")
