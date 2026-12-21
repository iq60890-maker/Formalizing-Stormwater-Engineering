"""Figures for the routing module (docs/Routing/figures/).

Each function mirrors a Lean definition or a published table checked in
StormwaterLean/Routing/ and each figure names the theorems it illustrates. PNG only, one graph
per image.

Usage:  python3 scripts/plots/routing.py [output_dir]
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
def coeffs(dt, K, X):
    """mC1, mC2, mC3 (NEH eqs. 17-8 to 17-11)."""
    r = dt / K
    c0 = r + 2 * (1 - X)
    return (r + 2 * X) / c0, (r - 2 * X) / c0, (2 * (1 - X) - r) / c0


def musk_route(c1, c2, c3, o0, inflow):
    """muskRoute (eq. 17-7 at every interval)."""
    out = [o0]
    for n in range(1, len(inflow)):
        out.append(c1 * inflow[n - 1] + c2 * inflow[n] + c3 * out[-1])
    return out


# --- published tables (as entered in Example.lean) -----------------------------
T171 = [0.5 * k for k in range(19)]
I171 = [0, 1250, 2500, 3750, 5000, 4375, 3750, 3125, 2500, 1875, 1250, 625, 0, 0, 0, 0, 0, 0, 0]
O171 = [0, 290, 1016, 1887, 2881, 3620, 3827, 3645, 3292, 2851, 2336, 1778, 1173, 661, 348, 175,
        80, 42, 30]
WC_O = [0, 50, 150, 300, 800, 1500, 3500, 5000, 7000, 10000]
WC_P = [0, 168.6, 348.9, 643.9, 1701.4, 3350.0, 8355.6, 11575.0, 14722.2, 19263.9]

T172 = [0.5 * k for k in range(10)] + [4.6 + 0.1 * k for k in range(15)] + \
       [6.5 + 0.5 * k for k in range(8)]
I172 = [0, 70, 79, 84, 88, 99, 110, 128, 156, 245, 269, 308, 380, 522, 2002, 1049, 577, 393, 312,
        267, 217, 200, 184, 174, 164, 138, 118, 106, 94, 88, 82, 75, 67]
O172 = [0, 3, 9, 19, 31, 45, 59, 74, 92, 115, 119, 122, 127, 134, 212, 358, 363, 364, 364, 363,
        362, 360, 359, 357, 355, 249, 174, 147, 142, 137, 132, 126, 120]

T174 = [10.0 + 0.1 * k for k in range(37)]
I174 = [0.00, 0.74, 1.13, 1.63, 2.27, 3.06, 4.01, 5.15, 6.48, 8.03, 9.82, 11.89, 14.29, 17.09,
        20.37, 24.27, 29.31, 37.03, 50.70, 76.68, 119.72, 179.04, 254.20, 344.67, 442.98, 533.83,
        604.92, 652.85, 678.15, 684.18, 672.05, 645.30, 608.62, 562.41, 509.94, 459.53, 416.94]
O174 = [0.00, 0.26, 0.58, 0.97, 1.45, 2.04, 2.77, 3.65, 4.70, 5.93, 7.37, 9.04, 10.99, 13.25,
        15.88, 18.99, 22.80, 28.03, 36.33, 51.06, 76.15, 113.90, 165.53, 231.61, 309.81, 393.07,
        472.22, 540.06, 592.24, 627.28, 644.77, 645.72, 632.54, 606.97, 571.28, 529.89, 487.82]


def hydrograph(ax, t, inflow, outflow, unit):
    ax.plot(t, inflow, color=SERIES[0], marker="o", ms=3, label="inflow (printed)")
    ax.plot(t, outflow, color=SERIES[1], marker="o", ms=3, label="outflow (printed)")
    ip = int(np.argmax(inflow))
    op = int(np.argmax(outflow))
    ax.annotate(f"inflow peak {inflow[ip]:,g}", (t[ip], inflow[ip]), xytext=(8, 4),
                textcoords="offset points", color=SERIES[0], fontsize=9)
    ax.annotate(f"outflow peak {outflow[op]:,g}", (t[op], outflow[op]), xytext=(8, 4),
                textcoords="offset points", color=SERIES[1], fontsize=9)
    ax.set_ylabel(f"discharge ({unit})")
    ax.legend(loc="upper right")


# --- figures -------------------------------------------------------------------
def fig_ex171(out):
    fig, ax = plt.subplots(figsize=(7, 4.6))
    hydrograph(ax, T171, I171, O171, "ft³/s")
    ax.set_xlabel("time (h)")
    ax.set_title("NEH 630 Example 17-1: channel reach, storage-indication")
    caption(ax, "Outflow peak 3,827 < inflow peak 5,000; it occurs at 3.0 h, just after the "
            "inflow drops below the outflow (2.5 to 3.0 h).\nLean: ex171_peak, ex171_rises, "
            "ex171_col4, ex171_outflow (Routing/Example.lean); outflow_le_inflow_peak, "
            "peak_on_inflow.")
    save(fig, out, "routing_ex171_hydrographs")


def fig_working_curve(out):
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(WC_P, WC_O, color=SERIES[0], marker="o", ms=4,
            label="working curve  S₂/Δt + O₂/2  (Table 17-5)")
    top = 20000
    ax.plot([0, top], [0, top], color=TEXT_2, lw=1, ls=":", label="line of equal values")
    ax.set_xlim(0, top)
    ax.set_ylim(0, 10500)
    ax.set_xlabel("S₂/Δt + O₂/2 (ft³/s)")
    ax.set_ylabel("outflow O₂ (ft³/s)")
    ax.set_title("Working curve stays right of the line of equal values")
    ax.legend(loc="upper left")
    caption(ax, "Horizontal gap to the dotted line = S₂/Δt − O₂/2, which starts at 0 and "
            "increases: no negative outflow and peak attenuation.\nLean: ex171_carry "
            "(Routing/Example.lean); recession_nonneg_iff, outflow_nonneg, step_existsUnique "
            "(Continuity.lean); outflow_le_inflow_peak.")
    save(fig, out, "routing_working_curve")


def fig_ex172(out):
    fig, ax = plt.subplots(figsize=(7, 4.6))
    hydrograph(ax, T172, I172, O172, "ft³/s")
    ax.set_xlabel("time (days)")
    ax.set_title("NEH 630 Example 17-2: reservoir, storage-indication")
    caption(ax, "Outflow peak 364 at 5.3 to 5.4 days, where the falling inflow crosses it "
            "(393 → 312); Δt = 0.1 day from 4.5 to 6.0 days.\nLean: ex172_peak, ex172_rises, "
            "ex172_outflow, ex172_switch_4_5, ex172_peak_storage (Routing/Example.lean).")
    save(fig, out, "routing_ex172_reservoir")


def fig_ex174(out):
    fig, ax = plt.subplots(figsize=(7, 4.6))
    hydrograph(ax, T174, I174, O174, "ft³/s")
    recomputed = musk_route(0.028, 0.355, 0.617, 0.0, I174)
    ax.plot(T174, recomputed, color="#191919", lw=1, ls="--",
            label="eq. 17-7 with C = 0.028, 0.355, 0.617")
    ax.legend(loc="upper left")
    ax.set_xlabel("time (h)")
    ax.set_title("NEH 630 Example 17-4: Muskingum-Cunge")
    caption(ax, "Each printed outflow is within 0.0065 ft³/s of eq. 17-7 applied to the "
            "printed values; peak 645.72 at 13.1 h < 684.18 at 12.9 h.\nLean: ex174_table, "
            "ex174_peak, ex174_coeffs, ex174_nonneg (Routing/Example.lean); muskRoute_le.")
    save(fig, out, "routing_ex174_muskingum_cunge")


def fig_coeffs(out):
    X = 0.2
    r = np.linspace(0.05, 2.5, 500)
    c1, c2, c3 = coeffs(r, 1.0, X)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(r, c1, color=SERIES[0], label="C₁ (inflow, start)")
    ax.plot(r, c2, color=SERIES[1], label="C₂ (inflow, end)")
    ax.plot(r, c3, color=SERIES[2], label="C₃ (outflow, start)")
    ax.axhline(0, color=TEXT_2, lw=1)
    ax.axvspan(2 * X, 2 * (1 - X), color=SERIES[2], alpha=0.08)
    ax.text(2 * X + 0.03, -0.32, "all ≥ 0:  2|X| ≤ Δt/K ≤ 2(1 − X)", color=TEXT_2, fontsize=9)
    ax.set_xlabel("Δt / K")
    ax.set_ylabel("coefficient")
    ax.set_title("Muskingum coefficients for X = 0.2")
    ax.legend(loc="upper right")
    caption(ax, "The three always sum to 1; all are non-negative exactly in the shaded band.\n"
            "Lean: mC_sum, mC1_nonneg_iff, mC2_nonneg_iff, mC3_nonneg_iff, mC_nonneg_iff "
            "(Routing/Muskingum.lean).")
    save(fig, out, "routing_muskingum_coefficients")


def fig_limits(out):
    # Illustrative triangular inflow, K = 1 interval: linear reservoir, X = 0.25, translation.
    n = 25
    inflow = [0.0] * n
    for k in range(n):
        inflow[k] = max(0.0, 100 * (1 - abs(k - 5) / 4)) if k <= 9 else 0.0
    t = list(range(n))
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(t, inflow, color="#191919", lw=2.5, label="inflow")
    for X, col, lab in [(0.0, SERIES[0], "X = 0 (linear reservoir)"),
                        (0.25, SERIES[1], "X = 0.25"),
                        (0.5, SERIES[2], "X = 0.5 (pure translation)")]:
        c = coeffs(1.0, 1.0, X)
        ax.plot(t, musk_route(*c, 0.0, inflow), color=col, marker="o", ms=3, label=lab)
    ax.set_xlabel("time (intervals, Δt = K)")
    ax.set_ylabel("discharge (illustrative units)")
    ax.set_title("Muskingum between its two limits (Δt = K)")
    ax.legend(loc="upper right")
    caption(ax, "Illustrative hydrograph. X = 0.5 shifts the inflow one interval unchanged; "
            "smaller X attenuates more.\nLean: musk_translation, muskRoute_translation, "
            "musk_X0_eq_indication, musk_X0_coeffs, muskRoute_le (Routing/Muskingum.lean).")
    save(fig, out, "routing_muskingum_limits")


def fig_mc_region(out):
    cg = np.linspace(0, 2.0, 400)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    dg = np.linspace(0, 4.5, 400)
    lo = np.abs(1 - dg)
    hi = 1 + dg
    ax.fill_betweenx(dg, lo, np.minimum(hi, 2.0), color=SERIES[0], alpha=0.12,
                     label="all coefficients ≥ 0:  |1 − Dg| ≤ Cg ≤ 1 + Dg")
    ax.plot(cg, np.exp(2.3 * cg), color=SERIES[1], label="accuracy limit  Dg = e^{2.3 Cg}")
    ax.plot([360 / 605.07], [1.508], "o", color="#191919", ms=7,
            label="Example 17-4: Cg = 0.595, Dg = 1.508")
    ax.set_xlim(0, 2.0)
    ax.set_ylim(0, 4.5)
    ax.set_xlabel("Courant number Cg = Δt / K")
    ax.set_ylabel("grid Reynolds number Dg = 1 − 2X")
    ax.set_title("Muskingum-Cunge: where the coefficients are non-negative")
    ax.legend(loc="upper right")
    caption(ax, "Within the accuracy limit means below the orange curve (eq. 17-36).\n"
            "Lean: mc_coeffs, mc_nonneg_iff, gridReynolds_eq, courant_eq_dt_div_K, "
            "criticalDg_strictMono (Cunge.lean); ex174_within_limit, ex174_nonneg.")
    save(fig, out, "routing_mc_nonneg_region")


def fig_x_vs_dx(out):
    # Example 17-4 hydraulics: Q = 684.18, T = 44.6, S = 0.00091, c = 4.297
    Q, T, S, c = 684.18, 44.6, 0.00091, 4.297
    dx = np.linspace(500, 12000, 500)
    X = 0.5 * (1 - Q / (T * S * c * dx))
    d0 = Q / (T * S * c)
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(dx, X, color=SERIES[0], label="X = ½ (1 − Q / (T S c Δx))  (eq. 17-20)")
    ax.axhline(0.5, color=TEXT_2, lw=1, ls=":")
    ax.axhline(0, color=TEXT_2, lw=1)
    ax.axvline(d0, color=TEXT_2, lw=1, ls=":")
    ax.text(d0 + 150, -1.4, f"X = 0 at Δx = Q/(T S c) ≈ {d0:,.0f} ft", color=TEXT_2, fontsize=9)
    ax.plot([2600], [0.5 * (1 - Q / (T * S * c * 2600))], "o", color=SERIES[1], ms=7,
            label="Example 17-4: Δx = 2,600 ft, X = −0.254")
    ax.set_ylim(-2.5, 0.7)
    ax.set_xlabel("routing distance step Δx (ft)")
    ax.set_ylabel("weighting factor X")
    ax.set_title("Muskingum-Cunge X rises with Δx and stays below ½")
    ax.legend(loc="lower right")
    caption(ax, "Hydraulics of Example 17-4. Lean: mcX_iff_diffusivity, mcX_lt_half, "
            "mcX_nonneg_iff, mcX_strictMonoOn (Cunge.lean); ex174_X.")
    save(fig, out, "routing_mc_weighting_factor")


# --- Step 5: table lookup (Routing/Table.lean) ---------------------------------
E172 = [580, 581.2, 582.2, 583.2, 584.2, 585, 587, 587.5, 588, 588.5, 590, 592, 595]
ST172 = [0, 64.5, 118.3, 172.1, 225.9, 268.9, 423.8, 462.5, 501.2, 539.9, 656.1, 863.5, 1174.5]


def lookup(xs, ys, x):
    """`lookup` in Routing/Table.lean: None outside [x0, xn], else the straight-line reading."""
    if x < xs[0]:
        return None
    for i in range(len(xs) - 1):
        if x <= xs[i + 1]:
            return ys[i] + (x - xs[i]) / (xs[i + 1] - xs[i]) * (ys[i + 1] - ys[i])
    return None


def fig_table_lookup(out):
    """Black and white: rows as circles, reading as a solid line, refusals hatched."""
    fig, ax = plt.subplots(figsize=(7, 4.6))
    xs = np.linspace(E172[0], E172[-1], 400)
    ax.plot(xs, [lookup(E172, ST172, x) for x in xs], color="black", lw=1.6,
            label="straight-line reading between rows")
    ax.plot(E172, ST172, ls="none", marker="o", ms=5, mfc="white", mec="black",
            label="Table 17-11 rows")
    lo, hi = 578.5, 596.5
    ax.axvspan(lo, E172[0], facecolor="white", edgecolor="black", hatch="///", lw=0)
    ax.axvspan(E172[-1], hi, facecolor="white", edgecolor="black", hatch="///", lw=0)
    ax.text(579.25, 1000, "below\ntable:\nerror", ha="center", fontsize=8.5,
            bbox=dict(facecolor="white", edgecolor="black", lw=0.6))
    ax.text(595.75, 400, "above\ntable:\nerror", ha="center", fontsize=8.5,
            bbox=dict(facecolor="white", edgecolor="black", lw=0.6))
    h, v = 589.875, 7757 / 12
    ax.plot([h, h], [0, v], color="black", lw=1, ls="--")
    ax.plot([lo, h], [v, v], color="black", lw=1, ls="--")
    ax.annotate("peak: 589.875 ft ↔ 646.42 ft³/s-days\n(storage reads back the same stage)",
                xy=(h, v), xytext=(581, 900), fontsize=8.5,
                arrowprops=dict(arrowstyle="->", color="black", lw=0.8))
    ax.set_xlim(lo, hi)
    ax.set_ylim(0, 1300)
    ax.set_xlabel("elevation (ft)")
    ax.set_ylabel("storage (ft³/s-days)")
    ax.set_title("Table lookup: a reading inside the data, an error outside it")
    ax.legend(loc="lower right", bbox_to_anchor=(0.93, 0.02), frameon=True, facecolor="white",
              edgecolor="black")
    caption(ax, "NEH 630 Ex. 17-2, Table 17-11. The curve passes through every row, rises, has no "
            "jumps; swapping columns inverts it.\nLean: lookup_eq_below_iff, lookup_eq_above_iff, "
            "seg_node, seg_strictMono, continuousOn_seg, seg_swap, neh_round_trip (Routing/Table.lean).")
    save(fig, out, "routing_table_lookup")


O172T = [0, 11.6, 32.8, 60.3, 92.8, 114.6, 149, 203.6, 289, 353, 365, 382, 401]


def fig_pond_bracket(out):
    """Black and white: psi(h) for Ex. 17-2 and the three outcomes of the bracket check."""
    dt = 0.5
    hs = np.linspace(E172[0], E172[-1], 600)
    psi = [lookup(E172, ST172, h) / dt + lookup(E172, O172T, h) / 2 for h in hs]
    top = psi[-1]
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(hs, psi, color="black", lw=1.8, label="ψ(h) = V(h)/Δt + Q(h)/2,  Δt = 0.5 day")
    ax.axvspan(578.5, E172[0], facecolor="white", edgecolor="black", hatch="///", lw=0)
    ax.axvspan(E172[-1], 596.5, facecolor="white", edgecolor="black", hatch="///", lw=0)
    # r = 603: solvable
    r = 603
    h603 = np.interp(r, psi, hs)
    ax.plot([578.5, h603], [r, r], color="black", lw=1, ls="--")
    ax.plot([h603, h603], [-300, r], color="black", lw=1, ls="--")
    ax.plot([h603], [r], marker="o", ms=6, mfc="white", mec="black")
    ax.annotate(f"r = 603 (step at 4.5 days): one level, {h603:.2f} ft", xy=(h603, r),
                xytext=(585.6, 330), fontsize=8.5,
                arrowprops=dict(arrowstyle="->", color="black", lw=0.8))
    # r = 2600: above the top
    ax.plot([578.5, 596.5], [2600, 2600], color="black", lw=1, ls=":")
    ax.text(580.3, 2680, "r = 2,600 > ψ(595) = 2,549.5: aboveTop (overtopping), no number returned",
            fontsize=8.5, bbox=dict(facecolor="white", edgecolor="none", pad=1))
    # r = -100: below the bottom
    ax.plot([578.5, 596.5], [-100, -100], color="black", lw=1, ls="-.")
    ax.text(580.3, -250, "r < 0 = ψ(580): belowBottom (Δt too long on the recession)", fontsize=8.5,
            bbox=dict(facecolor="white", edgecolor="none", pad=1))
    ax.set_xlim(578.5, 596.5)
    ax.set_ylim(-320, 2900)
    ax.set_xlabel("water level h (ft)")
    ax.set_ylabel("storage indication ψ (ft³/s)")
    ax.set_title("A step has a level in [580, 595] ft exactly when ψ(580) ≤ r ≤ ψ(595)")
    ax.legend(loc="upper left", bbox_to_anchor=(0.0, 0.9), frameon=True, facecolor="white",
              edgecolor="black")
    caption(ax, "NEH 630 Ex. 17-2, Table 17-11, solved for the level. ψ rises strictly and has no "
            "jumps, so a root exists iff r is between the ends, and is unique.\nLean: root_exists_iff, "
            "root_existsUnique, checkBracket_eq_ok_iff, no_root_of_aboveTop, no_root_of_belowBottom, "
            "tablePond_psi, ex172_checkBracket (Routing/Pond.lean).")
    save(fig, out, "routing_pond_bracket")


def bisect_trace(f, r, eps, n, a, b):
    """bisect (Routing/Bisection.lean), recording the bracket after every pass."""
    trace = [(a, b)]
    for _ in range(n):
        if f(b) - f(a) <= eps:
            break
        m = a + (b - a) / 2
        if not (a < m < b):
            break
        if f(m) <= r:
            a = m
        else:
            b = m
        trace.append((a, b))
    return trace


def fig_bisection(out):
    """Black and white: bracket width per pass, Float run vs the proven (b - a)/2^n."""
    dt = 0.5

    def psi(h):
        return lookup(E172, ST172, h) / dt + lookup(E172, O172T, h) / 2

    tr = bisect_trace(psi, 603.0, 0.0, 200, 580.0, 595.0)
    widths = [b - a for a, b in tr]
    resid = [psi(b) - psi(a) for a, b in tr]
    k = np.arange(len(widths))
    fig, ax = plt.subplots(figsize=(7, 4.6))
    kk = np.arange(0, 70)
    ax.semilogy(kk, 15.0 / 2.0 ** kk, color="black", lw=1, ls="--",
                label="proven width (b − a)/2ⁿ = 15 ft/2ⁿ (exact arithmetic)")
    ax.semilogy(k, widths, ls="none", marker="o", ms=3.5, mfc="white", mec="black",
                label="bracket width, Float run (ft)")
    ax.semilogy(k, resid, ls="none", marker="s", ms=3, mfc="black", mec="black",
                label="reported residual bound ψ(b′) − ψ(a′) (ft³/s)")
    last = len(widths) - 1
    ax.annotate(f"Float stops by itself after {last} passes:\nmidpoint no longer strictly inside\n"
                f"(width {widths[-1]:.1e} ft = one Float spacing near 584 ft)",
                xy=(last, widths[-1]), xytext=(22, 1e-19), fontsize=8.5,
                arrowprops=dict(arrowstyle="->", color="black", lw=0.8),
                bbox=dict(facecolor="white", edgecolor="black", lw=0.6))
    ax.set_xlim(-1, 70)
    ax.set_ylim(1e-21, 1e4)
    ax.set_xlabel("bisection pass n")
    ax.set_ylabel("width (ft) or residual bound (ft³/s)")
    ax.set_title("Bisection on one step: width halves each pass until Float runs out of digits")
    ax.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="black")
    caption(ax, "NEH 630 Ex. 17-2, step at 4.5 days (r = 603 ft³/s, bracket 580–595 ft, Δt = 0.5 day).\n"
            "Proven over exact numbers: width ≤ (b − a)/2ⁿ, root inside, |level − root| ≤ width/2,\n"
            "|ψ(level) − r| ≤ ψ(b′) − ψ(a′). Float points are measured, not proven.\n"
            "Lean: bisect_width, root_mem_bisect, mid_bisect_error, resid_bisect (Routing/Bisection.lean).")
    save(fig, out, "routing_bisection")


def fig_float_model(out):
    """Black and white: measured Float error in psi vs the bound proven under the rounding model."""
    from fractions import Fraction as Fr
    u = Fr(1, 2 ** 53)
    E = [float(Fr(x).limit_denominator(1000)) for x in E172]
    S = [float(Fr(y).limit_denominator(1000)) for y in ST172]
    O = [float(Fr(y).limit_denominator(1000)) for y in O172T]

    def seg_f(xs, ys, x):  # Table.seg on doubles, same operation order as Table.lerp
        for i in range(len(xs) - 1):
            if x <= xs[i + 1]:
                return ys[i] + (x - xs[i]) / (xs[i + 1] - xs[i]) * (ys[i + 1] - ys[i])
        return 0.0

    def seg_q(xs, ys, x):
        for i in range(len(xs) - 1):
            if x <= xs[i + 1]:
                return ys[i] + (x - xs[i]) / (xs[i + 1] - xs[i]) * (ys[i + 1] - ys[i]), i
        return Fr(0), None

    EQ, SQ, OQ = [Fr(x) for x in E], [Fr(y) for y in S], [Fr(y) for y in O]

    def bound(x):
        v, i = seg_q(EQ, SQ, x)
        q, _ = seg_q(EQ, OQ, x)
        bV = 8 * u * (abs(SQ[i]) + abs(SQ[i + 1] - SQ[i]))
        bQ = 8 * u * (abs(OQ[i]) + abs(OQ[i + 1] - OQ[i]))
        return (1 + u) ** 2 * (bV / Fr(1, 2) + bQ / 2) + 3 * u * (abs(v) / Fr(1, 2) + abs(q) / 2)

    hs = [580.0 + i / 200.0 for i in range(3001)]
    err, bnd = [], []
    for h in hs:
        pf = seg_f(E, S, h) / 0.5 + seg_f(E, O, h) / 2.0
        hq = Fr(h)
        pq = seg_q(EQ, SQ, hq)[0] / Fr(1, 2) + seg_q(EQ, OQ, hq)[0] / 2
        err.append(float(abs(Fr(pf) - pq)))
        bnd.append(float(bound(hq)))
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.semilogy(hs, bnd, color="black", lw=1.6, label="bound proven under the rounding model")
    pos = [(h, e) for h, e in zip(hs, err) if e > 0]
    ax.semilogy([p[0] for p in pos], [p[1] for p in pos], ls="none", marker=".", ms=2.5,
                color="black", label="measured |Float ψ − exact ψ| (nonzero values)")
    zeros = len(err) - len(pos)
    ratio = max(e / b for e, b in zip(err, bnd))
    ax.text(588.3, 1.4e-17, f"{zeros} of {len(err)} levels: Float ψ exact (error 0, not drawn)\n"
            f"largest error / bound = {ratio:.2f}", fontsize=8.5,
            bbox=dict(facecolor="white", edgecolor="black", lw=0.6))
    ax.set_xlim(579.5, 595.5)
    ax.set_ylim(1e-17, 1e-10)
    ax.set_xlabel("water level h (ft)")
    ax.set_ylabel("error in ψ (ft³/s)")
    ax.set_title("Float error in ψ = V/Δt + Q/2 stays inside the proven bound")
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="black")
    caption(ax, "NEH 630 Ex. 17-2 tables as stored in double precision, Δt = 0.5 day, 3,001 levels. "
            "Exact ψ computed in fractions\nfrom the same stored numbers. Bound: lerp_eval_err and "
            "psi_eval_err (Routing/FloatModel.lean), u = 2⁻⁵³.\nThe bound is a theorem about the "
            "rounding model; the points are measurements of the hardware.")
    save(fig, out, "routing_float_model")


def fig_benchmark(out):
    """Black and white: Ex. 17-2 outflow computed from the inflow alone vs the printed table."""
    I35 = I172[:10] + [I172[9]] + I172[10:25] + [I172[24]] + I172[25:]
    O35 = O172[:10] + [O172[9]] + O172[10:25] + [O172[24]] + O172[25:]
    T35 = T172[:10] + [T172[9]] + T172[10:25] + [T172[24]] + T172[25:]

    def V(h):
        return lookup(E172, ST172, h)

    def Q(h):
        return lookup(E172, O172T, h)

    def psi(dt, h):
        return V(h) / dt + Q(h) / 2

    def solve(dt, r):
        a, b = 580.0, 595.0
        for _ in range(60):
            m = a + (b - a) / 2
            if not (a < m < b):
                break
            if psi(dt, m) <= r:
                a = m
            else:
                b = m
        return a + (b - a) / 2

    hs = [580.0]
    for n in range(1, 35):
        if n in (10, 26):
            hs.append(hs[-1])
            continue
        dt = 0.1 if 11 <= n <= 25 else 0.5
        r = (I35[n - 1] + I35[n]) / 2 + V(hs[-1]) / dt - Q(hs[-1]) / 2
        hs.append(solve(dt, r))
    qs = [Q(h) for h in hs]
    dev = max(abs(a - b) for a, b in zip(qs, O35))
    fig, ax = plt.subplots(figsize=(7, 4.6))
    ax.plot(T35, I35, color="black", lw=1, ls="--", label="inflow (printed, Table 17-12)")
    ax.plot(T35, O35, ls="none", marker="o", ms=5, mfc="white", mec="black",
            label="outflow printed in Table 17-12")
    ax.plot(T35, qs, color="black", lw=1.6, label="outflow computed from the inflow alone")
    ax.annotate("inflow peak 2,002 ft³/s\nat 5.0 days (off scale)", xy=(5.02, 700),
                xytext=(6.3, 590), fontsize=8.5,
                bbox=dict(facecolor="white", edgecolor="none", pad=1),
                arrowprops=dict(arrowstyle="->", color="black", lw=0.8))
    ax.text(6.3, 420, f"largest difference {dev:.2f} ft³/s (35 rows)\n"
            f"computed peak {max(qs):.2f} ft³/s, printed 364\n"
            f"computed peak level {max(hs):.3f} ft, printed 589.9",
            fontsize=8.5, bbox=dict(facecolor="white", edgecolor="black", lw=0.6))
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 720)
    ax.set_xlabel("time (days)")
    ax.set_ylabel("discharge (ft³/s)")
    ax.set_title("NEH Example 17-2 recomputed: level form, bisection, from inflow alone")
    ax.legend(loc="upper left", frameon=True, facecolor="white", edgecolor="black")
    caption(ax, "Table 17-11 elevation, discharge, storage; Δt = 0.5 day, 0.1 day from 4.5 to 6.0 "
            "days, then 0.5 day.\nThe handbook rounds to whole ft³/s; the run does not.\nLean: "
            "ex172_bench_H (exact fractions, kernel-checked), ex172_bench_O, ex171_bench "
            "(Routing/Benchmark.lean).")
    save(fig, out, "routing_benchmark_ex172")


def main():
    out = Path(sys.argv[1] if len(sys.argv) > 1 else "docs/Routing/figures")
    fig_ex171(out)
    fig_working_curve(out)
    fig_ex172(out)
    fig_ex174(out)
    fig_coeffs(out)
    fig_limits(out)
    fig_mc_region(out)
    fig_x_vs_dx(out)
    fig_table_lookup(out)
    fig_pond_bracket(out)
    fig_bisection(out)
    fig_float_model(out)
    fig_benchmark(out)


if __name__ == "__main__":
    main()
