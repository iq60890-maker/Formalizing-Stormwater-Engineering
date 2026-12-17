"""Shared chart style for all formula plots (static PNG + SVG, light surface).

Categorical colours follow a fixed, colour-blind-validated order; never cycle them.
"""
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402

SURFACE = "#ffffff"
TEXT = "#191919"
TEXT_2 = "#666666"
GRID = "#e6e6e6"
SERIES = ["#257de0", "#f47230", "#00b894", "#f2a600",
          "#ee7fac", "#008a17", "#6a4ce2", "#ec4647"]

plt.rcParams.update({
    "figure.facecolor": SURFACE, "axes.facecolor": SURFACE,
    "axes.edgecolor": GRID, "axes.labelcolor": TEXT, "axes.titlecolor": TEXT,
    "axes.grid": True, "axes.axisbelow": True, "grid.color": GRID, "grid.linewidth": 0.8,
    "axes.spines.top": False, "axes.spines.right": False,
    "xtick.color": TEXT_2, "ytick.color": TEXT_2, "text.color": TEXT,
    "lines.linewidth": 2, "font.size": 10, "axes.titlesize": 12,
    "axes.titleweight": "bold", "axes.titlelocation": "left",
    "legend.frameon": False, "savefig.dpi": 160, "savefig.bbox": "tight",
})


def save(fig, outdir, name, formats=("png", "svg")):
    """Write `name.png` and `name.svg` (or only the given `formats`) into `outdir`."""
    outdir.mkdir(parents=True, exist_ok=True)
    for ext in formats:
        fig.savefig(outdir / f"{name}.{ext}", metadata={"Date": None} if ext == "svg" else None)
    plt.close(fig)


def caption(ax, text):
    """Small grey note under the plot naming the Lean theorems it illustrates."""
    ax.annotate(text, xy=(0, -0.16), xycoords="axes fraction", ha="left",
                va="top", fontsize=8.5, color=TEXT_2)
