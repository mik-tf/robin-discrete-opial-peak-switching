#!/usr/bin/env python3
"""Generate publication figures for the Robin-penalized discrete Opial paper (zero SciPy, zero collisions)."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

BLUE = "#0072B2"
ORANGE = "#D55E00"
GREEN = "#009E73"
PURPLE = "#CC79A7"
AMBER = "#E69F00"
SKY = "#56B4E9"
GREY = "#555555"

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def alpha_crit(N, j):
    return (N - j - 1) / (j * (2 * j - N))


def F_m(N, m, q, alpha):
    h = (q - 1.0) / (1.0 + alpha * q)
    return (q + 1.0) / m + (q - 1.0) / (N - m + h)


def solve_q(N, alpha):
    lo = 1.0 + 1e-12
    hi = float(N)
    for _ in range(90):
        mid = 0.5 * (lo + hi)
        val = min(F_m(N, m, mid, alpha) for m in range(1, N + 1))
        if val < 2.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=240, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def fig1_cascade():
    """Panel A: exact q(alpha) for N=8 with switch bands. Panel B: active peak staircase for N=8 and N=9."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.05))

    # Panel A: N=8
    N = 8
    alphas = np.linspace(0.0, 1.2, 600)
    qs = np.array([solve_q(N, a) for a in alphas])
    a6, a5 = alpha_crit(8, 6), alpha_crit(8, 5)  # 1/24, 1/5

    ax1.axvspan(0.0, a6, color=AMBER, alpha=0.14, lw=0)
    ax1.axvspan(a6, a5, color=SKY, alpha=0.14, lw=0)
    ax1.axvspan(a5, 1.2, color=GREEN, alpha=0.10, lw=0)
    ax1.axvline(a6, color=GREY, ls="--", lw=0.8)
    ax1.axvline(a5, color=GREY, ls="--", lw=0.8)
    ax1.axhline(4.0, color=GREY, ls=":", lw=0.9)

    ax1.plot(alphas, qs, color=BLUE, lw=1.6)
    ax1.scatter([0.0, a6, a5], [7.0, 6.0, 5.0], color=ORANGE, s=26, zorder=5)

    ax1.annotate(r"$\alpha_7=0,\ q=7$", xy=(0.0, 7.0), xytext=(0.24, 6.88),
                 fontsize=8.2, va="center",
                 arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.7})
    ax1.annotate(r"$\alpha_6=1/24,\ q=6$", xy=(a6, 6.0), xytext=(0.25, 6.05),
                 fontsize=8.2, va="center",
                 arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.7})
    ax1.annotate(r"$\alpha_5=1/5,\ q=5$", xy=(a5, 5.0), xytext=(0.30, 5.25),
                 fontsize=8.2, va="center",
                 arrowprops={"arrowstyle": "-", "color": GREY, "lw": 0.7})
    ax1.text(0.75, 3.82, r"pinned limit $N/2=4$", fontsize=8.2, color=GREY, ha="center", va="top")
    ax1.text(0.85, 4.78, r"unique peak $m=5$", fontsize=8.2, color=GREEN, ha="center", va="bottom")

    ax1.set_xlim(-0.02, 1.2)
    ax1.set_ylim(3.55, 7.35)
    ax1.set_xlabel(r"Robin penalty $\alpha$")
    ax1.set_ylabel(r"normalized constant $q(\alpha)=2C_8(\alpha)$")
    ax1.set_title(r"(a) Exact curve $q(\alpha)$ for $N=8$", fontsize=9.5, pad=8)

    # Panel B: Staircase m*(alpha) computed directly from alpha_crit(N, j)
    # N=8: j=7 (0), j=6 (1/24), j=5 (1/5) -> peaks 7, 6, 5; ties {j, j+1}
    x_max = 0.75
    sw8_j = [7, 6, 5]
    sw8 = [alpha_crit(8, j) for j in sw8_j] + [x_max]
    pk8 = [7, 6, 5]
    for i, m in enumerate(pk8):
        lbl = r"$N=8$ ($\alpha_7=0,\ \alpha_6=1/24,\ \alpha_5=1/5$)" if i == 0 else None
        ax2.plot([sw8[i], sw8[i + 1]], [m, m], color=BLUE, lw=1.8, label=lbl)
        if i > 0:
            ax2.plot([sw8[i], sw8[i]], [pk8[i - 1], m], color=BLUE, ls=":", lw=0.9)
    tie8_x = [alpha_crit(8, j) for j in sw8_j for _ in (0, 1)]
    tie8_y = [val for j in sw8_j for val in (j, j + 1)]
    ax2.scatter(tie8_x, tie8_y, color=BLUE, s=20, zorder=5)

    # N=9: j=8 (0), j=7 (1/35), j=6 (1/9), j=5 (3/5=0.6) -> peaks 8, 7, 6, 5
    sw9_j = [8, 7, 6, 5]
    sw9 = [alpha_crit(9, j) for j in sw9_j] + [x_max]
    pk9 = [8, 7, 6, 5]
    for i, m in enumerate(pk9):
        lbl = r"$N=9$ ($\alpha_8=0,\ \alpha_7=1/35,\ \alpha_6=1/9,\ \alpha_5=3/5$)" if i == 0 else None
        ax2.plot([sw9[i], sw9[i + 1]], [m, m], color=ORANGE, ls="--", lw=1.6, label=lbl)
        if i > 0:
            ax2.plot([sw9[i], sw9[i]], [pk9[i - 1], m], color=ORANGE, ls=":", lw=0.9)
    tie9_x = [alpha_crit(9, j) for j in sw9_j for _ in (0, 1)]
    tie9_y = [val for j in sw9_j for val in (j, j + 1)]
    ax2.scatter(tie9_x, tie9_y, facecolors="none", edgecolors=ORANGE, marker="s", s=32, lw=1.2, zorder=6)

    ax2.set_xlim(-0.025, x_max)
    ax2.set_ylim(4.5, 9.35)
    ax2.set_yticks([5, 6, 7, 8, 9])
    ax2.set_xlabel(r"Robin penalty $\alpha$")
    ax2.set_ylabel(r"active peak index $m^*(\alpha)$")
    ax2.set_title(r"(b) Sequential peak switching (no skipped peaks)", fontsize=9.5, pad=8)
    ax2.legend(loc="upper right", bbox_to_anchor=(0.99, 0.99), ncol=1, fontsize=7.6)

    # Magnified inset resolving alpha_7 = 1/35 (N=9) vs alpha_6 = 1/24 (N=8) near height 7
    axins = ax2.inset_axes([0.45, 0.42, 0.50, 0.34])
    for i, m in enumerate(pk8):
        if sw8[i] <= 0.065:
            axins.plot([sw8[i], min(sw8[i + 1], 0.065)], [m, m], color=BLUE, lw=1.6)
            if i > 0:
                axins.plot([sw8[i], sw8[i]], [pk8[i - 1], m], color=BLUE, ls=":", lw=0.9)
    axins.scatter(tie8_x, tie8_y, color=BLUE, s=16, zorder=5)
    for i, m in enumerate(pk9):
        if sw9[i] <= 0.065:
            axins.plot([sw9[i], min(sw9[i + 1], 0.065)], [m, m], color=ORANGE, ls="--", lw=1.5)
            if i > 0:
                axins.plot([sw9[i], sw9[i]], [pk9[i - 1], m], color=ORANGE, ls=":", lw=0.9)
    axins.scatter(tie9_x, tie9_y, facecolors="none", edgecolors=ORANGE, marker="s", s=26, lw=1.1, zorder=6)
    axins.set_xlim(-0.004, 0.062)
    axins.set_ylim(5.75, 8.25)
    axins.set_xticks([0.0, 1.0 / 35.0, 1.0 / 24.0])
    axins.set_xticklabels([r"$0$", r"$1/35$", r"$1/24$"], fontsize=7.0)
    axins.set_yticks([6, 7, 8])
    axins.tick_params(axis="y", labelsize=7.0)
    axins.set_title(r"zoom: $\alpha \in [0, 0.06]$", fontsize=7.4, pad=2)

    fig.tight_layout(w_pad=2.2)
    save(fig, "fig1_cascade")


def fig2_Fm_branches():
    """Plot F_m(q; 1/5) branches for N=8 at critical switch alpha_5 = 1/5."""
    N = 8
    alpha = alpha_crit(8, 5)
    qs = np.linspace(2.8, 6.6, 500)
    colors = {3: PURPLE, 4: SKY, 5: BLUE, 6: ORANGE, 7: GREEN, 8: AMBER}
    styles = {3: "-.", 4: ":", 5: "-", 6: "-", 7: "--", 8: "-."}

    fig, ax = plt.subplots(figsize=(5.6, 3.2))
    for m in (3, 4, 5, 6, 7, 8):
        vals = F_m(N, m, qs, alpha)
        ax.plot(qs, vals, color=colors[m], ls=styles[m], lw=1.45, label=rf"$m={m}$")

    ax.axhline(2.0, color=GREY, ls=":", lw=1.0)
    ax.scatter([5.0], [2.0], color="black", s=34, zorder=6)
    ax.annotate(r"exact tie $F_5=F_6=2$ at $q=5$", xy=(5.0, 2.0), xytext=(5.25, 1.48),
                fontsize=8.5, va="center",
                arrowprops={"arrowstyle": "->", "color": "black", "lw": 0.9})
    ax.text(6.48, 1.92, r"$F=2$", fontsize=8.3, color=GREY, ha="right", va="top")

    ax.set_xlim(2.8, 6.6)
    ax.set_ylim(1.25, 3.35)
    ax.set_xlabel(r"trial constant $q$")
    ax.set_ylabel(r"branch value $F_m(q;\,\alpha_5)$")
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.02), ncol=6, fontsize=8.5)
    fig.tight_layout()
    save(fig, "fig2_Fm_branches")


def fig3_extremizers():
    """Plot attaining sequences u_k (normalized to peak 1) for N=8 across optimal profiles."""
    N = 8
    ks = np.arange(N + 1)

    def path(m, q, alpha):
        h = (q - 1.0) / (1.0 + alpha * q)
        t = 1.0 if m == N else h / (N - m + h)
        return np.array([k / m if k <= m else 1.0 - (1.0 - t) * (k - m) / (N - m) for k in ks])

    cases = [
        (r"$\alpha=0,\ m=8$ (ramp)", 8, 7.0, 0.0, SKY, ":"),
        (r"$\alpha=0,\ m=7$ (tie)", 7, 7.0, 0.0, AMBER, "--"),
        (r"$\alpha=1/24,\ m=6$ (tie)", 6, 6.0, alpha_crit(8, 6), GREEN, "-."),
        (r"$\alpha=1/5,\ m=5$ (tie)", 5, 5.0, alpha_crit(8, 5), BLUE, "-"),
        (r"$\alpha=1/2,\ m=5$ ($t=4/15$)", 5, 4.6, 0.5, ORANGE, "-"),
    ]

    fig, ax = plt.subplots(figsize=(5.8, 3.2))
    for lbl, m, q, alpha, c, ls in cases:
        u = path(m, q, alpha)
        ax.plot(ks, u, color=c, ls=ls, lw=1.5, marker="o", ms=3.8, label=lbl)

    ax.set_xlim(-0.15, 8.15)
    ax.set_ylim(-0.04, 1.08)
    ax.set_xticks(ks)
    ax.set_xlabel(r"grid index $k$")
    ax.set_ylabel(r"normalized amplitude $u_k / u_m$")
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, 1.02), ncol=2, fontsize=8.2)
    fig.tight_layout()
    save(fig, "fig3_extremizers")


def main():
    fig1_cascade()
    fig2_Fm_branches()
    fig3_extremizers()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))


if __name__ == "__main__":
    main()
