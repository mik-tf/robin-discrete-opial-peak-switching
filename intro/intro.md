---
title: "How a boundary spring flips the peak: an introduction to the Robin discrete Opial inequality"
description: "A plain-language introduction to the sharp Robin-penalized discrete Opial inequality: tightening an endpoint spring forces the optimal mountain profile to step its summit leftwards one grid point at a time."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "How a boundary spring flips the peak"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Consider a chain of $N \ge 3$ elastic steps starting at height zero. Discrete Opial inequalities [Opi60; Won67] compare the sum of absolute heights times jump sizes against the total squared step energy of the chain. When the far end is free, one worst-case chain climbs steadily in a straight ramp. When the far end is nailed down to zero, a worst-case chain climbs to the middle (symmetric for even $N$, or asymmetric for odd $N$, peaking at $m = 2$ when $N = 3$) and drops back down like a tent. What happens when we attach a spring of stiffness $\alpha$ at the far end? This short introduction explains the exact answer proved in the accompanying paper: as the spring stiffens, the summit of the worst-case chain marches backwards one grid point at a time, switching neatly between adjacent peaks at exact fractional stiffness values without ever skipping a site.

**Keywords.** Discrete Opial inequality; boundary penalty; sharp constants; extremal sequences; peak switching.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822589](https://doi.org/10.5281/zenodo.25822589). This text is licensed under CC BY 4.0.*

# A chain anchored at one end {#sec.chain}

Imagine a row of $N + 1$ fence posts (with $N \ge 3$) at positions $0, 1, \dots, N$ and signed heights $u_0, u_1, \dots, u_N$. The first post is bolted to the ground, so $u_0 = 0$. At each step from post $k$ to post $k + 1$, the chain changes height by $u_{k+1} - u_k$.

We compare two quantities. The numerator $R(u) = \sum_{k=0}^{N-1} |u_k| |u_{k+1} - u_k|$ adds up each post's absolute height times the size of the jump to the next post. The denominator adds up the squared jumps, plus a boundary spring penalty $\alpha u_N^2$ that resists lifting the far end:
$$E(u) + \alpha u_N^2 = \sum_{k=0}^{N-1} |u_{k+1} - u_k|^2 + \alpha u_N^2.$$
The problem is to find the maximum possible ratio $C_N(\alpha) = \max_{u_0 = 0,\, u \ne 0} R(u) / (E(u) + \alpha u_N^2)$, and to see which chains achieve it.

# Free ends, pinned ends, and the spring between them {#sec.spring}

Two extreme cases for $N \ge 3$ go back to the classical discrete and time-scale literature following Opial [Opi60], Wong [Won67], and Lasota [Las68] (see also [AP95; BMS15]):

- **Free end ($\alpha = 0$).** There is no penalty for ending high. To make $R(u)$ as large as possible relative to $E(u)$, one optimal chain climbs in a steady straight ramp $u_k = k$, reaching height $N$ at the end (and a second optimal profile peaks at $N - 1$ and drops slightly at the last step). For $N = 8$, the optimal ratio is $C_8(0) = 7/2$.
- **Pinned end ($\alpha \to +\infty$, $N \ge 3$).** The penalty forces $u_N = 0$, so the chain must return to the ground. For even $N \ge 4$, a symmetric tent peaking at $N/2$ is one optimizer (alongside its neighbor peaking at $N/2 + 1$), while for odd $N \ge 3$, an asymmetric tent peaks at $(N + 1)/2$ (for instance peaking at $m = 2$ when $N = 3$; note that for $N = 3$ there is no positive switching penalty). For $N = 8$, the ratio drops to $C_8(\infty) = 4/2 = 2$.

For a finite spring stiffness $\alpha > 0$, the far end $u_N$ does not have to stay at zero, yet lifting it costs energy. The chain must compromise between climbing high and keeping $u_N$ small. Set $q(\alpha) := 2 C_N(\alpha)$.

# Why the summit never jumps over a post {#sec.cascade}

Because the peak index $m$ must be a whole number between $1$ and $N$, the shape cannot shift its summit continuously. Instead, as $\alpha$ grows, the optimal peak stays locked on one post for an entire interval of stiffness values, and then flips to the neighbor one step to the left.

For $N = 8$, the transitions happen at a tie at zero and two positive switches, at $1/24$ and $1/5$:

| Spring stiffness $\alpha$ | Exact constant $q = 2 C_8(\alpha)$ | Optimal peak post(s) $m^*$ | Endpoint ratio $u_8 / u_m$ |
|:---|:---:|:---:|:---|
| $\alpha = 0$ | $7$ | $7$ and $8$ | $6/7$ and $1$ |
| $0 < \alpha < 1/24$ | $6 < q < 7$ | $7$ | decreases from $6/7$ to $4/5$ |
| $\alpha = 1/24$ | $6$ | $6$ and $7$ | $2/3$ and $4/5$ |
| $1/24 < \alpha < 1/5$ | $5 < q < 6$ | $6$ | decreases from $2/3$ to $1/2$ |
| $\alpha = 1/5$ | $5$ | $5$ and $6$ | $2/5$ and $1/2$ |
| $\alpha > 1/5$ | $4 < q < 5$ | $5$ | decreases from $2/5$ toward $0$ |

: Exact peak-switching cascade for an eight-step chain ($N = 8$).\label{tab:intro8}

Even at $\alpha = 0$, two shapes tie for first place: the straight ramp ($m = 8$, which has no descending segment) and a chain that peaks at $m = 7$ and takes one small step down to $6/7$ at the end. Once $\alpha > 0$, the ramp immediately loses, and the peak steps cleanly down from $7$ to $6$ at $\alpha = 1/24$, and from $6$ to $5$ at $\alpha = 1/5$.

![Exact curve $q(\alpha) = 2C_8(\alpha)$ for an eight-step chain (panel a) and sequential peak-switching staircases for $N = 8$ and $N = 9$ (panel b). Every intermediate integer peak is visited without skipping.](../figures/fig1_cascade.png){width=96%}

<!-- audio-description
Figure 1 shows two panels: panel (a) plots the decreasing curve q(alpha) = 2 C_8(alpha) passing through exact switch points (0, 7), (1/24, 6), and (1/5, 5) toward the limit 4; panel (b) shows the active peak staircase stepping down one integer at a time for N = 8 and N = 9.
-->

The ramp peaks at $N$ and ties only at zero. For positive stiffness, the peak visits every post from $N - 1$ down to $\lfloor N/2 \rfloor + 1$, one at a time.

# Three simple ingredients behind the proof {#sec.proofidea}

Why must every best chain (for $N \ge 3$ and finite $\alpha \ge 0$) be a clean single-peak tent with straight sides? The proof rests on three elementary rules:

1. **Never cross zero at the optimum.** Taking the absolute value $|u_k|$ leaves the endpoint penalty $\alpha u_N^2$ unchanged and, compared at the optimal threshold $q = 2 C_N(\alpha) > 1$, strictly increases the signed surplus $2 R(u) - q(E(u) + \alpha u_N^2)$ (twice the numerator minus the scaled denominator) whenever two consecutive posts have opposite signs. An optimal chain can never cross zero (and touching zero at an interior post is excluded once the optimal shape is identified).
2. **Never dip and climb again.** After folding signs, write $d_i \ge 0$ for the size of a downward step at $i$ and $p_j \ge 0$ for the size of an upward step at $j$. An exact algebraic identity shows that any downward step followed later by an upward step ($i < j$) incurs a strict penalty $-4 d_i p_j < 0$ without saving energy. Every optimal chain climbs first and descends afterward.
3. **Keep steps equal on each slope.** By Cauchy's inequality, unequal steps on the rising slope waste energy, and because $q - 1 > 0$ on the descending slope, unequal drops waste energy there as well. Thus every optimal nonnegative profile $|u|$ consists of two straight line segments meeting at a single peak $m$ (or a single rising ramp with empty descent when $m = N$ at $\alpha = 0$), with exact endpoint height determined by balancing the slope energy against the spring penalty $\alpha u_N^2$ (negative multiples invert the profile to a valley at $m$).

Notice in Figure 2 that the two profiles peaking at post $5$ share their entire rising slope and differ only in how sharply they descend to the right endpoint.

![Normalized optimal profiles for $N = 8$ across five optimal choices, illustrating the summit moving leftwards from $k = 8$ to $k = 5$ and the far endpoint lowering as $\alpha$ increases.](../figures/fig3_extremizers.png){width=86%}

<!-- audio-description
Figure 2 plots normalized optimal profiles u_k / u_m against grid index k = 0..8 for five optimal choices at N = 8, showing linear rises to peak k = m and linear descents (empty for the m = 8 ramp) to the right endpoint.
-->

At a tie, two peaks are possible. Once we choose a peak and normalize its height, the slopes are fixed.

# Scope and verification {#sec.scope}

The main results cover all finite grid lengths $N \ge 3$ and all nonnegative finite Robin penalties $\alpha \ge 0$ (together with the degenerate boundary lengths $N = 1, 2, 3$ described in the main paper). Continuous differential Opial inequalities, higher-order differences, and negative boundary penalties lie outside the scope of this work.

The algebraic reductions, branch-switching identities, fixed-$q$ upper bound, and attaining witnesses are formally checked in Lean 4 and cross-checked in exact arithmetic and high-precision sampling across $N = 3..30$, while the real-analytic continuity, monotonicity, branch inversion, and necessity arguments are proved in the accompanying research paper (where all verification files and reproduction commands are detailed).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to A. Lasota, whose treatment of discrete boundary value problems in *A discrete boundary value problem*, Annales Polonici Mathematici, is the starting point of the boundary-penalty problem studied in this paper.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.paper .unnumbered}

The full theorems, algebraic identities, and formal proofs appear in the accompanying research paper, *Sharp Constant and Peak-Switching Cascade in the Robin-Penalized Discrete Opial Inequality* (referenced in this repository alongside the verification materials).

# References {#sec.refs .unnumbered}

- **[AP95]** R. P. Agarwal, P. Y. H. Pang, *Opial Inequalities with Applications in Differential and Difference Equations*, Kluwer Academic Publishers, Dordrecht, 1995, doi:10.1007/978-94-015-8426-5.
- **[BMS15]** M. Bohner, R. R. Mahmoud, S. H. Saker, *Discrete, continuous, delta, nabla, and diamond-alpha Opial inequalities*, Math. Inequal. Appl. **18** (2015), no. 3, 923-940, doi:10.7153/mia-18-69.
- **[Las68]** A. Lasota, *A discrete boundary value problem*, Ann. Polon. Math. **20** (1968), no. 2, 183-190, doi:10.4064/ap-20-2-183-190.
- **[Opi60]** Z. Opial, *Sur une inégalité*, Ann. Polon. Math. **8** (1960), no. 1, 29-32, doi:10.4064/ap-8-1-29-32.
- **[Won67]** J. S. W. Wong, *A discrete analogue of Opial's inequality*, Canad. Math. Bull. **10** (1967), no. 1, 115-118, doi:10.4153/cmb-1967-013-3.
