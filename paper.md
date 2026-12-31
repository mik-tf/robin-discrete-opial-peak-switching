---
title: "Sharp Constant and Peak-Switching Cascade in the Robin-Penalized Discrete Opial Inequality"
description: "For N >= 3 and finite Robin boundary penalty alpha >= 0, we determine the exact sharp discrete Opial constant C_N(alpha), prove that its unique root law steps sequentially through consecutive peaks without skipping any peak at explicit rational critical penalties alpha_j, and classify all attaining sequences up to scale."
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
header_title: "Robin-penalized discrete Opial inequality"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Fix an integer $N \ge 3$ and a finite Robin boundary penalty $\alpha \ge 0$. Over all nonzero real sequences $u = (u_0, u_1, \dots, u_N)$ anchored at $u_0 = 0$, we determine the exact sharp constant $C_N(\alpha)$ in the Robin-penalized discrete Opial inequality
$$\sum_{k=0}^{N-1} |u_k|\,|u_{k+1} - u_k| \le C_N(\alpha)\left(\sum_{k=0}^{N-1} |u_{k+1} - u_k|^2 + \alpha u_N^2\right).$$
Setting $q = 2 C_N(\alpha)$ and $h(q,\alpha) = (q - 1)/(1 + \alpha q)$, we prove that $q(\alpha)$ is the unique root in $(1, N)$ of $\min_{1 \le m \le N} F_m(q;\alpha) = 2$, where $F_m(q;\alpha) = (q + 1)/m + (q - 1)/(N - m + h(q,\alpha))$. As $\alpha$ increases from $0$ to $+\infty$, $q(\alpha)$ interpolates strictly and continuously from the classical free-endpoint value $N - 1$ to the classical pinned-endpoint value $N/2$ (even $N$) or $(N^2 + 1)/(2N)$ (odd $N$). At every non-integer $q(\alpha)$, there is a unique active peak index $m = \lceil q(\alpha) \rceil$; at every integer $j$ with $N/2 < j \le N - 1$, exactly two consecutive peaks $j$ and $j + 1$ tie at the rational critical penalty $\alpha_j = (N - j - 1)/(j(2j - N))$, so no peak is ever skipped. On every attaining sequence $u$, $|u|$ is unimodal, linear-rising to peak $m$, and linear-falling to an exact positive endpoint ratio (with empty descent when $m = N$ at $\alpha = 0$), and $u$ itself is a nonzero positive or negative multiple of this profile. The proof combines sign folding, an exact prefix-sum inversion identity, finite Cauchy-Schwarz and square completion, and a rational difference law for the branch thresholds; the algebraic reductions, branch-switching identities, fixed-$q$ upper bound, and explicit attaining witnesses are formalized in Lean 4 alongside an exact rational C99 checker for $N = 3..30$.

**Keywords.** Discrete Opial inequality, Robin boundary penalty, sharp constant, peak-switching cascade, extremal sequences, formal verification.

**MSC 2020.** 26D15 (primary); 39A12, 49J40 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822589](https://doi.org/10.5281/zenodo.25822589). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction {#sec.intro}

## Motivation and background {#sec.motivation}

In 1960, Zdzisław Opial [Opi60] proved $\int_0^h |y(t) y'(t)|\,dt \le \frac{h}{4} \int_0^h |y'(t)|^2\,dt$ with sharp constant $h/4$ for functions $y \in C^1[0, h]$ that vanish at both endpoints and are positive on $(0, h)$. Olech [Ole60] proved the one-endpoint inequality $\int_0^h |y y'|\,dt \le \frac{h}{2}\int_0^h |y'|^2\,dt$ for absolutely continuous functions vanishing at zero [BMS15, p. 923]; applying this result on each half of $[0, h]$ (reversing the right half) yields the two-endpoint bound $h/4$ for absolutely continuous functions, in which the symmetric tent attains equality. Beesack [Bee62] and Yang [Yan66] extended these continuous sharp inequalities. Soon after, Wong [Won67] established discrete analogues for nondecreasing nonnegative sequences starting at zero, and Lasota [Las68] treated discrete boundary value problems and sharp discrete Opial constants (see also Agarwal and Pang [AP95, Ch. 5], Alzer [Alz95], and Bohner, Mahmoud, and Saker [BMS15, pp. 923-924] for discrete and time-scale context).

In the discrete setting with grid length $N \ge 1$ and $u_0 = 0$, the free-endpoint inequality ($\alpha = 0$) and the pinned-endpoint inequality ($u_N = 0$, formally $\alpha = +\infty$) are treated as two separate problems:
$$R(u) := \sum_{k=0}^{N-1} |u_k|\,|u_{k+1} - u_k|, \qquad E(u) := \sum_{k=0}^{N-1} |u_{k+1} - u_k|^2,$$
where $E(u)$ measures squared first-difference steps. With our indexing starting at $k = 0$ (so the $k = 0$ term in $R(u)$ vanishes whenever $u_0 = 0$), the free-endpoint sharp constant is $(N - 1)/2$ (attained by the monotone ramp $u_k = k$). For $N \ge 2$, the pinned-endpoint class ($u_0 = u_N = 0$) is nontrivial, and our direct limit computation in Section \ref{sec.mainproofs} establishes sharp pinned constant $N/4$ for even $N$ (attained by a symmetric tent) and $(N^2 + 1)/(4N)$ for odd $N$ (attained by an asymmetric tent peaking at $(N+1)/2$, set alongside related discrete and time-scale bounds in [Las68; AP95, Ch. 5; BMS15, pp. 923-924]).

What happens at finite positive boundary penalty $\alpha > 0$? Define for every $N \ge 1$ and $\alpha \ge 0$ the Robin-penalized discrete Opial constant
$$C_N(\alpha) := \sup_{u_0 = 0,\, u \ne 0} \frac{R(u)}{E(u) + \alpha u_N^2}. \tag{1}$$
Here the continuous interpolation parameter $\alpha \in [0, \infty)$ bridges the free-endpoint problem ($\alpha = 0$) and the pinned-endpoint problem ($\alpha \to +\infty$). Because the discrete peak index $m \in \{1, \dots, N\}$ is integer-valued while $\alpha$ varies continuously, one might expect peaks to be skipped or multiple shapes to compete irregularly. We prove that the exact opposite occurs: the optimal peak marches down from $N$ to $\lfloor N/2 \rfloor + 1$ one integer at a time, switching between consecutive peaks $j + 1$ and $j$ at explicit rational critical penalties $\alpha_j$.

## Main results {#sec.results}

Fix an integer $N \ge 3$ and finite $\alpha \ge 0$. Set $q := 2 C_N(\alpha)$ and
$$h(q, \alpha) := \frac{q - 1}{1 + \alpha q}. \tag{2}$$
For each candidate peak index $m \in \{1, \dots, N\}$, define the branch function
$$F_m(q; \alpha) := \frac{q + 1}{m} + \frac{q - 1}{N - m + h(q, \alpha)}. \tag{3}$$
Note that at $m = N$, the second denominator reduces to $h(q, \alpha)$, so $F_N(q; \alpha) = (q + 1)/N + 1 + \alpha q$.

```{=latex}
\begin{theorem}[Exact root law and monotone interpolation]\label{thm:root}
```

Let $N \ge 3$ and $\alpha \ge 0$ be finite. Then $q(\alpha) = 2 C_N(\alpha)$ is the unique root in $(1, N)$ of
$$\min_{1 \le m \le N} F_m(q; \alpha) = 2. \tag{4}$$
As $\alpha$ increases from $0$ to $+\infty$, $q(\alpha)$ is strictly decreasing and continuous, with
$$q(0) = N - 1, \qquad \lim_{\alpha \to +\infty} q(\alpha) = \begin{cases} N/2 & \text{if } N \text{ is even}, \\ (N^2 + 1)/(2N) & \text{if } N \text{ is odd}. \end{cases}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.root
label: PROVED
-->

```{=latex}
\begin{theorem}[Exact peak-switching cascade]\label{thm:cascade}
```

Let $N \ge 3$ and $\alpha \ge 0$ be finite.
1. Whenever $q(\alpha)$ is non-integer, there is a unique minimizing branch in (4), given by $m = \lceil q(\alpha) \rceil$.
2. For each integer $j$ satisfying $N/2 < j \le N - 1$, $q(\alpha) = j$ occurs if and only if $\alpha$ equals the exact rational critical penalty
$$\alpha_j = \frac{N - j - 1}{j(2j - N)}. \tag{5}$$
At $\alpha = \alpha_j$, there are exactly two minimizing branches in (4), namely $m = j$ and $m = j + 1$.
3. As $\alpha$ increases from $0$ to $+\infty$, the active peak index visits every integer from $N$ down to $\lfloor N/2 \rfloor + 1$ sequentially without skipping any peak.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.cascade
label: PROVED
-->

```{=latex}
\begin{theorem}[Complete equality characterization]\label{thm:equality}
```

Let $N \ge 3$ and $\alpha \ge 0$ be finite, and let $u = (u_0, u_1, \dots, u_N)$ be a nonzero real sequence with $u_0 = 0$. Then $u$ attains equality in (1) if and only if there exist a nonzero real constant $c \ne 0$ and an active peak index $m \in \{1, \dots, N\}$ minimizing (4) at $q = q(\alpha)$ such that $u_k = c\, w_k$ for all $0 \le k \le N$, where
$$w_k = \begin{cases} k/m & \text{if } 0 \le k \le m, \\ 1 - (1 - t)\dfrac{k - m}{N - m} & \text{if } m < k \le N, \end{cases} \qquad t = \begin{cases} 1 & \text{if } m = N, \\ \dfrac{h(q,\alpha)}{N - m + h(q,\alpha)} & \text{if } m < N. \end{cases} \tag{6}$$
In particular, every attaining sequence is strictly of one sign on $1 \le k \le N$ and has no interior zeros. At $\alpha = 0$ ($j = N - 1$), both the monotone ramp ($m = N$, $t = 1$) and the final downward step ($m = N - 1$, $t = (N - 2)/(N - 1)$) attain equality.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.equality
label: PROVED
-->

For completeness, the small-length cases $N = 1, 2, 3$ behave as follows.

```{=latex}
\begin{proposition}[Degenerate boundary cases $N = 1, 2, 3$]\label{prop:degenerate}
```

1. For $N = 1$ and all $\alpha \ge 0$, $C_1(\alpha) = 0$ (since $u_0 = 0$ gives $R(u) = 0$).
2. For $N = 2$ and all $\alpha \ge 0$, $C_2(\alpha) = 1/2$. At $\alpha = 0$, equality is attained by nonzero multiples of $(0, 1, 2)$ and $(0, 1, 0)$ (and more generally whenever $|u_2 - u_1| = |u_1|$); for $\alpha > 0$, equality holds if and only if $u = c(0, 1, 0)$ with $c \ne 0$.
3. For $N = 3$, there is no positive switching penalty ($\alpha_2 = 0$), so $m = 2$ is the unique active peak for every $\alpha > 0$, with $q(\alpha)$ strictly decreasing from $q(0) = 2$ to $\lim_{\alpha \to +\infty} q(\alpha) = 5/3$.

```{=latex}
\end{proposition}
```

<!-- statement
id: prop.degenerate
label: PROVED
-->

# Proof of the variational reduction {#sec.reduction}

The proof proceeds in three algebraic steps: folding signs to reduce to nonnegative sequences, inverting prefix sums to enforce single-peak unimodality, and completing the square on the descending tail.

## Sign-folding reduction {#sec.folding}

Given any sequence $u = (u_0, \dots, u_N)$ with $u_0 = 0$, set $v_k := |u_k|$ for $0 \le k \le N$. Then $v_0 = 0$ and $v_N^2 = u_N^2$.

```{=latex}
\begin{lemma}[Sign folding]\label{lem:fold}
```

For every $N \ge 1$, every sequence $u = (u_0, \dots, u_N) \in \mathbb{R}^{N+1}$, every $q > 1$, and every $\alpha \ge 0$,
$$2 R(u) - q\bigl(E(u) + \alpha u_N^2\bigr) \le 2 R(|u|) - q\bigl(E(|u|) + \alpha |u_N|^2\bigr). \tag{7}$$
Moreover, if there exists an index $k \in \{0, \dots, N - 1\}$ with $u_k u_{k+1} < 0$, then (7) is strict.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.fold
label: PROVED
-->

*Proof of Lemma \ref{lem:fold}.* Since $|u_N|^2 = u_N^2$, the boundary term cancels between the two sides. It suffices to compare each edge $k \in \{0, \dots, N - 1\}$ with $x = u_k$ and $y = u_{k+1}$. If $xy \ge 0$, then $|y - x| = ||y| - |x||$, so $2|x||y - x| - q(y - x)^2 = 2|x|||y| - |x|| - q(|y| - |x|)^2$. If $xy < 0$, set $a = |x| > 0$ and $b = |y| > 0$. Then $|y - x| = a + b$, while the folded increment is $|b - a|$. Hence the edge gain from replacing $(x, y)$ by $(|x|, |y|)$ is
$$2a(|b - a| - (a + b)) - q\bigl((b - a)^2 - (a + b)^2\bigr) = -4a\min(a, b) + 4qab = 4a\bigl(qb - \min(a, b)\bigr) \ge 4ab(q - 1) > 0,$$
because $a > 0$, $b > 0$, and $q > 1$. Summing over $k = 0, \dots, N - 1$ yields (7), with strict inequality whenever at least one edge crosses zero. $\square$

## Prefix-sum inversion identity {#sec.inversion}

Now restrict to nonnegative sequences $u_k \ge 0$ with $u_0 = 0$. For each $k \in \{0, \dots, N - 1\}$, decompose the increment $\Delta_k := u_{k+1} - u_k$ into its positive and negative parts:
$$p_k := \max(\Delta_k, 0) \ge 0, \qquad d_k := \max(-\Delta_k, 0) \ge 0,$$
so that $\Delta_k = p_k - d_k$, $|\Delta_k| = p_k + d_k$, $\Delta_k^2 = p_k^2 + d_k^2$, and $p_k d_k = 0$ for every $k$. Define
$$P := \sum_{k=0}^{N-1} p_k, \qquad D := \sum_{k=0}^{N-1} d_k, \qquad U := \sum_{k=0}^{N-1} p_k^2, \qquad V := \sum_{k=0}^{N-1} d_k^2, \qquad z := u_N = P - D,$$
and define the nonnegative inversion sum
$$I(u) := \sum_{0 \le i < j \le N-1} d_i p_j \ge 0.$$

```{=latex}
\begin{lemma}[Prefix-sum inversion identity]\label{lem:inversion}
```

For every $N \ge 0$ and every nonnegative sequence $u = (u_0, \dots, u_N)$ with $u_0 = 0$,
$$2 R(u) = 2 P^2 - z^2 - U + V - 4 I(u). \tag{8}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.inversion
label: PROVED
-->

*Proof of Lemma \ref{lem:inversion}.* We proceed by induction on $N$. For $N = 0$, both sides vanish. Assuming (8) holds at length $N$, append one step $\Delta_N = p_N - d_N$ with $u_N = z = P - D$ and $p_N d_N = 0$. Because $u_N \ge 0$, $2 R$ increases by $2 z (p_N + d_N)$, while $P_{\mathrm{new}} = P + p_N$, $D_{\mathrm{new}} = D + d_N$, $z_{\mathrm{new}} = z + p_N - d_N$, $U_{\mathrm{new}} = U + p_N^2$, $V_{\mathrm{new}} = V + d_N^2$, and $I_{\mathrm{new}} = I(u) + D p_N$. Subtracting the old right-hand side from the new one gives
$$\begin{aligned}
\Delta_{\mathrm{RHS}} &= 2\bigl((P + p_N)^2 - P^2\bigr) - \bigl((z + p_N - d_N)^2 - z^2\bigr) - p_N^2 + d_N^2 - 4 D p_N \\
&= (4 P p_N + 2 p_N^2) - (2 z p_N - 2 z d_N + p_N^2 - 2 p_N d_N + d_N^2) - p_N^2 + d_N^2 - 4 D p_N \\
&= 4(P - D) p_N - 2 z p_N + 2 z d_N = 2 z(p_N + d_N),
\end{aligned}$$
using $z = P - D$ and $p_N d_N = 0$. This completes the induction. $\square$

Identity (8) immediately explains unimodality: any positive increment $p_j > 0$ occurring after a negative decrement $d_i > 0$ ($i < j$) incurs a strict penalty $-4 d_i p_j < 0$.

## Cauchy-Schwarz and square completion {#sec.cauchy}

Let $S_+ := \{k \in \{0, \dots, N - 1\} : p_k > 0\}$ and $m := |S_+|$. If $m = 0$ and $u_k \ge 0$ with $u_0 = 0$, then $u_{k+1} \le u_k$ for all $k$, forcing $u \equiv 0$. Hence for every nonzero nonnegative sequence $u$, we have $1 \le m \le N$.

```{=latex}
\begin{lemma}[Cauchy-Schwarz and square completion]\label{lem:cauchy}
```

Let $N \ge 1$, $1 \le m \le N$, $q > 1$, and $\alpha \ge 0$. For every nonnegative sequence $u = (u_0, \dots, u_N)$ with $u_0 = 0$ and $|S_+| = m$,
$$2 R(u) - q\bigl(E(u) + \alpha u_N^2\bigr) \le P^2 \bigl(2 - F_m(q; \alpha)\bigr) - 4 I(u). \tag{9}$$
Equality holds in (9) when $P > 0$ if and only if $p_k = P/m$ for all $k \in S_+$, and (when $m < N$) $d_k = D/(N - m)$ for all $k \notin S_+$ with $z = u_N = \frac{h(q,\alpha)}{N - m + h(q,\alpha)} P$. (Ordering $S_+ = \{0, \dots, m - 1\}$ is enforced separately when $I(u) = 0$; for instance, at $N = 5$, $\alpha = 1/3$, $q = 3$, the non-unimodal path $u = (0, 1, 0, 1, 2, 1)$ has $m = 3$, $I = 2$, and both sides of (9) equal to $-8$.)

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.cauchy
label: PROVED
-->

*Proof of Lemma \ref{lem:cauchy}.* Since $p_k = 0$ outside $S_+$ and $d_k = 0$ on $S_+$, Cauchy-Schwarz on $S_+$ gives $U \ge P^2/m$, with equality if and only if $p_k = P/m$ for all $k \in S_+$. Because $E(u) = U + V$ and $z = u_N = P - D$, identity (8) yields
$$2 R(u) - q\bigl(E(u) + \alpha z^2\bigr) = 2 P^2 - (q + 1) U - \bigl[(q - 1) V + (1 + \alpha q) z^2\bigr] - 4 I(u). \tag{10}$$
If $m = N$, then $S_+ = \{0, \dots, N - 1\}$, so $D = V = 0$ and $z = P$. Since $F_N(q; \alpha) = (q + 1)/N + 1 + \alpha q$, substituting $U \ge P^2/N$ into (10) gives
$$2 R(u) - q\bigl(E(u) + \alpha z^2\bigr) \le P^2\left(1 - \alpha q - \frac{q + 1}{N}\right) - 4 I(u) = P^2 \bigl(2 - F_N(q; \alpha)\bigr) - 4 I(u),$$
with equality iff $U = P^2/N$, i.e. $p_k = P/N$ for all $k$. If $m < N$, let $a := N - m \ge 1$. Cauchy-Schwarz on the $a$ indices outside $S_+$ gives $V \ge D^2 / a$, with equality if and only if $d_k = D/a$ for all $k \notin S_+$. Since $h = (q - 1)/(1 + \alpha q) > 0$, we have $1 + \alpha q = (q - 1)/h$ and the exact square-completion identity
$$(q - 1)\frac{D^2}{a} + (1 + \alpha q)(P - D)^2 - \frac{q - 1}{a + h} P^2 = (q - 1)\frac{\bigl((a + h) D - a P\bigr)^2}{a h (a + h)} \ge 0.$$
Combining $U \ge P^2/m$, $V \ge D^2/a$, and this square-completion bound in (10) yields (9), with equality iff $U = P^2/m$, $V = D^2/a$, and $(a + h)D = a P$ (so $z = P - D = \frac{h}{a+h}P$), since $-4I(u)$ cancels between the two sides of (9). $\square$

# Proof of the root law and peak-switching cascade {#sec.cascade}

## Monotonicity and threshold reduction {#sec.thresholds}

For fixed $N \ge 3$ and $\alpha \ge 0$, examine $F_m(q; \alpha)$ on $q \in (1, \infty)$. When $m = N$, $F_N(q; \alpha) = (q + 1)/N + 1 + \alpha q$ has derivative $1/N + \alpha > 0$. When $1 \le m \le N - 1$, write $a = N - m \ge 1$ and
$$\frac{q - 1}{a + h(q,\alpha)} = \frac{1}{\dfrac{a}{q - 1} + \dfrac{1}{1 + \alpha q}}.$$
As $q > 1$ increases, $a/(q - 1)$ strictly decreases and $1/(1 + \alpha q)$ is nonincreasing, so $(q - 1)/(a + h)$ strictly increases in $q$. Hence every $F_m(\cdot\,; \alpha)$ is strictly increasing and continuous on $(1, \infty)$. Similarly, for fixed $q > 1$, $h(q, \alpha)$ strictly decreases in $\alpha \ge 0$, so every $F_m(q; \cdot)$ strictly increases in $\alpha \ge 0$ (even for $m = N$, where $(q-1)/h = 1 + \alpha q$).

To classify which branch $m$ minimizes $F_m(q; \alpha)$ on $1 < q < 2N - 1$, rewrite $F_m(q; \alpha) - 2$. Whenever $2m \le q + 1$, we have $(q + 1)/m \ge 2$ and $(q - 1)/(N - m + h) > 0$, so $F_m(q; \alpha) > 2$ unconditionally. Whenever $2m - q - 1 \ne 0$, define
$$H_m(q) := \frac{m(q - 1)}{2m - q - 1} - (N - m). \tag{11}$$
A direct rational expansion (valid for all $m \le N$ with $2m > q + 1$, including $m = N$) gives
$$F_m(q; \alpha) - 2 = \frac{2m - q - 1}{m\bigl(N - m + h(q, \alpha)\bigr)} \bigl(H_m(q) - h(q, \alpha)\bigr). \tag{12}$$
Because $1 < q < 2N - 1$ ensures $\{m \le N : 2m > q + 1\}$ is nonempty and the prefactor in (12) is strictly positive there (as $h > 0$), we obtain the threshold equivalence for $1 < q < 2N - 1$:
$$\min_{1 \le m \le N} F_m(q; \alpha) \ge 2 \iff h(q, \alpha) \le \min_{\substack{1 \le m \le N \\ 2m > q + 1}} H_m(q), \tag{13}$$
and at any root of (4) in $(1, N]$ (where $N < 2N - 1$ for $N \ge 2$), the active minimizing peaks $m$ are precisely the minimizers of $H_m(q)$ among $\{m \le N : 2m > q + 1\}$.

## The adjacent-difference identity and no skipped peaks {#sec.adjacent}

```{=latex}
\begin{lemma}[Adjacent branch difference]\label{lem:adjacent}
```

For every $m \in \mathbb{N}$ and $q \in \mathbb{R}$ with $2m - q - 1 \ne 0$ and $2(m + 1) - q - 1 \ne 0$,
$$H_{m+1}(q) - H_m(q) = \frac{4 m (m - q)}{(2m - q)^2 - 1}. \tag{14}$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.adjacent
label: PROVED
-->

*Proof of Lemma \ref{lem:adjacent}.* Adding $1 = -(N - m - 1) + (N - m)$ to the difference of the fractional parts over the common denominator $(2m + 1 - q)(2m - 1 - q) = (2m - q)^2 - 1$ gives
$$H_{m+1}(q) - H_m(q) = \frac{(q - 1)\bigl[(m + 1)(2m - 1 - q) - m(2m + 1 - q)\bigr] + (2m - q)^2 - 1}{(2m - q)^2 - 1}.$$
Since $(m + 1)(2m - 1 - q) - m(2m + 1 - q) = -q - 1$ and $-(q - 1)(q + 1) + (2m - q)^2 - 1 = 4m^2 - 4mq$, the identity (14) follows immediately. $\square$

For $2m > q + 1$ and $q > 1$, we have $2m - q > 1$, so the denominator $(2m - q)^2 - 1$ is strictly positive. Consequently, $H_m(q)$ is strictly decreasing while $m < q$, constant across the transition $m = q$ if $q$ is an integer, and strictly increasing for $m > q$.

## Proofs of Theorems 1, 2, 3, and Proposition 4 {#sec.mainproofs}

*Proof of Theorem \ref{thm:root}.* As $q \to 1^+$, $h(q, \alpha) \to 0^+$ and $F_{N-1}(q; \alpha) \to 2/(N - 1) \le 1 < 2$ since $N \ge 3$. At $q = N - 1$ and $\alpha = 0$, $h(N - 1, 0) = N - 2$, and for every $1 \le m \le N$ direct algebra gives
$$F_m(N - 1; 0) - 2 = \frac{2(N - m)(N - 1 - m)}{m(2N - 2 - m)} \ge 0,$$
with equality precisely at $m = N - 1$ and $m = N$. Thus $\min_m F_m(N - 1; 0) = 2$, so $q = N - 1$ is the unique root at $\alpha = 0$. Since each $F_m(q; \alpha)$ is strictly increasing and continuous in $q > 1$ and strictly increasing in $\alpha \ge 0$, the lower envelope $M(q, \alpha) := \min_{1 \le m \le N} F_m(q; \alpha)$ is strictly increasing and continuous in both arguments, with $M(N - 1, \alpha) \ge 2$ for all $\alpha \ge 0$. Hence (4) has a unique root $q(\alpha) \in (1, N - 1]$ for every $\alpha \ge 0$, which is strictly decreasing and continuous in $\alpha$.

To see that $q(\alpha) = 2 C_N(\alpha)$, fix any nonzero $u$ with $u_0 = 0$ and apply Lemma \ref{lem:fold} at $q = q(\alpha) > 1$. Because $u_0 = 0$ and $u \ne 0$, some difference $u_{k+1} - u_k$ is nonzero, so $E(u) + \alpha u_N^2 \ge E(u) > 0$. Furthermore $v = |u|$ has at least one positive difference, so $P(v) > 0$ and $m = |S_+(v)| \in \{1, \dots, N\}$; Lemma \ref{lem:cauchy} with $F_m(q(\alpha); \alpha) \ge 2$ and $I(v) \ge 0$ gives $2 R(u) - q(\alpha)(E(u) + \alpha u_N^2) \le 0$, whence $2 C_N(\alpha) \le q(\alpha)$. Conversely, taking any active $m$ with $F_m(q(\alpha); \alpha) = 2$ and the explicit sequence $w$ in (6), Lemma \ref{lem:cauchy} holds with equality (as verified directly by (8)), so $2 C_N(\alpha) \ge q(\alpha)$.

For the limit as $\alpha \to +\infty$, $h(q, \alpha) \to 0^+$ while $F_N(q; \alpha) \to +\infty$. For $1 \le m \le N - 1$, $F_m(q; \alpha)$ converges pointwise to the strictly increasing linear function $G_m(q) := \frac{q+1}{m} + \frac{q-1}{N-m}$ of slope $\frac{N}{m(N-m)} > 0$, whose unique root $G_m(q) = 2$ is
$$q_m(\infty) = \frac{2m(N - m) + 2m - N}{N} = \frac{N^2 + 1}{2N} - \frac{2}{N}\left(m - \frac{N + 1}{2}\right)^2.$$
Because every $G_m$ increases strictly, $\min_{1 \le m < N} G_m(q) = 2$ occurs when the last branch crosses $2$, namely at $Q := \max_{1 \le m \le N - 1} q_m(\infty)$. This gives $Q = N/2$ when $N$ is even (attained at $m = N/2$ and $m = N/2 + 1$) and $Q = (N^2 + 1)/(2N)$ when $N$ is odd (uniquely at $m = (N + 1)/2$); in particular $Q > 1$. For every finite $\alpha \ge 0$, the maximizing branch satisfies $F_m(Q; \alpha) < G_m(Q) = 2$, so $q(\alpha) > Q$. Conversely, for any $\varepsilon > 0$, every $G_m(Q + \varepsilon) > 2$ for $1 \le m \le N - 1$ while $F_N(Q + \varepsilon; \alpha) \to +\infty$ as $\alpha \to +\infty$; hence $\min_{1 \le m \le N} F_m(Q + \varepsilon; \alpha) > 2$ for all sufficiently large $\alpha$, forcing $q(\alpha) < Q + \varepsilon$ and proving $\lim_{\alpha \to +\infty} q(\alpha) = Q$. Moreover, any nonzero pinned sequence ($u_0 = u_N = 0$) satisfies $2 R(u)/E(u) \le q(\alpha)$ for every $\alpha \ge 0$, hence $2 R(u)/E(u) \le Q$; conversely, for a maximizing $m \in \{1, \dots, N - 1\}$, the height-one pinned tent ($t = 0$ in (6)) has $E = 1/m + 1/(N - m)$ and $2 R = 2 - 1/m + 1/(N - m)$ by (8), giving $2R/E = Q$. Thus $Q/2$ is directly confirmed as the sharp two-endpoint constant. $\square$

*Proof of Theorem \ref{thm:cascade}.* Fix $\alpha \ge 0$ and let $q = q(\alpha) > 1$. If $q$ is non-integer, set $j = \lfloor q \rfloor \ge 1$ so that $j < q < j + 1$ and $j + 1 = \lceil q \rceil \le N$. Note that $2(j + 1) > 2q > q + 1$. By Lemma \ref{lem:adjacent}, $H_m(q)$ decreases strictly up to $m = j + 1$ (among all $m$ with $2m > q + 1$) and increases strictly for $m \ge j + 1$. Hence $m = j + 1 = \lceil q \rceil$ is the unique minimizer of $H_m(q)$, and by (12) and (13) it is the unique minimizing branch of (4).

If $q = j$ is an integer, then $2j > j + 1$ (since $j > 1$). By Lemma \ref{lem:adjacent}, $H_{j+1}(j) = H_j(j)$, while $H_m(j) > H_j(j)$ for every $m < j$ with $2m > j + 1$ and $H_m(j) > H_{j+1}(j)$ for every $m > j + 1$. Thus $m = j$ and $m = j + 1$ are the exact two minimizers of $H_m(j)$ (requiring $j + 1 \le N$, i.e. $j \le N - 1$). Substituting $q = j$ into (11) gives $H_j(j) = \frac{j(j-1)}{j-1} - (N - j) = 2j - N$. Because $h(j, \alpha) = (j - 1)/(1 + \alpha j) > 0$ for finite $\alpha \ge 0$, equality $h(j, \alpha) = 2j - N$ requires $2j - N > 0$, i.e. $j > N/2$, and solves uniquely to
$$\frac{j - 1}{1 + \alpha j} = 2j - N \iff \alpha j (2j - N) = N - j - 1 \iff \alpha = \alpha_j = \frac{N - j - 1}{j(2j - N)}.$$
As $\alpha$ increases from $0$ to $+\infty$, $q(\alpha)$ decreases continuously and strictly from $N - 1$ toward $N/2$ or $(N^2 + 1)/(2N)$, crossing every integer $j \in (N/2, N - 1]$ sequentially at $\alpha_j$. On each interval $(\alpha_j, \alpha_{j-1})$ (or $(\alpha_{\lfloor N/2 \rfloor + 1}, +\infty)$), $q(\alpha) \in (j - 1, j)$ has unique peak $m = j$, visiting every integer from $N$ down to $\lfloor N/2 \rfloor + 1$ with zero skipped peaks. $\square$

*Proof of Theorem \ref{thm:equality}.* Let $u$ attain equality in (1) with $u_0 = 0$ and $u \ne 0$, at $q = q(\alpha) > 1$. Write $v_k := |u_k|$ ($v_0 = 0$, $P(v) > 0$, with $m = |S_+(v)| \in \{1, \dots, N\}$). Combining Lemma \ref{lem:fold}, Lemma \ref{lem:cauchy}, and Theorem \ref{thm:root} gives
$$0 = 2 R(u) - q\bigl(E(u) + \alpha u_N^2\bigr) \le 2 R(v) - q\bigl(E(v) + \alpha v_N^2\bigr) \le P(v)^2\bigl(2 - F_m(q; \alpha)\bigr) - 4 I(v) \le 0.$$
Because $P(v) > 0$, $F_m(q; \alpha) \ge 2$, and $I(v) \ge 0$, every inequality in the chain is an equality, forcing $F_m(q; \alpha) = 2$, $I(v) = 0$, and equality in (9) for $v$. Thus $m$ minimizes (4), and Lemma \ref{lem:cauchy} gives $p_k(v) = P(v)/m$ on $S_+(v)$ and (when $m < N$) $d_k(v) = D(v)/(N - m) > 0$ on $\{0, \dots, N - 1\} \setminus S_+(v)$ with $v_N = \frac{h(q,\alpha)}{N - m + h(q,\alpha)} P(v)$ (note $h(q, \alpha) > 0$ since $q > 1$ and $\alpha \ge 0$ is finite, so $D(v) > 0$ when $m < N$). When $m = N$, $S_+(v) = \{0, \dots, N - 1\}$; when $m < N$, $I(v) = 0$ forbids any $d_i(v) > 0$ from preceding any $p_j(v) > 0$, forcing $S_+(v) = \{0, \dots, m - 1\}$. Hence $|u_k| = v_k = P(v) w_k$ for the unimodal path $w_k$ in (6). Because $t = h/(N - m + h) > 0$ (or $t = 1$ if $m = N$), $|u_k| > 0$ for every $1 \le k \le N$. In particular, $u$ has no interior zeros on $1 \le k \le N - 1$, and Lemma \ref{lem:fold} forbids any sign crossing $u_k u_{k+1} < 0$ (which would make (7) strict). Therefore all entries $u_1, \dots, u_N$ share a single strict sign, so $u_k = c\, w_k$ with $c = \pm P(v) \ne 0$. Conversely, for any $c \ne 0$ and any active $m$, applying Lemma \ref{lem:cauchy} to $w$ (which is nonnegative with $I(w) = 0$) gives $2 R(w) = q(E(w) + \alpha w_N^2)$, and homogeneity by $c^2$ gives equality for $u = c\, w$. At $\alpha = 0$, Theorem \ref{thm:cascade} gives active peaks $m = N$ ($t = 1$) and $m = N - 1$ ($h = N - 2$, $t = (N - 2)/(N - 1)$). $\square$

*Proof of Proposition \ref{prop:degenerate}.* For $N = 1$, $u_0 = 0$ implies $R(u) = |u_0||u_1| = 0$ while $E(u) + \alpha u_1^2 = (1 + \alpha)u_1^2 > 0$, so $C_1(\alpha) = 0$. For $N = 2$, $R(u) = |u_1||u_2 - u_1|$ and $E(u) + \alpha u_2^2 = u_1^2 + (u_2 - u_1)^2 + \alpha u_2^2$. By AM-GM, $2|u_1||u_2 - u_1| \le u_1^2 + (u_2 - u_1)^2 \le E(u) + \alpha u_2^2$, giving $C_2(\alpha) \le 1/2$, while $u = (0, 1, 0)$ attains $1/2$ for every $\alpha \ge 0$. Equality at $\alpha = 0$ holds iff $|u_2 - u_1| = |u_1|$ (including $(0, 1, 2)$ and $(0, 1, 0)$), whereas for $\alpha > 0$ equality requires $u_2 = 0$, leaving only $c(0, 1, 0)$. For $N = 3$, the condition $3/2 < j \le 2$ permits only $j = 2$, where $\alpha_2 = (3 - 2 - 1)/(2(4 - 3)) = 0$; thus $q(\alpha) \in (5/3, 2)$ and $m = \lceil q(\alpha) \rceil = 2$ for all $\alpha > 0$. $\square$

# Numerical illustration and formal verification {#sec.checks}

## Cascade and branch illustrations {#sec.illustrations}

Table \ref{tab:switches} lists the exact critical switching penalties, normalized constants, and active peak sets for $N = 4, 5, 8$ together with intermediate rational and irrational test points.

| $N$ | $\alpha$ | $q(\alpha)$ | Peak(s) $m^*$ | Ratio $t$ | Residual | Switch |
|:---:|:---|---:|:---:|---:|---:|:---:|
| $4$ | $0$ | $3$ | $3, 4$ | $2/3,\ 1$ | $2.30 \times 10^{-41},\ 0$ | $\alpha_3$ |
| $4$ | $1/2$ | $1 + \sqrt{2}$ | $3$ | $0.39052429$ | $2.30 \times 10^{-41}$ | none |
| $5$ | $97/300$ | $3.01307539$ | $4$ | $0.50487142$ | $4.59 \times 10^{-41}$ | none |
| $5$ | $1/3$ | $3$ | $3, 4$ | $1/3,\ 1/2$ | $2.30 \times 10^{-41},\ 0$ | $\alpha_3$ |
| $5$ | $103/300$ | $2.99445554$ | $3$ | $0.32962675$ | $4.59 \times 10^{-41}$ | none |
| $8$ | $1/24$ | $6$ | $6, 7$ | $2/3,\ 4/5$ | $9.18 \times 10^{-41},\ 1.38 \times 10^{-40}$ | $\alpha_6$ |
| $8$ | $1/5$ | $5$ | $5, 6$ | $2/5,\ 1/2$ | $0,\ 0$ | $\alpha_5$ |
| $8$ | $1/2$ | $23/5$ | $5$ | $4/15$ | $4.59 \times 10^{-41}$ | none |

: Exact switch points and spot checks across $N = 4, 5, 8$ at 40-digit `mpmath` precision. Residuals report $|R(w)/(E(w) + \alpha w_N^2) - q(\alpha)/2|$ for each active branch $m^*$; exact zeros `0` reflect full cancellation in 40-digit arithmetic and are independently confirmed in exact rational `Fraction` arithmetic (for $(5, 97/300)$ and $(5, 103/300)$, $q$ solves $785q^2 - 1967q - 1200 = 0$ and $815q^2 - 1639q - 2400 = 0$).\label{tab:switches}

Figure \ref{fig:cascade} illustrates the exact interpolation curve $q(\alpha)$ for $N = 8$ together with the sequential peak-switching staircases for $N = 8$ and $N = 9$, confirming that no peak is skipped across the cascade.

![Exact normalized constant $q(\alpha) = 2C_8(\alpha)$ with critical switches $\alpha_7 = 0$, $\alpha_6 = 1/24$, and $\alpha_5 = 1/5$ (panel a), and active peak staircase $m^*(\alpha)$ for $N = 8$ and $N = 9$ showing sequential transitions without skipped peaks (panel b).\label{fig:cascade}](figures/fig1_cascade.png){width=96%}

<!-- audio-description
Figure 1 has two panels. Panel (a) plots the strictly decreasing curve q(alpha) = 2 C_8(alpha) from (0, 7) through (1/24, 6) and (1/5, 5) asymptotically toward the horizontal dotted pinned limit N/2 = 4, with shaded vertical bands for peaks m=7, m=6, and m=5. Panel (b) plots the staircase active peak index m*(alpha) stepping down sequentially from 7 to 6 to 5 for N=8 (solid blue) and from 8 to 7 to 6 to 5 for N=9 (dashed orange), with tie markers at each critical penalty.
-->

In each staircase plateau of Figure \ref{fig:cascade}(b), only one branch $F_m$ achieves height $2$ at the root $q(\alpha)$, whereas each vertical jump corresponds to an exact two-branch tie. To illustrate how this envelope crossing selects consecutive peaks, Figure \ref{fig:branches} displays the six upper branches $F_m(q; \alpha_5)$ for $N = 8$ at $\alpha_5 = 1/5$, showing $F_5$ and $F_6$ crossing height $2$ simultaneously at $q = 5$ while all remaining branches lie strictly above $2$ there.

![Branch curves $F_m(q; \alpha_5)$ for $N = 8$ at the critical penalty $\alpha_5 = 1/5$ ($m = 3, \dots, 8$). Branches $m = 5$ and $m = 6$ intersect the threshold $F = 2$ simultaneously at $q = 5$, while every other branch lies strictly above $2$ at $q = 5$.\label{fig:branches}](figures/fig2_Fm_branches.png){width=84%}

<!-- audio-description
Figure 2 plots branch values F_m(q; alpha_5) against trial constant q from 2.8 to 6.6 for N=8 at alpha_5 = 1/5 across m = 3, 4, 5, 6, 7, 8. All curves increase monotonically. At q = 5, the m = 5 and m = 6 curves meet at the dotted horizontal line F = 2, while m = 3, 4, 7, 8 lie strictly above 2.
-->

Figure \ref{fig:extremizers} shows the normalized attaining sequences $u_k / u_m$ for $N = 8$ across the free-endpoint tie ($\alpha = 0$, both the monotone ramp $m = 8$ with empty descent and the peak $m = 7$ tail), the interior switch ties ($\alpha = 1/24$, $m = 6$ and $\alpha = 1/5$, $m = 5$), and the strictly pinned-leaning regime ($\alpha = 1/2$, $m = 5$, $t = 4/15$; negative multiples invert each profile to a valley at $m$).

![Normalized attaining sequences $u_k / u_m$ for $N = 8$ across penalty regimes: free-endpoint tie at $\alpha = 0$ ($m = 8$ ramp and $m = 7$ downward tail), switch points $\alpha_6 = 1/24$ ($m = 6$) and $\alpha_5 = 1/5$ ($m = 5$), and $\alpha = 1/2$ ($m = 5$, $t = 4/15$).\label{fig:extremizers}](figures/fig3_extremizers.png){width=86%}

<!-- audio-description
Figure 3 plots normalized amplitude u_k / u_m against grid index k = 0..8 for five attaining profiles at N = 8. Each starts at 0, rises linearly to 1 at index m, and either has empty descent for the m = 8 ramp or descends linearly to endpoint ratio t at k = 8, shifting the peak leftwards and lowering t as alpha increases (for unnormalized negative multiples c < 0, the sign flips so m becomes a minimum, while dividing by u_m cancels the sign).
-->

Together, Figures \ref{fig:cascade} through \ref{fig:extremizers} confirm the exact trade-off governed by Theorem \ref{thm:equality}: as the boundary penalty increases and the peak moves one post to the left, the descent gains one step, while for any fixed peak a stiffer penalty lowers the terminal endpoint height.

## Formal verification and arithmetic cross-checks {#sec.lean}

All nine structural reduction, algebraic identity, branch-switching, fixed-$q$ upper-bound, and attaining-witness theorems are formally verified in Lean 4, with full proof-module paths, toolchain details, signature checks, and reproduction commands recorded in Section \ref{sec.code}. The real-analytic existence, continuity, and $\alpha$-monotonicity of the root $q(\alpha)$, the $\alpha \to +\infty$ limit evaluation, the reverse implication from an arbitrary envelope root to ceiling activation, the support equality conditions in Lemma \ref{lem:cauchy}, the full necessity of equality in Theorem \ref{thm:equality}, and Proposition \ref{prop:degenerate} are proved in prose in Sections \ref{sec.reduction} and \ref{sec.cascade}.

Complementing the formal proof, an independent integer-arithmetic verifier without external math libraries confirms the exact root polynomial brackets, all $210$ critical switch ties across $N = 3..30$, one interior rational spot, and explicit attaining witnesses over integers up to $N = 30$, bracketing non-rational test roots to width $< 2^{-40}$ in up to $44$ bisection steps (exiting early on exact rational hits, and using all $44$ steps for the three non-rational checks in Table \ref{tab:switches}) and rejecting four intentionally injected mathematical defects. Alongside this, exact rational Python arithmetic confirms all $210$ switch ties ($420$ witnesses), the algebraic identities, and the example $u = (0, 1, 0, 1, 2, 1)$ in Lemma \ref{lem:cauchy} where a drop precedes a rise (confirming that zero slack in (9) can coexist with $I(u) = 2 > 0$). High-precision 40-digit calculations cover the eight test spots in Table \ref{tab:switches}, and a mixed suite of $6,584$ tests ($6,476$ random draws plus $108$ fixed adversarial profiles) plus large-penalty limits through $N = 25$ shows no violation of the upper bound. At each of the $210$ tested switches, both neighboring profiles attain the same bound.

# Concluding remarks {#sec.concluding}

We have established the exact sharp constant $C_N(\alpha)$, the unique lower-envelope root law $\min_{1 \le m \le N} F_m(q; \alpha) = 2$, the complete non-skipping rational peak-switching cascade $\alpha_j = (N - j - 1)/(j(2j - N))$, and the full equality characterization up to nonzero scale for the Robin-penalized discrete Opial inequality across all $N \ge 3$ and finite $\alpha \ge 0$, together with the degenerate boundary cases $N = 1, 2, 3$. Because the difference between consecutive branch thresholds changes sign across each integer crossing, neighboring peaks tie sequentially and no peak is skipped as the boundary penalty varies between the classical free-endpoint and pinned-endpoint regimes [Las68].

# Code and data {#sec.code}

This archive contains the Lean 4 proof development in `lean/RobinOpial/` (Lean `v4.36.0`, Mathlib `v4.36.0`, with zero `sorry` holes in proofs; `lean/AxiomsCheck.lean` prints the axiom dependencies `propext`, `Classical.choice`, and `Quot.sound` only, while `lean-challenge-check` separately verifies signature agreement against the placeholder interface `lean/Challenge.lean`), the standalone C99 certifier in `code/certify_robin_opial.c`, the Python exact and mixed verification suites in `code/verify_exact.py` and `code/verify.py`, archived run logs in `results/`, figure scripts in `code/make_figures.py` and outputs in `figures/`, and an accessible companion introduction in `intro/`.

The C99 certifier uses `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin`, checks key quadratic polynomial evaluations and bisection updates against 64-bit and 128-bit signed bounds on bounded inputs ($N \le 30$) alongside small fixed helper/witness normalization arithmetic, verifies zero FMA instructions in `-O2` disassembly (`FMA=0`), produces byte-identical output across `-O0`, `-O2`, and fatal sanitizer builds (`-fsanitize=undefined,address -fno-sanitize-recover=all`), and rejects four sabotage mutants under `--selftest`. Table \ref{tab:verification} summarizes the archived reproduction artifacts.

| Artifact | Checked scope | Outcome |
|:---|:---|:---|
| `lean/RobinOpial/` & `lean/Challenge.lean` | 9 algebraic and discrete theorems | 0 `sorry` in proofs, standard axioms |
| `code/certify_robin_opial.c` | 210 ties ($N = 3..30$), 3 brackets, 4 mutants | `-O0 == -O2 == UBSan+ASan`, `FMA=0` |
| `code/verify_exact.py` | 210 ties, 420 witnesses, rational identities | Exact `Fraction` pass |
| `code/verify.py` | 8 spots (40 digits), 6584 mixed checks, $N \le 25$ | Max ratio $1.000000000000$ |

: Summary of formal Lean 4 verification, zero-libm C99 certification, and Python cross-checks.\label{tab:verification}

`make check` updates stale or missing logs (a no-op when outputs are current), `make force-check` removes and regenerates all check logs from scratch, `make figures` redraws the figures, `make pdf` compiles the PDFs via `mdtexpdf`, `make lean` builds the Lean 4 project, and `make verify-sums` checks `results/SHA256SUMS`. The code and data are archived at https://github.com/mik-tf/robin-discrete-opial-peak-switching (DOI: 10.5281/zenodo.25822589).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to A. Lasota, whose treatment of discrete boundary value problems in *A discrete boundary value problem*, Annales Polonici Mathematici [Las68], is the starting point of the boundary-penalty problem studied in this paper.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[AP95]** R. P. Agarwal, P. Y. H. Pang, *Opial Inequalities with Applications in Differential and Difference Equations*, Kluwer Academic Publishers, Dordrecht, 1995, doi:10.1007/978-94-015-8426-5.
- **[Alz95]** H. Alzer, *Note on a discrete Opial-type inequality*, Arch. Math. (Basel) **65** (1995), no. 3, 267-270, doi:10.1007/bf01195098.
- **[Bee62]** P. R. Beesack, *On an integral inequality of Z. Opial*, Trans. Amer. Math. Soc. **104** (1962), no. 3, 470-475, doi:10.1090/s0002-9947-1962-0139706-1.
- **[BMS15]** M. Bohner, R. R. Mahmoud, S. H. Saker, *Discrete, continuous, delta, nabla, and diamond-alpha Opial inequalities*, Math. Inequal. Appl. **18** (2015), no. 3, 923-940, doi:10.7153/mia-18-69.
- **[Las68]** A. Lasota, *A discrete boundary value problem*, Ann. Polon. Math. **20** (1968), no. 2, 183-190, doi:10.4064/ap-20-2-183-190.
- **[Ole60]** C. Olech, *A simple proof of a certain result of Z. Opial*, Ann. Polon. Math. **8** (1960), no. 1, 61-63, doi:10.4064/ap-8-1-61-63.
- **[Opi60]** Z. Opial, *Sur une inégalité*, Ann. Polon. Math. **8** (1960), no. 1, 29-32, doi:10.4064/ap-8-1-29-32.
- **[Won67]** J. S. W. Wong, *A discrete analogue of Opial's inequality*, Canad. Math. Bull. **10** (1967), no. 1, 115-118, doi:10.4153/cmb-1967-013-3.
- **[Yan66]** G.-S. Yang, *On a certain result of Z. Opial*, Proc. Japan Acad. **42** (1966), no. 2, 78-83, doi:10.3792/pja/1195522120.
