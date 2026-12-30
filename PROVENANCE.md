# Provenance

This file records how the paper was made. The formal proofs live in `lean/RobinOpial/` (matched against the compact statement interface `lean/Challenge.lean`), the exact rational C99 checks in `code/certify_robin_opial.c`, and the Python verification and figure scripts in `code/`.

Authoring model family: Gemini (Google)
Independent referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Timeline

| Date | Step |
|:--|:--|
| December 2026 | Discovery and exact algebraic reduction for the Robin-penalized discrete Opial inequality. |
| 30 December 2026 | Dated literature check, Lean 4 formalization (`lean/RobinOpial/` and `lean/Challenge.lean`), zero-libm C99 exact rational certifier (`code/certify_robin_opial.c`), Python verification (`code/verify.py`), figures, manuscript, and companion introduction. |
| 30 December 2026 | Independent cross-family mathematical refereeing and writing review (`ChatGPT (OpenAI)`). |

## Cross-Family Adversarial Priority Audit

Priority auditor model family: ChatGPT (OpenAI)
Verdict: CLEAR

The independent priority auditor (`ChatGPT (OpenAI)`) checked the six-source literature search together with proof bodies and intermediate estimates of accessible classical papers, specifically Wong (1967, *Canad. Math. Bull.* 10, 115-118), Lasota (1968, *Ann. Polon. Math.* 20, 183-190), and Bohner, Mahmoud, and Saker (2015, *Math. Inequal. Appl.* 18, pp. 923-924), beyond titles and abstracts, alongside indexed metadata and abstracts/descriptions for Agarwal and Pang (1995, Ch. 5) and Alzer (1995), as well as arXiv, OpenAlex, Crossref, Zenodo, and GitHub records. The dated searches and examined material located no prior proof of the finite Robin boundary penalty $\alpha u_N^2$, the lower-envelope root law $\min_m F_m(q;\alpha) = 2$, or the exact rational peak-switching cascade $\alpha_j = (N - j - 1)/(j(2 j - N))$. (Indexed metadata and abstracts alone do not read full monograph chapters that were unavailable in full text.)

## Unformalized-Prose Lemma Inventory

All nine algebraic reduction, branch-switching, fixed-$q$ upper-bound, and attaining-witness theorems (`sign_folding_dominates`, `sign_folding_strict_on_crossing`, `prefix_sum_inversion_identity`, `cauchy_square_completion_bound`, `adjacent_peak_switch_identity`, `switch_tie_exact`, `non_integer_unique_peak`, `universal_upper_bound`, `attaining_equality`) are formally proved in Lean 4 (`lean/RobinOpial/`) against the compact `sorry`-containing statement specification in `lean/Challenge.lean`, with zero `sorry` in `lean/RobinOpial/` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The remaining real-analytic, supremum-identification, uniqueness, and small-$N$ prose steps in `paper.md` are listed below:

| Lemma | Status | Checked by | Scope note |
|:--|:--|:--|:--|
| Denominator positivity $D_\alpha(u) > 0$ and supremum identification $q(\alpha) = 2 C_N(\alpha)$ (Theorem 1) | new | ChatGPT (OpenAI) | Proved in prose from $u_0 = 0$, $u \ne 0 \implies \Delta u \not\equiv 0 \implies D_\alpha(u) \ge E(u) > 0$, combining Lemma 3 with attainment along witness (6). |
| Branch monotonicity, continuity, and unique root $q(\alpha) \in (1, N - 1]$ strictly decreasing in $\alpha$ (Theorem 1) | new | ChatGPT (OpenAI) | Proved in prose using the reciprocal formula on $m < N$, slope $1/N + \alpha$ on $m = N$, $q \to 1^+$ and $q = N - 1$ brackets, and joint continuity. |
| Exact $\alpha \to +\infty$ limit $Q = \max_{1 \le m < N} q_m(\infty)$ and pinned quotient interpretation (Theorem 1) | new | ChatGPT (OpenAI) | Proved in prose by solving linear equation $G_m(q) = 2$, maximizing the quadratic $q_m(\infty)$ over $1 \le m < N$, and comparing against pinned height-one tents. |
| Envelope-to-threshold equivalence on $S(q) = \{1 \le m \le N : 2m > q + 1\}$: $\min_m F_m(q;\alpha) = 2 \iff h(q,\alpha) = \min_{m \in S(q)} H_m(q)$ (Theorem 2) | new | ChatGPT (OpenAI) | Proved in prose for $1 < q < 2N - 1$ from $F_m$ monotonicity in $h$ and (12)-(13); active branches coincide with minimizers over $S(q)$. |
| Non-integer ceiling activation $m = \lceil q(\alpha) \rceil$, integer converse $H_j(j) = 2j - N$, and complete switch ordering $\alpha_{N-1} < \dots < \alpha_{\lfloor N/2 \rfloor + 1}$ (Theorem 2) | new | ChatGPT (OpenAI) | Proved in prose from Lemma 4 (`adjacent_peak_switch_identity`) and strict decrease of $q(\alpha)$ without circularly assuming $F_{j+1} = 2$; finite ties also checked in C99/Python for $N = 3..30$. |
| Support equality conditions in Lemma 3 (`(9)`) for any active peak $m$ | new | ChatGPT (OpenAI) | Proved in prose via the positive Cauchy-Schwarz and square-completion slack terms of (9), forcing constant rises on support and constant positive drops on complement. |
| Equality necessity in Theorem 3: $I(v)=0$, initial rise block, zero-crossing exclusion, and nonzero scaling | new | ChatGPT (OpenAI) | Proved in prose from the zero-to-zero chain forcing $F_m = 2$, $I(v) = 0$, and equality in (9), positive complement drops (when $m < N$) excluding flats, Lemma 1 excluding sign crossings, and $c = \pm P(v) \ne 0$. |
| Degenerate boundary cases $N = 1, 2, 3$ (Proposition 4) | new | ChatGPT (OpenAI) | Proved in prose via direct calculation ($N=1$), AM-GM ($N=2$), and $j=2$ switch restriction ($N=3$); verified in `code/verify.py`. |

## Not done

- No human referee has examined the proof.
- The exact rational C99 certifier checks $N = 3..30$ ($210$ switch ties) and the Python mixed suite tests finite sequences over $N \le 10$; the general theorem for all $N \ge 3$ and $\alpha \ge 0$ rests on the analytical proof and Lean 4 formalization.
- The public GitHub repository (`https://github.com/mik-tf/robin-discrete-opial-peak-switching`) and Zenodo DOI are published in the post-gate release step; until then, the pre-release archive sentence in `# Code and data` follows the standard placeholder.

## Authorship

The author is Michaël Perreault. The participating AI families are credited in the Use of AI section of the paper.
