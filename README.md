# Sharp Constant and Peak-Switching Cascade in the Robin-Penalized Discrete Opial Inequality

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822589.svg)](https://doi.org/10.5281/zenodo.25822589)

Archived at [doi:10.5281/zenodo.25822589](https://doi.org/10.5281/zenodo.25822589).

For every integer $N \ge 3$ and finite Robin boundary penalty $\alpha \ge 0$, this paper determines the exact sharp constant $C_N(\alpha)$ in the discrete Opial inequality anchored at $u_0 = 0$ with denominator $\sum_{k=0}^{N-1} |u_{k+1} - u_k|^2 + \alpha u_N^2$, proves the complete non-skipping peak-switching cascade across rational critical penalties $\alpha_j$, and characterizes $|u|$ (or positive/negative scalings, with empty descent when $m = N$ at $\alpha = 0$) across all attaining sequences.

## Main results

- **Exact root law.** Setting $q = 2 C_N(\alpha)$ and $h(q,\alpha) = (q - 1)/(1 + \alpha q)$, $q(\alpha)$ is the unique root in $(1, N)$ of $\min_{1 \le m \le N} F_m(q;\alpha) = 2$, where $F_m(q;\alpha) = (q+1)/m + (q-1)/(N - m + h(q,\alpha))$. As $\alpha$ increases from $0$ to $+\infty$, $q(\alpha)$ decreases strictly from $N - 1$ to $N/2$ (even $N$) or $(N^2 + 1)/(2N)$ (odd $N$).
- **Peak-switching cascade.** At every non-integer $q(\alpha)$, there is a unique active peak index $m = \lceil q(\alpha) \rceil$. At every integer $j$ with $N/2 < j \le N - 1$, exactly two consecutive peaks $j$ and $j + 1$ tie at the exact rational critical penalty $\alpha_j = (N - j - 1)/(j(2j - N))$, so no peak is ever skipped.
- **Complete equality characterization.** Up to nonzero real scaling, every attaining sequence is strictly of one sign on $1 \le k \le N$, unimodal, linear-rising to peak $m$, and linear-falling to exact endpoint ratio $t = h/(N - m + h)$ ($t = 1$ when $m = N$). Degenerate boundary cases $N = 1, 2, 3$ are also resolved.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `robin-discrete-opial-peak-switching.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project (`v4.36.0`) and compact `Challenge.lean` statement file |
| `code/` | zero-libm C99 exact rational certifier and Python (`mpmath`) checks |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | archived outputs of Lean, C99, Python checks, and SHA-256 checksums |
| `PROVENANCE.md` | how the paper was made and what has not been done |

## Verification

```
pip install -r code/requirements.txt
make check        # rebuilds stale/missing C99 and Python check logs (no-op when current)
make force-check  # removes and regenerates all three check logs from scratch
make figures      # redraws the figures
make pdf          # needs mdtexpdf, pandoc, and xelatex
make lean         # needs elan; downloads the Mathlib cache
```

All 9 core theorems stated in `lean/Challenge.lean` (verified as a compact statement specification by `lean-challenge-check`) are proved in `lean/RobinOpial/` in Lean 4 with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The C99 certifier `code/certify_robin_opial.c` compiles with `-ffp-contract=off -mno-fma -fno-builtin`, `FMA=0`, byte-identical `-O0 == -O2 == UBSan+ASan`, and paired sabotage controls (`--selftest`).

## Cite as

Michaël Perreault, *Sharp Constant and Peak-Switching Cascade in the Robin-Penalized Discrete Opial Inequality*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
