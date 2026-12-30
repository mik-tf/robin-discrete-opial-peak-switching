#!/usr/bin/env python3
"""High-precision and exact rational verification for the Robin-penalized discrete Opial inequality.

Uses pure NumPy and mpmath (zero SciPy dependency).
Verifies:
1. Exact Fraction arithmetic for all 210 critical switching penalties alpha_j (N = 3..30) and rational identities.
2. High-precision mpmath (dps=40) root checks on eight spot points and attaining path residuals.
3. Exact regression check for u = (0, 1, 0, 1, 2, 1) at N=5, alpha=1/3 (equality in (9) with I=2 > 0).
4. Degenerate boundary cases N = 1, 2, 3, coercivity breakdown at alpha = -1/N, and a mixed suite of 6,584 quotient upper-bound checks (6,476 nonzero random draws plus 108 fixed adversarial cases).
"""

from fractions import Fraction
import random
import numpy as np
import mpmath as mp

mp.mp.dps = 40


def rayleigh_quotient_exact(u, alpha):
    """Exact Fraction R(u) / (E(u) + alpha * u_N^2)."""
    R = sum(abs(u[k]) * abs(u[k + 1] - u[k]) for k in range(len(u) - 1))
    E = sum((u[k + 1] - u[k]) ** 2 for k in range(len(u) - 1))
    denom = E + alpha * (u[-1] ** 2)
    return R / denom


def rayleigh_quotient_mp(u, alpha):
    """High-precision mpmath R(u) / (E(u) + alpha * u_N^2)."""
    R = mp.fsum(abs(u[k]) * abs(u[k + 1] - u[k]) for k in range(len(u) - 1))
    E = mp.fsum((u[k + 1] - u[k]) ** 2 for k in range(len(u) - 1))
    denom = E + alpha * (u[-1] ** 2)
    return R / denom


def F_m_mp(N, m, q, alpha):
    h = (q - 1) / (1 + alpha * q)
    return (q + 1) / mp.mpf(m) + (q - 1) / (mp.mpf(N - m) + h)


def F_m_frac(N, m, q, alpha):
    h = (q - 1) / (1 + alpha * q)
    return Fraction(q + 1, m) + (q - 1) / (Fraction(N - m) + h)


def solve_q_mp(N, alpha):
    """Bisection root of min_{1<=m<=N} F_m(q; alpha) = 2 in (1, N)."""
    lo = mp.mpf("1.0000000000001")
    hi = mp.mpf(N)
    for _ in range(180):
        mid = (lo + hi) / 2
        val = min(F_m_mp(N, m, mid, alpha) for m in range(1, N + 1))
        if val < 2:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def attaining_path_mp(N, m, q, alpha):
    h = (q - 1) / (1 + alpha * q)
    t = mp.mpf(1) if m == N else h / (mp.mpf(N - m) + h)
    u = [mp.mpf(0)] * (N + 1)
    for k in range(m + 1):
        u[k] = mp.mpf(k) / mp.mpf(m)
    for k in range(m + 1, N + 1):
        u[k] = 1 - (1 - t) * mp.mpf(k - m) / mp.mpf(N - m)
    return u, t


def check_exact_switches():
    total = 0
    for N in range(3, 31):
        for j in range(N // 2 + 1, N):
            alpha_j = Fraction(N - j - 1, j * (2 * j - N))
            vals = {m: F_m_frac(N, m, Fraction(j), alpha_j) for m in range(1, N + 1)}
            min_val = min(vals.values())
            assert min_val == 2, f"N={N}, j={j}: min_val={min_val}"
            active = sorted(m for m, v in vals.items() if v == 2)
            assert active == [j, j + 1], f"N={N}, j={j}: active={active}"
            for m in active:
                h = Fraction(j - 1, 1) / (1 + alpha_j * j)
                t = Fraction(1) if m == N else h / (Fraction(N - m) + h)
                u = [Fraction(k, m) if k <= m else 1 - (1 - t) * Fraction(k - m, N - m) for k in range(N + 1)]
                assert rayleigh_quotient_exact(u, alpha_j) == Fraction(j, 2)
            total += 1
    return total


def check_exact_rational_identities():
    """Verify H_{m+1} - H_m and square-completion algebraic identities over exact rationals."""
    for N in range(3, 12):
        for m in range(2, N):
            for q in [Fraction(3, 2), Fraction(7, 4), Fraction(5, 2), Fraction(7, 3)]:
                if 2 * m - q - 1 == 0 or 2 * (m + 1) - q - 1 == 0:
                    continue
                Hm = Fraction(m) * (q - 1) / (2 * Fraction(m) - q - 1) - (N - m)
                Hm1 = Fraction(m + 1) * (q - 1) / (2 * Fraction(m + 1) - q - 1) - (N - m - 1)
                rhs = Fraction(4 * m) * (Fraction(m) - q) / ((2 * Fraction(m) - q) ** 2 - 1)
                assert Hm1 - Hm == rhs, f"H diff mismatch N={N}, m={m}, q={q}"
    for a in [1, 2, 5]:
        for h in [Fraction(1, 3), Fraction(3, 2), Fraction(4)]:
            for P in [Fraction(1), Fraction(7, 3)]:
                for D in [Fraction(0), Fraction(1, 2), Fraction(3, 4)]:
                    lhs = D**2 / a + (P - D) ** 2 / h - P**2 / (a + h)
                    rhs = ((a + h) * D - a * P) ** 2 / (a * h * (a + h))
                    assert lhs == rhs


def check_lemma3_inversion_regression():
    """Verify exact equality in (9) can occur with I(u) > 0, confirming I(u)=0 is proved separately at optimum."""
    u = [Fraction(0), Fraction(1), Fraction(0), Fraction(1), Fraction(2), Fraction(1)]
    N, alpha, q = 5, Fraction(1, 3), Fraction(3)
    diffs = [u[k + 1] - u[k] for k in range(N)]
    p = [max(d, Fraction(0)) for d in diffs]
    d = [max(-d, Fraction(0)) for d in diffs]
    m = sum(1 for x in p if x > 0)
    P, D = sum(p), sum(d)
    U, V = sum(x * x for x in p), sum(x * x for x in d)
    z = u[-1]
    I = sum(d[i] * p[j] for i in range(N) for j in range(i + 1, N))
    R = sum(abs(u[k]) * abs(diffs[k]) for k in range(N))
    E = sum(x * x for x in diffs)
    assert (m, P, D, U, V, z, I, R, E) == (3, 3, 2, 3, 2, 1, 2, 4, 5)
    lhs = 2 * R - q * (E + alpha * z * z)
    rhs = (P * P) * (2 - F_m_frac(N, m, q, alpha)) - 4 * I
    assert lhs == rhs == Fraction(-8)


def check_high_precision_spots():
    spots = [
        (4, mp.mpf(0), mp.mpf(3), [3, 4]),
        (4, mp.mpf("0.5"), 1 + mp.sqrt(2), [3]),
        (5, mp.mpf(97) / 300, (1967 + mp.sqrt(1967**2 + 4 * 785 * 1200)) / (2 * 785), [4]),
        (5, mp.mpf(1) / 3, mp.mpf(3), [3, 4]),
        (5, mp.mpf(103) / 300, (1639 + mp.sqrt(1639**2 + 4 * 815 * 2400)) / (2 * 815), [3]),
        (8, mp.mpf(1) / 24, mp.mpf(6), [6, 7]),
        (8, mp.mpf(1) / 5, mp.mpf(5), [5, 6]),
        (8, mp.mpf("0.5"), mp.mpf(23) / 5, [5]),
    ]
    max_err = mp.mpf(0)
    rows = []
    for N, alpha, q_exact, expected_active in spots:
        q = solve_q_mp(N, alpha)
        assert abs(q - q_exact) < mp.mpf("1e-36"), f"N={N}, alpha={alpha}: |q - q_exact|={abs(q - q_exact)}"
        vals = [(m, F_m_mp(N, m, q, alpha)) for m in range(1, N + 1)]
        active = [m for m, v in vals if abs(v - 2) < mp.mpf("1e-30")]
        assert active == expected_active, f"N={N}, alpha={alpha}: active={active} != {expected_active}"
        ts = []
        errs = []
        for m in active:
            u, t = attaining_path_mp(N, m, q, alpha)
            err = abs(rayleigh_quotient_mp(u, alpha) - q / 2)
            assert err < mp.mpf("1e-36"), f"N={N}, m={m}: err={err}"
            if err > max_err:
                max_err = err
            ts.append(mp.nstr(t, 12))
            errs.append(mp.nstr(err, 3))
        rows.append((N, mp.nstr(alpha, 8), mp.nstr(q, 12), active, ts, errs))
    return max_err, rows


def check_adversarial_sequences():
    rng = random.Random(20261230)
    tested = 0
    max_ratio_vs_exact = 0.0
    for N in [3, 4, 5, 6, 8, 10]:
        for alpha_frac in [Fraction(0), Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(2), Fraction(10)]:
            alpha_mp = mp.mpf(alpha_frac.numerator) / mp.mpf(alpha_frac.denominator)
            C_exact = float(solve_q_mp(N, alpha_mp) / 2)
            for _ in range(180):
                u = [0] + [rng.choice([-3, -2, -1, 0, 1, 2, 3]) for _ in range(N)]
                if all(x == 0 for x in u):
                    continue
                quot = float(rayleigh_quotient_exact([Fraction(x) for x in u], alpha_frac))
                ratio = quot / C_exact
                assert ratio <= 1.0 + 1e-12, f"Violation N={N}, alpha={alpha_frac}, u={u}: {quot} > {C_exact}"
                if ratio > max_ratio_vs_exact:
                    max_ratio_vs_exact = ratio
                tested += 1
            adv = [
                [0, 1, -2, 1] + [0] * (N - 3),
                [0, 2, 0, -2] + [1] * (N - 3),
                [0, 3, 1, 2] + [0] * (N - 3),
            ]
            for u in adv:
                u = u[: N + 1]
                quot = float(rayleigh_quotient_exact([Fraction(x) for x in u], alpha_frac))
                ratio = quot / C_exact
                assert ratio < 1.0 - 1e-9, f"Adversarial non-unimodal achieved near-equality: {u}"
                tested += 1
    return tested, max_ratio_vs_exact


def check_degenerate_boundaries():
    for alpha in [Fraction(0), Fraction(1), Fraction(5)]:
        for u1 in [Fraction(-3), Fraction(1), Fraction(7)]:
            assert rayleigh_quotient_exact([Fraction(0), u1], alpha) == 0
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(2)], Fraction(0)) == Fraction(1, 2)
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(0)], Fraction(0)) == Fraction(1, 2)
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(2)], Fraction(1, 10)) < Fraction(1, 2)
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(0)], Fraction(1, 10)) == Fraction(1, 2)
    for alpha in [mp.mpf("0.01"), mp.mpf("1"), mp.mpf("100")]:
        q = solve_q_mp(3, alpha)
        assert mp.mpf(5) / 3 < q < mp.mpf(2)
        vals = [F_m_mp(3, m, q, alpha) for m in (1, 2, 3)]
        assert abs(vals[1] - 2) < mp.mpf("1e-30") and vals[0] > 2 and vals[2] > 2
    # Negative penalty coercivity breakdown at alpha = -1/N on ramp u_k = k
    for N in [2, 3, 5]:
        u = list(range(N + 1))
        E = sum((u[k + 1] - u[k]) ** 2 for k in range(N))
        assert E + Fraction(-1, N) * (u[-1] ** 2) == 0


def main():
    n_sw = check_exact_switches()
    check_exact_rational_identities()
    check_lemma3_inversion_regression()
    max_err, rows = check_high_precision_spots()
    n_adv, max_ratio = check_adversarial_sequences()
    check_degenerate_boundaries()
    for N in range(3, 26):
        q_lim_expected = mp.mpf(N) / 2 if N % 2 == 0 else mp.mpf(N * N + 1) / (2 * N)
        q_large = solve_q_mp(N, mp.mpf("1e12"))
        assert abs(q_large - q_lim_expected) < mp.mpf("1e-9")

    print(f"exact_switches_N3_to_30: {n_sw} ties verified (0 mismatches)")
    print("exact_rational_identities: PASS (H_diff and square_completion exact 0)")
    print("lemma3_inversion_regression: PASS (u=(0,1,0,1,2,1) gives -8 == -8 with I=2)")
    print(f"mpmath_dps40_spots: PASS (max path residual = {mp.nstr(max_err, 4)})")
    for N, al, q_s, act, ts, errs in rows:
        print(f"  spot N={N} alpha={al} q={q_s} active={act} t={ts} res={errs}")
    print(f"adversarial_sequences: {n_adv} tested (max quotient / C_exact = {max_ratio:.12f} <= 1)")
    print("degenerate_N1_N2_N3_and_pinned_limits_N3_to_25: PASS")
    print("PASS verify.py")


if __name__ == "__main__":
    main()
