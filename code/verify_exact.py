#!/usr/bin/env python3
"""Exact rational certificate (100% Python Fraction arithmetic, zero floating-point operations).

Checks:
1. All 210 exact critical switch ties alpha_j across N = 3..30 (active pair {j, j+1} only, exact attainment).
2. Exact rational H_{m+1} - H_m difference identity and square-completion identity.
3. Exact regression vector u = (0, 1, 0, 1, 2, 1) at N=5, alpha=1/3, q=3 (equality in (9) with I=2 > 0).
4. Exact rational spot check at N=8, alpha=1/2, q=23/5 (unique active peak m=5).
5. Exact degenerate cases N = 1 (C_1 = 0), N = 2 (C_2 = 1/2), and ramp coercivity nullspace at alpha = -1/N.
"""

from fractions import Fraction


def F_m_frac(N, m, q, alpha):
    h = (q - 1) / (1 + alpha * q)
    return (q + 1) / m + (q - 1) / (N - m + h)


def optimal_profile_frac(N, m, q, alpha):
    if m == N:
        return [Fraction(k, N) for k in range(N + 1)]
    h = (q - 1) / (1 + alpha * q)
    t = h / (N - m + h)
    u = []
    for k in range(N + 1):
        if k <= m:
            u.append(Fraction(k, m))
        else:
            u.append(1 - (1 - t) * Fraction(k - m, N - m))
    return u


def rayleigh_quotient_exact(u, alpha):
    R = sum(abs(u[k]) * abs(u[k + 1] - u[k]) for k in range(len(u) - 1))
    E = sum((u[k + 1] - u[k]) ** 2 for k in range(len(u) - 1))
    return R / (E + alpha * (u[-1] ** 2))


def main():
    ties = 0
    for N in range(3, 31):
        j_min = N // 2 + 1
        for j in range(j_min, N):
            alpha = Fraction(N - j - 1, j * (2 * j - N))
            q = Fraction(j)
            vals = [F_m_frac(N, m, q, alpha) for m in range(1, N + 1)]
            active = [m for m, v in enumerate(vals, start=1) if v == 2]
            assert active == [j, j + 1], f"Tie mismatch at N={N}, j={j}: {active}"
            assert all(v > 2 for m, v in enumerate(vals, start=1) if m not in (j, j + 1))
            for m_act in active:
                w = optimal_profile_frac(N, m_act, q, alpha)
                assert rayleigh_quotient_exact(w, alpha) == q / 2
            ties += 1

    # Exact algebraic identities: adjacent H difference and square-completion identity
    for N in range(3, 12):
        for m in range(2, N):
            for q in [Fraction(3, 2), Fraction(7, 4), Fraction(5, 2), Fraction(7, 3)]:
                if 2 * m - q - 1 == 0 or 2 * (m + 1) - q - 1 == 0:
                    continue
                Hm = Fraction(m) * (q - 1) / (2 * Fraction(m) - q - 1) - (N - m)
                Hm1 = Fraction(m + 1) * (q - 1) / (2 * Fraction(m + 1) - q - 1) - (N - m - 1)
                rhs = Fraction(4 * m) * (Fraction(m) - q) / ((2 * Fraction(m) - q) ** 2 - 1)
                assert Hm1 - Hm == rhs
    for a in [1, 2, 5]:
        for h in [Fraction(1, 3), Fraction(3, 2), Fraction(4)]:
            for P in [Fraction(1), Fraction(7, 3)]:
                for D in [Fraction(0), Fraction(1, 2), Fraction(3, 4)]:
                    lhs = D ** 2 / a + (P - D) ** 2 / h - P ** 2 / (a + h)
                    rhs = ((a + h) * D - a * P) ** 2 / (a * h * (a + h))
                    assert lhs == rhs

    # Lemma 3 regression u = (0, 1, 0, 1, 2, 1)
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
    assert 2 * R - q * (E + alpha * z * z) == (P * P) * (2 - F_m_frac(N, m, q, alpha)) - 4 * I == Fraction(-8)

    # Exact rational interior point N=8, alpha=1/2 -> q=23/5, m=5
    vals = [F_m_frac(8, k, Fraction(23, 5), Fraction(1, 2)) for k in range(1, 9)]
    assert [k for k, v in enumerate(vals, start=1) if v == 2] == [5]
    assert all(v > 2 for k, v in enumerate(vals, start=1) if k != 5)
    assert rayleigh_quotient_exact(optimal_profile_frac(8, 5, Fraction(23, 5), Fraction(1, 2)), Fraction(1, 2)) == Fraction(23, 10)

    # Exact degenerate boundary checks N=1, N=2, and alpha=-1/N
    assert rayleigh_quotient_exact([Fraction(0), Fraction(5)], Fraction(2)) == 0
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(2)], Fraction(0)) == Fraction(1, 2)
    assert rayleigh_quotient_exact([Fraction(0), Fraction(1), Fraction(0)], Fraction(3, 7)) == Fraction(1, 2)
    for N_r in (2, 3, 5):
        ramp = list(range(N_r + 1))
        E_ramp = sum((ramp[k + 1] - ramp[k]) ** 2 for k in range(N_r))
        assert E_ramp + Fraction(-1, N_r) * (ramp[-1] ** 2) == 0

    print(f"exact_switches_N3_to_30: {ties} ties and attainments verified")
    print("exact_identities_and_regression: PASS")
    print("PASS verify_exact.py")


if __name__ == "__main__":
    main()
