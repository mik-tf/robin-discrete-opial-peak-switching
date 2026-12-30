#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Zero-libm C99 exact rational certifier for the Robin-penalized discrete Opial inequality.
 * Uses only integer arithmetic (int64_t and __int128 with explicit overflow checks).
 * No <math.h>, no libm, no floating-point arithmetic in any certification step.
 */

typedef __int128 i128;

static int mul_i128_checked(i128 a, i128 b, i128 *out) {
    if (a == 0 || b == 0) {
        *out = 0;
        return 1;
    }
    const i128 i128_max = (i128)(((unsigned __int128)1 << 127) - 1);
    const i128 i128_min = -i128_max - 1;
    if (a > 0) {
        if (b > 0) {
            if (a > i128_max / b) return 0;
        } else {
            if (b < i128_min / a) return 0;
        }
    } else {
        if (b > 0) {
            if (a < i128_min / b) return 0;
        } else {
            if (a != 0 && b < i128_max / a) return 0;
        }
    }
    *out = a * b;
    return 1;
}

static int add_i128_checked(i128 a, i128 b, i128 *out) {
    const i128 i128_max = (i128)(((unsigned __int128)1 << 127) - 1);
    const i128 i128_min = -i128_max - 1;
    if ((b > 0 && a > i128_max - b) || (b < 0 && a < i128_min - b)) {
        return 0;
    }
    *out = a + b;
    return 1;
}

static i128 i128_abs(i128 x) {
    if (x < 0) {
        const i128 i128_max = (i128)(((unsigned __int128)1 << 127) - 1);
        const i128 i128_min = -i128_max - 1;
        return (x == i128_min) ? i128_max : -x;
    }
    return x;
}

static i128 i128_gcd(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

typedef struct {
    int64_t num;
    int64_t den; /* strictly positive */
} Rat;

static Rat rat_make(i128 num, i128 den, int *ok) {
    Rat r = {0, 1};
    if (den == 0) {
        *ok = 0;
        return r;
    }
    if (den < 0) {
        num = -num;
        den = -den;
    }
    i128 g = i128_gcd(num, den);
    num /= g;
    den /= g;
    if (num > INT64_MAX || num < INT64_MIN || den > INT64_MAX) {
        *ok = 0;
        return r;
    }
    r.num = (int64_t)num;
    r.den = (int64_t)den;
    return r;
}

/*
 * Evaluate cleared-denominator polynomial P_m(q; alpha) = C2*q^2 + C1*q + C0
 * at rational q = p/d (> 1) and alpha = a_alpha / b_alpha (>= 0).
 * Returns sign (-1, 0, +1) via *sign_out; returns 0 on overflow.
 * Exact formula:
 *   D_m(q) = (A*a_alpha + b_alpha)*q + (A - 1)*b_alpha, where A = N - m.
 *   P_m(q; alpha) = (q + 1 - 2m)*D_m(q) + m*(q - 1)*(b_alpha + a_alpha*q).
 * Since m >= 1 and D_m(q) > 0 for q > 1, alpha >= 0, P_m has the exact sign of F_m(q; alpha) - 2.
 */
static int eval_Pm_sign(int N, int m, Rat q, Rat alpha, int *sign_out) {
    if (q.num <= q.den || q.den <= 0 || alpha.num < 0 || alpha.den <= 0 || m < 1 || m > N) {
        return 0;
    }
    i128 A = (i128)(N - m);
    i128 a = (i128)alpha.num;
    i128 b = (i128)alpha.den;
    i128 p = (i128)q.num;
    i128 d = (i128)q.den;

    /* Numerator of P_m(p/d) * d^2:
     * D_num = (A*a + b)*p + (A - 1)*b*d
     * term1 = (p + (1 - 2m)*d) * D_num
     * term2 = m * (p - d) * (b*d + a*p)
     */
    i128 Aa, Aa_b, Am1, Am1_b;
    if (!mul_i128_checked(A, a, &Aa)) return 0;
    if (!add_i128_checked(Aa, b, &Aa_b)) return 0;
    if (!add_i128_checked(A, -1, &Am1)) return 0;
    if (!mul_i128_checked(Am1, b, &Am1_b)) return 0;
    i128 t1, t2, D_num, f1, f2, term1, term2, total;
    if (!mul_i128_checked(Aa_b, p, &t1)) return 0;
    if (!mul_i128_checked(Am1_b, d, &t2)) return 0;
    if (!add_i128_checked(t1, t2, &D_num)) return 0;
    if (D_num <= 0) return 0; /* Positivity sanity invariant */

    if (!mul_i128_checked((i128)(1 - 2 * m), d, &f1)) return 0;
    if (!add_i128_checked(p, f1, &f1)) return 0;
    if (!mul_i128_checked(f1, D_num, &term1)) return 0;

    if (!mul_i128_checked(b, d, &f2)) return 0;
    i128 ap;
    if (!mul_i128_checked(a, p, &ap)) return 0;
    if (!add_i128_checked(f2, ap, &f2)) return 0;
    i128 m_pd;
    if (!mul_i128_checked((i128)m, p - d, &m_pd)) return 0;
    if (!mul_i128_checked(m_pd, f2, &term2)) return 0;

    if (!add_i128_checked(term1, term2, &total)) return 0;
    *sign_out = (total > 0) ? 1 : ((total < 0) ? -1 : 0);
    return 1;
}

/* Sign of min_{1 <= m <= N} (F_m(q; alpha) - 2). */
static int min_Fm_minus_2_sign(int N, Rat q, Rat alpha, int *min_sign, int *zero_count,
                               int active_ms[64]) {
    int s_min = 1;
    int zc = 0;
    for (int m = 1; m <= N; m++) {
        int s = 0;
        if (!eval_Pm_sign(N, m, q, alpha, &s)) return 0;
        if (s < s_min) s_min = s;
        if (s == 0 && zc < 64) {
            active_ms[zc++] = m;
        }
    }
    *min_sign = s_min;
    if (zero_count) *zero_count = zc;
    return 1;
}

typedef enum {
    MUT_NONE = 0,
    MUT_DROP_FIRST_R_TERM = 1,
    MUT_SHIFT_DESCENT_IDX = 2,
    MUT_OMIT_ROBIN_PENALTY = 3,
    MUT_DISCARD_SWITCH_TIE = 4
} MutationMode;

/*
 * Recompute 2*R(u) and E(u) + alpha*u_N^2 directly from an explicit integer-scaled
 * attaining sequence u_0..u_N for peak m, parameter q = p/d, alpha = a/b.
 * Scaling:
 *   When m == N: u_k = k (so m = N, t = 1).
 *   When m < N:  h = (q - 1) / (1 + alpha * q) = (p - d)*b / (d*b + a*p) = h_n / h_d.
 *                t = h_n / ((N - m)*h_d + h_n) = t_n / t_d.
 *                Scale u_k by S = m * t_d:
 *                  for 0 <= k <= m: u_k = k * t_d
 *                  for m <= k <= N: u_k = m * t_d - m * ((k - m) * (t_d - t_n)) / (N - m)
 *                Notice t_d - t_n = (N - m)*h_d, so (N - m) cancels EXACTLY!
 *                Thus for m <= k <= N: u_k = m * (t_d - (k - m) * h_d) -- ALL EXACT INTEGERS!
 */
static int verify_witness_sequence(int N, int m, Rat q, Rat alpha, MutationMode mut) {
    if (N < 3 || N > 60 || m < 1 || m > N) return 0;

    int eff_m = m;
    if (mut == MUT_SHIFT_DESCENT_IDX) {
        eff_m = (m < N) ? (m + 1) : (m - 1);
    }

    i128 u[64];
    if (eff_m == N) {
        for (int k = 0; k <= N; k++) u[k] = k;
    } else {
        i128 p = q.num, d = q.den;
        i128 a = alpha.num, b = alpha.den;
        i128 hn = (p - d) * b;
        i128 hd = d * b + a * p;
        i128 td = (i128)(N - eff_m) * hd + hn;
        for (int k = 0; k <= eff_m; k++) {
            if (!mul_i128_checked((i128)k, td, &u[k])) return 0;
        }
        for (int k = eff_m + 1; k <= N; k++) {
            i128 step_rem = td - (i128)(k - eff_m) * hd;
            if (!mul_i128_checked((i128)eff_m, step_rem, &u[k])) return 0;
        }
    }

    if (u[0] != 0) return 0;

    i128 R_sum = 0;
    i128 E_sum = 0;
    int start_k = (mut == MUT_DROP_FIRST_R_TERM) ? 2 : 0;
    for (int k = 0; k < N; k++) {
        i128 uk_abs = i128_abs(u[k]);
        i128 diff = u[k + 1] - u[k];
        i128 diff_abs = i128_abs(diff);
        i128 r_term, e_term;
        if (!mul_i128_checked(uk_abs, diff_abs, &r_term)) return 0;
        if (!mul_i128_checked(diff, diff, &e_term)) return 0;
        if (k >= start_k) {
            if (!add_i128_checked(R_sum, r_term, &R_sum)) return 0;
        }
        if (!add_i128_checked(E_sum, e_term, &E_sum)) return 0;
    }

    i128 uN_sq;
    if (!mul_i128_checked(u[N], u[N], &uN_sq)) return 0;

    /* Check 2 * R_sum * b * d == p * (E_sum * b + a * uN_sq) */
    i128 a = (mut == MUT_OMIT_ROBIN_PENALTY) ? 0 : (i128)alpha.num;
    i128 b = (i128)alpha.den;

    i128 lhs, rhs, eb, au, denom_tot, bd, twoR;
    if (!mul_i128_checked(2, R_sum, &twoR)) return 0;
    if (!mul_i128_checked(b, (i128)q.den, &bd)) return 0;
    if (!mul_i128_checked(twoR, bd, &lhs)) return 0;
    if (!mul_i128_checked(E_sum, b, &eb)) return 0;
    if (!mul_i128_checked(a, uN_sq, &au)) return 0;
    if (!add_i128_checked(eb, au, &denom_tot)) return 0;
    if (!mul_i128_checked((i128)q.num, denom_tot, &rhs)) return 0;

    return lhs == rhs;
}

static int verify_switch_point(int N, int j, MutationMode mut) {
    int ok = 1;
    Rat alpha_j = rat_make((i128)(N - j - 1), (i128)j * (i128)(2 * j - N), &ok);
    Rat q_j = {j, 1};
    if (!ok) return 0;

    int min_s = 0, zc = 0, active[64];
    if (!min_Fm_minus_2_sign(N, q_j, alpha_j, &min_s, &zc, active)) return 0;
    if (min_s != 0) return 0;

    if (mut == MUT_DISCARD_SWITCH_TIE) {
        if (zc == 2) return 0; /* Sabotage insists on unique peak, rejecting exact tie */
    } else {
        if (zc != 2 || active[0] != j || active[1] != j + 1) return 0;
    }

    if (!verify_witness_sequence(N, j, q_j, alpha_j, mut)) return 0;
    if (!verify_witness_sequence(N, j + 1, q_j, alpha_j, mut)) return 0;
    return 1;
}

/* Rational bisection for min_m F_m(q; alpha) = 2 to certified width < 2^-40 */
static int bisect_root_and_check_peak(int N, Rat alpha, int expected_m, Rat *lo_out, Rat *hi_out) {
    int ok = 1;
    Rat lo = rat_make(1025, 1024, &ok);
    Rat hi = {N, 1};
    if (!ok) return 0;

    int s_lo = 0, s_hi = 0, zc = 0, active[64];
    if (!min_Fm_minus_2_sign(N, lo, alpha, &s_lo, &zc, active)) return 0;
    if (!min_Fm_minus_2_sign(N, hi, alpha, &s_hi, &zc, active)) return 0;
    if (s_lo >= 0 || s_hi <= 0) return 0;

    for (int step = 0; step < 44; step++) {
        i128 t1, t2, mid_n, mid_d;
        if (!mul_i128_checked((i128)lo.num, (i128)hi.den, &t1)) return 0;
        if (!mul_i128_checked((i128)hi.num, (i128)lo.den, &t2)) return 0;
        if (!add_i128_checked(t1, t2, &mid_n)) return 0;
        if (!mul_i128_checked(2 * (i128)lo.den, (i128)hi.den, &mid_d)) return 0;
        Rat mid = rat_make(mid_n, mid_d, &ok);
        if (!ok) return 0;
        int s_mid = 0;
        if (!min_Fm_minus_2_sign(N, mid, alpha, &s_mid, &zc, active)) return 0;
        if (s_mid == 0) {
            lo = mid;
            hi = mid;
            break;
        } else if (s_mid < 0) {
            lo = mid;
        } else {
            hi = mid;
        }
    }

    /* Assert directly that (hi - lo) < 2^-40 */
    {
        i128 p1, p2, diff_n, den_prod, scaled;
        if (!mul_i128_checked((i128)hi.num, (i128)lo.den, &p1)) return 0;
        if (!mul_i128_checked((i128)lo.num, (i128)hi.den, &p2)) return 0;
        if (!add_i128_checked(p1, -p2, &diff_n)) return 0;
        if (!mul_i128_checked((i128)lo.den, (i128)hi.den, &den_prod)) return 0;
        if (!mul_i128_checked(diff_n, (i128)1 << 40, &scaled)) return 0;
        if (scaled >= den_prod) return 0;
    }

    /* At lo (< root <= hi), min_m (F_m - 2) < 0 while at hi all F_m - 2 > 0.
     * By strict monotonicity of F_m in q, the unique branch with P_m(lo) <= 0 (with all other m' having P_{m'}(lo) > 0)
     * must be the unique branch crossing 2 in [lo, hi], hence the unique active peak at the root. */
    int m_lo_best = -1;
    for (int m = 1; m <= N; m++) {
        int slo = 0, shi = 0;
        if (!eval_Pm_sign(N, m, lo, alpha, &slo)) return 0;
        if (!eval_Pm_sign(N, m, hi, alpha, &shi)) return 0;
        if (shi < 0) return 0;
        if (slo <= 0) {
            if (m_lo_best != -1) return 0;
            m_lo_best = m;
        }
    }
    if (m_lo_best != expected_m) return 0;
    *lo_out = lo;
    *hi_out = hi;
    return 1;
}

static int run_full_certification(MutationMode mut) {
    int switch_count = 0;
    for (int N = 3; N <= 30; N++) {
        int j_start = (N / 2) + 1;
        for (int j = j_start; j <= N - 1; j++) {
            if (!verify_switch_point(N, j, mut)) {
                return 0;
            }
            switch_count++;
        }
    }

    /* Exact rational non-switch case: N = 8, alpha = 1/2 -> q = 23/5, m = 5 */
    {
        Rat q = {23, 5};
        Rat alpha = {1, 2};
        int min_s = 0, zc = 0, active[64];
        if (!min_Fm_minus_2_sign(8, q, alpha, &min_s, &zc, active)) return 0;
        if (min_s != 0 || zc != 1 || active[0] != 5) return 0;
        if (!verify_witness_sequence(8, 5, q, alpha, mut)) return 0;
    }

    /* Irrational root bracketed via exact rational bisection: N = 4, alpha = 1/2 -> q = 1 + sqrt(2) in (2.41421, 2.41422), m = 3 */
    if (mut == MUT_NONE) {
        Rat lo, hi;
        Rat alpha = {1, 2};
        if (!bisect_root_and_check_peak(4, alpha, 3, &lo, &hi)) return 0;
        /* Check both sides of N = 5, alpha_3 = 1/3 */
        Rat lo_l, hi_l, lo_r, hi_r;
        if (!bisect_root_and_check_peak(5, (Rat){97, 300}, 4, &lo_l, &hi_l)) return 0;
        if (!bisect_root_and_check_peak(5, (Rat){103, 300}, 3, &lo_r, &hi_r)) return 0;
    }

    if (mut == MUT_NONE) {
        printf("PASS Robin discrete Opial exact C99 certifier: N=3..30 (%d switch ties), N=8 alpha=1/2 exact witness, N=4/5 rational brackets.\n",
               switch_count);
    }
    return 1;
}

static int run_sabotage_selftest(void) {
    /* Control (unsabotaged): must pass */
    int control_ok = run_full_certification(MUT_NONE);
    if (!control_ok) {
        fprintf(stderr, "FAIL: unsabotaged control failed\n");
        return 1;
    }

    /* Four adversarial mutants: every mutant must be rejected (return 0) */
    const char *names[4] = {
        "drop_first_R_term",
        "shift_descent_index",
        "omit_robin_penalty",
        "discard_switch_tie"
    };
    MutationMode modes[4] = {
        MUT_DROP_FIRST_R_TERM,
        MUT_SHIFT_DESCENT_IDX,
        MUT_OMIT_ROBIN_PENALTY,
        MUT_DISCARD_SWITCH_TIE
    };
    for (int i = 0; i < 4; i++) {
        int mutant_ok = run_full_certification(modes[i]);
        if (mutant_ok) {
            fprintf(stderr, "FAIL: sabotaged mutant %s was unexpectedly accepted\n", names[i]);
            return 1;
        }
        printf("SABOTAGE PASS: mutant %s rejected as expected\n", names[i]);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--selftest") == 0) {
        return run_sabotage_selftest();
    }
    if (argc > 2 && strcmp(argv[1], "--mutant") == 0) {
        const char *mname = argv[2];
        MutationMode m = MUT_NONE;
        if (strcmp(mname, "drop_first_R_term") == 0) m = MUT_DROP_FIRST_R_TERM;
        else if (strcmp(mname, "shift_descent_index") == 0) m = MUT_SHIFT_DESCENT_IDX;
        else if (strcmp(mname, "omit_robin_penalty") == 0) m = MUT_OMIT_ROBIN_PENALTY;
        else if (strcmp(mname, "discard_switch_tie") == 0) m = MUT_DISCARD_SWITCH_TIE;
        else return 2;
        return run_full_certification(m) ? 0 : 1;
    }
    if (!run_full_certification(MUT_NONE)) {
        fprintf(stderr, "FAIL: certification failed\n");
        return 1;
    }
    return 0;
}
