#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Zero-libm C99 exact rational & interval certifier for the discrete
 * fourth-order L2-L1-H2 clamped Nash inequality (N >= 3, lambda >= 39/10).
 *
 * Uses checked 128-bit integer arithmetic only (no floating-point, no libm).
 */

__extension__ typedef __int128 i128;

typedef struct {
    i128 num;
    i128 den; /* always > 0 */
} Rat;

enum {
    SABOTAGE_NONE = 0,
    SABOTAGE_CUTOFF_38 = 1,
    SABOTAGE_WRONG_PHI = 2,
    SABOTAGE_SQRT_BOUND = 3,
    SABOTAGE_NONTERMINAL = 4
};

static i128 i128_abs(i128 x) { return x < 0 ? -x : x; }

static i128 gcd128(i128 a, i128 b) {
    a = i128_abs(a);
    b = i128_abs(b);
    while (b != 0) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a == 0 ? 1 : a;
}

static Rat rat_make(i128 num, i128 den) {
    Rat r;
    if (den == 0) {
        fprintf(stderr, "FATAL: zero denominator\n");
        abort();
    }
    if (den < 0) {
        num = -num;
        den = -den;
    }
    if (num == 0) {
        r.num = 0;
        r.den = 1;
        return r;
    }
    i128 g = gcd128(num, den);
    r.num = num / g;
    r.den = den / g;
    return r;
}

static i128 safe_mul(i128 a, i128 b) {
    i128 res;
    if (__builtin_mul_overflow(a, b, &res)) {
        fprintf(stderr, "FATAL: i128 multiplication overflow\n");
        abort();
    }
    return res;
}

static i128 safe_add(i128 a, i128 b) {
    i128 res;
    if (__builtin_add_overflow(a, b, &res)) {
        fprintf(stderr, "FATAL: i128 addition overflow\n");
        abort();
    }
    return res;
}

static i128 safe_sub(i128 a, i128 b) {
    i128 res;
    if (__builtin_sub_overflow(a, b, &res)) {
        fprintf(stderr, "FATAL: i128 subtraction overflow\n");
        abort();
    }
    return res;
}

static Rat rat_add(Rat a, Rat b) {
    i128 g = gcd128(a.den, b.den);
    i128 ad = a.den / g;
    i128 bd = b.den / g;
    return rat_make(safe_add(safe_mul(a.num, bd), safe_mul(b.num, ad)), safe_mul(ad, b.den));
}

static Rat rat_sub(Rat a, Rat b) {
    i128 g = gcd128(a.den, b.den);
    i128 ad = a.den / g;
    i128 bd = b.den / g;
    return rat_make(safe_sub(safe_mul(a.num, bd), safe_mul(b.num, ad)), safe_mul(ad, b.den));
}

static Rat rat_mul(Rat a, Rat b) {
    i128 g1 = gcd128(a.num, b.den);
    i128 g2 = gcd128(b.num, a.den);
    return rat_make(safe_mul(a.num / g1, b.num / g2), safe_mul(a.den / g2, b.den / g1));
}

static Rat rat_div(Rat a, Rat b) {
    if (b.num == 0) {
        fprintf(stderr, "FATAL: division by zero\n");
        abort();
    }
    Rat inv = rat_make(b.den, b.num);
    return rat_mul(a, inv);
}

static int rat_cmp(Rat a, Rat b) {
    /* Compare a.num * b.den vs b.num * a.den; denominators are reduced. */
    i128 g = gcd128(a.den, b.den);
    i128 bd = b.den / g;
    i128 ad = a.den / g;
    i128 lhs = safe_mul(a.num, bd);
    i128 rhs = safe_mul(b.num, ad);
    if (lhs < rhs) return -1;
    if (lhs > rhs) return 1;
    return 0;
}

static void print_i128(i128 x) {
    if (x < 0) {
        putchar('-');
        x = -x;
    }
    if (x >= 10) {
        print_i128(x / 10);
    }
    putchar('0' + (int)(x % 10));
}

static void print_rat(Rat r) {
    print_i128(r.num);
    if (r.den != 1) {
        putchar('/');
        print_i128(r.den);
    }
}

/*
 * Compute rigorous rational bracket [lo, hi] for sqrt(r) where r > 0,
 * with denominator Q = 2^20 = 1048576, verified by lo^2 <= r <= hi^2.
 */
static int rat_sqrt_bracket(Rat r, Rat *lo_out, Rat *hi_out, int sabotage) {
    if (r.num <= 0 || r.den <= 0) return -1;
    const i128 Q = 1048576LL; /* 2^20 */
    /* Find integer m such that m^2 * r.den <= r.num * Q^2 < (m+1)^2 * r.den */
    i128 target = safe_mul(r.num, Q * Q);
    i128 lo = 0;
    i128 hi = Q * (r.num / r.den + 2);
    while (lo + 1 < hi) {
        i128 mid = lo + (hi - lo) / 2;
        if (safe_mul(safe_mul(mid, mid), r.den) <= target) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    if (sabotage == SABOTAGE_SQRT_BOUND) {
        /* Sabotage upper bound below true sqrt */
        hi = lo;
    }
    Rat rlo = rat_make(lo, Q);
    Rat rhi = rat_make(hi, Q);
    /* Verify rigorously: rlo^2 <= r <= rhi^2 */
    if (rat_cmp(rat_mul(rlo, rlo), r) > 0) return 1;
    if (rat_cmp(rat_mul(rhi, rhi), r) < 0) return 2;
    *lo_out = rlo;
    *hi_out = rhi;
    return 0;
}

/*
 * Check Phi(t)^2 = 16*(1 - 2t - t^2)^2 / ((1 - t)^2 * (1 + t^2))
 * against lam^2 for t in [0, 1/5], returning:
 *   +1 if Phi(t) > lam (when 1 - 2t - t^2 > 0, t < 1, lam > 0)
 *    0 if equal
 *   -1 if Phi(t) < lam
 */
static int cmp_phi_sq_with_lam_sq(Rat t, Rat lam, int sabotage) {
    Rat one = rat_make(1, 1);
    Rat num_poly = rat_sub(rat_sub(one, rat_mul(rat_make(2, 1), t)), rat_mul(t, t));
    if (sabotage == SABOTAGE_WRONG_PHI) {
        num_poly = rat_add(rat_sub(one, rat_mul(rat_make(2, 1), t)), rat_mul(t, t));
    }
    if (num_poly.num <= 0) return -1;
    Rat one_minus_t = rat_sub(one, t);
    Rat one_plus_t2 = rat_add(one, rat_mul(t, t));
    Rat phi_sq = rat_div(
        rat_mul(rat_make(16, 1), rat_mul(num_poly, num_poly)),
        rat_mul(rat_mul(one_minus_t, one_minus_t), one_plus_t2)
    );
    Rat lam_sq = rat_mul(lam, lam);
    return rat_cmp(phi_sq, lam_sq);
}

static int run_certification(int sabotage, int verbose) {
    /* 1. Verify elementary all-N exclusion inequalities */
    Rat lam0 = (sabotage == SABOTAGE_CUTOFF_38) ? rat_make(38, 10) : rat_make(39, 10);
    Rat lam1 = rat_make(4, 1);
    Rat one = rat_make(1, 1);
    Rat p_loc = rat_make(9, 10);

    /* ||u||_1 <= 1 + 1/lam0 */
    Rat l1_cap = rat_add(one, rat_div(one, lam0));
    /* q_loc = l1_cap - p_loc */
    Rat q_loc = rat_sub(l1_cap, p_loc);
    /* Require p_loc^2 + q_loc^2 < 1 and p_loc > 2 * q_loc */
    Rat sum_sq = rat_add(rat_mul(p_loc, p_loc), rat_mul(q_loc, q_loc));
    if (rat_cmp(sum_sq, one) >= 0) {
        if (verbose) fprintf(stderr, "FAIL: localization sum_sq >= 1\n");
        return 1;
    }
    if (rat_cmp(p_loc, rat_mul(rat_make(2, 1), q_loc)) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: localization p <= 2q\n");
        return 1;
    }

    /* Peak-row bound: (4 - 60/19) * q^2 <= (4 - lam0) * q => q <= 19/16 * (4 - lam0) */
    Rat coeff_q2 = rat_sub(rat_make(4, 1), rat_make(60, 19)); /* 16/19 */
    if (coeff_q2.num <= 0) return 1;
    Rat q_max = rat_div(rat_sub(lam1, lam0), coeff_q2);

    /* Nonterminal peak impossibility: 2*p_loc - q_max > 1 */
    Rat nonterm_diff = rat_sub(rat_mul(rat_make(2, 1), p_loc), q_max);
    if (rat_cmp(nonterm_diff, one) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: nonterminal peak margin <= 1\n");
        return 2;
    }

    /* Residual discarded-mass margin: lam0 - 2 - 13 * q_max > 0 */
    Rat resid_margin = rat_sub(rat_sub(lam0, rat_make(2, 1)), rat_mul(rat_make(13, 1), q_max));
    if (resid_margin.num <= 0) {
        if (verbose) fprintf(stderr, "FAIL: residual discarded-mass margin <= 0\n");
        return 3;
    }

    /* 2. Evaluate monotonicity numerator 1 + 3t(1-t) + 3t^3 > 0 at 41 grid points k/200 in [0, 1/5] */
    /* (Continuous monotonicity on [0, 1/5] is proved analytically in Lemma 1 and Lean 4.) */
    for (int k = 0; k <= 40; k++) {
        Rat t = rat_make(k, 200);
        Rat poly = rat_sub(rat_sub(one, rat_mul(rat_make(2, 1), t)), rat_mul(t, t));
        if (poly.num <= 0) return 4;
        Rat mono_num = rat_add(
            one,
            rat_add(
                rat_mul(rat_make(3, 1), rat_mul(t, rat_sub(one, t))),
                rat_mul(rat_make(3, 1), rat_mul(t, rat_mul(t, t)))
            )
        );
        if (mono_num.num <= 0) return 4;
    }

    /* Check Phi(1/5)^2 = 98/13 < (39/10)^2 */
    if (cmp_phi_sq_with_lam_sq(rat_make(1, 5), lam0, sabotage) >= 0) {
        if (verbose) fprintf(stderr, "FAIL: Phi(1/5) >= lam0\n");
        return 5;
    }
    /* Check Phi(0)^2 = 16 == 4^2 */
    if (cmp_phi_sq_with_lam_sq(rat_make(0, 1), lam1, sabotage) != 0) {
        if (verbose) fprintf(stderr, "FAIL: Phi(0) != 4\n");
        return 5;
    }

    /* 3. Verify nonterminal e_{N-1} strictly worse than e_N at lam = 4 (common penalty cancels) */
    /* For e_{N-1} (N >= 3): E_2 = 1^2 + (-2)^2 = 5 (earlier singletons k <= N-2 give E_2 = 6), ||u||_1 = 1. */
    /* Mutate nonterminal energy floor from 5 to 1 so a nonterminal singleton falsely survives. */
    Rat e_nonterm = (sabotage == SABOTAGE_NONTERMINAL) ? rat_make(1, 1) : rat_make(5, 1);
    Rat J_nonterm = rat_add(e_nonterm, lam1);
    Rat J_eN = rat_add(one, lam1);
    if (rat_cmp(J_nonterm, J_eN) <= 0) {
        if (verbose) fprintf(stderr, "FAIL: nonterminal singleton not strictly worse than e_N\n");
        return 6;
    }

    /* 4. Compute root sign-change intervals in (0, 1/5) and upper bounds g_upper < 1 + lam for test lambdas */
    Rat test_lams[3];
    test_lams[0] = rat_make(39, 10);
    test_lams[1] = rat_make(79, 20);
    test_lams[2] = rat_make(399, 100);

    if (verbose) {
        printf("EXACT EXCLUSION CONSTANTS (lam0=");
        print_rat(lam0);
        printf("):\n");
        printf("  l1_cap = "); print_rat(l1_cap); printf("\n");
        printf("  q_max  = "); print_rat(q_max); printf("\n");
        printf("  2p-q   > "); print_rat(nonterm_diff); printf(" (> 1)\n");
        printf("  margin = "); print_rat(resid_margin); printf(" (> 0)\n");
        printf("TWO-SITE BRANCH ROOT BRACKETS (0 < t < 1/5):\n");
    }

    for (int idx = 0; idx < 3; idx++) {
        Rat lam = test_lams[idx];
        Rat lo = rat_make(0, 1);
        Rat hi = rat_make(1, 5);
        /* 14 steps of exact rational bisection -> width (1/5) * 2^-14 ~ 1.22e-5, den <= 5 * 2^14 = 81920 */
        for (int step = 0; step < 14; step++) {
            Rat mid = rat_div(rat_add(lo, hi), rat_make(2, 1));
            int c = cmp_phi_sq_with_lam_sq(mid, lam, sabotage);
            if (c > 0) {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        /* Verify strict sign change on [lo, hi] via independent exact polynomial check (no sabotage bypass) */
        if (cmp_phi_sq_with_lam_sq(lo, lam, SABOTAGE_NONE) <= 0) return 7;
        if (cmp_phi_sq_with_lam_sq(hi, lam, SABOTAGE_NONE) >= 0) return 7;

        /* Compute exact rational upper bound g_upper < 1 + lam (witnessing J_min <= g_upper) and positive g_lower_est */
        Rat r_lo = rat_add(one, rat_mul(lo, lo));
        Rat r_hi = rat_add(one, rat_mul(hi, hi));
        Rat s_lo_l, s_lo_h, s_hi_l, s_hi_h;
        if (rat_sqrt_bracket(r_lo, &s_lo_l, &s_lo_h, sabotage) != 0) return 8;
        if (rat_sqrt_bracket(r_hi, &s_hi_l, &s_hi_h, sabotage) != 0) return 8;

        Rat e2_lo = rat_div(
            rat_add(rat_sub(one, rat_mul(rat_make(4, 1), lo)), rat_mul(rat_make(5, 1), rat_mul(lo, lo))),
            r_lo
        );
        Rat g_upper = rat_add(e2_lo, rat_div(rat_mul(lam, rat_add(one, lo)), s_lo_l));
        Rat e2_hi = rat_div(
            rat_add(rat_sub(one, rat_mul(rat_make(4, 1), hi)), rat_mul(rat_make(5, 1), rat_mul(hi, hi))),
            r_hi
        );
        Rat g_lower_est = rat_add(e2_hi, rat_div(rat_mul(lam, rat_add(one, hi)), s_hi_h));
        /* Verify g_upper < 1 + lam (strictly beats singleton e_N!) */
        if (rat_cmp(g_upper, rat_add(one, lam)) >= 0) return 9;
        if (g_lower_est.num <= 0) return 9;

        if (verbose) {
            printf("  lam="); print_rat(lam);
            printf(": t in ["); print_rat(lo); printf(", "); print_rat(hi); printf("]");
            printf(", g_upper="); print_rat(g_upper);
            printf(" < 1+lam="); print_rat(rat_add(one, lam));
            printf("\n");
        }
    }

    /* 5. Discrete N = 3..10 exact rational competitor check at lam = 39/10 */
    /* Test explicit integer-scaled vectors beating nothing: (1, -1, ..., 1) vs two-site at t = 1/40 */
    Rat t_wit = rat_make(1, 40);
    Rat r_wit = rat_add(one, rat_mul(t_wit, t_wit)); /* 1601/1600 */
    Rat sw_lo, sw_hi;
    if (rat_sqrt_bracket(r_wit, &sw_lo, &sw_hi, sabotage) != 0) return 10;
    Rat J_wit_up = rat_add(
        rat_div(
            rat_add(rat_sub(one, rat_mul(rat_make(4, 1), t_wit)), rat_mul(rat_make(5, 1), rat_mul(t_wit, t_wit))),
            r_wit
        ),
        rat_div(rat_mul(lam0, rat_add(one, t_wit)), sw_lo)
    );
    /* Verify J_wit_up < 49/10 = 1 + 39/10 */
    if (rat_cmp(J_wit_up, rat_add(one, lam0)) >= 0) return 11;

    /* For N = 3..10, check alternating vector u_j = (-1)^j (all |u_j|=1, ||u||_2^2 = N-1) */
    for (int N = 3; N <= 10; N++) {
        int n = N - 1;
        /* E_2 for u = (+1, -1, +1, ...):
         * j=2: 1^2 = 1; j=3: (-1 - 2)^2 = 9; j>=4: (+-1 - 2(-+1) + +-1)^2 = 16 each */
        int e2_alt = 1 + 9 + (n - 2) * 16;
        Rat r_n = rat_make(n, 1);
        Rat sn_lo, sn_hi;
        if (rat_sqrt_bracket(r_n, &sn_lo, &sn_hi, sabotage) != 0) return 12;
        Rat J_alt_lo = rat_add(rat_make(e2_alt, n), rat_div(rat_mul(lam0, r_n), sn_hi));
        if (rat_cmp(J_alt_lo, J_wit_up) <= 0) return 13;
    }

    if (verbose) {
        printf("PASS: exact rational inequalities, 41-point Phi sample check, root brackets, and N=3..10 checks verified (FMA=0).\n");
    }
    return 0;
}

static int run_selftest(void) {
    /* Paired sabotage control verification (MT-424):
     * 1) Assert unsabotaged control passes (rc == 0).
     * 2) Assert all 4 sabotaged mutants fail (rc != 0).
     */
    int rc_control = run_certification(SABOTAGE_NONE, 0);
    if (rc_control != 0) {
        fprintf(stderr, "SELFTEST FAIL: unsabotaged control returned %d\n", rc_control);
        return 1;
    }
    const char *mutant_names[4] = {
        "SABOTAGE_CUTOFF_38",
        "SABOTAGE_WRONG_PHI",
        "SABOTAGE_SQRT_BOUND",
        "SABOTAGE_NONTERMINAL"
    };
    int mutant_codes[4] = {
        SABOTAGE_CUTOFF_38,
        SABOTAGE_WRONG_PHI,
        SABOTAGE_SQRT_BOUND,
        SABOTAGE_NONTERMINAL
    };
    for (int i = 0; i < 4; i++) {
        int rc_mut = run_certification(mutant_codes[i], 0);
        if (rc_mut == 0) {
            fprintf(stderr, "SELFTEST FAIL: sabotaged mutant %s was erroneously accepted (rc=0)\n",
                    mutant_names[i]);
            return 1;
        }
        printf("SELFTEST OK: mutant %s rejected (rc=%d)\n", mutant_names[i], rc_mut);
    }
    printf("SELFTEST PASS: unsabotaged control accepted (rc=0) and 4/4 sabotaged mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc == 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }
    if (argc != 1) {
        fprintf(stderr, "Usage: %s [--selftest]\n", argv[0]);
        return 2;
    }
    return run_certification(SABOTAGE_NONE, 1);
}
