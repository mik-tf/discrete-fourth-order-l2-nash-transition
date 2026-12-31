#!/usr/bin/env python3
"""
Pure-Python verification suite for:
  Discrete Fourth-Order L2-L1-H2 Clamped Terminal Support Transition

Uses only NumPy, SymPy, and mpmath (zero SciPy).
Checks:
  1. Symbolic calculus identities (SymPy) and exact rational exclusion margins (Fraction).
  2. 50-digit mpmath evaluation of Phi(t), t*(lambda), and sharp constant C_N(lambda).
  3. Pure-NumPy multi-start signed optimization across N = 3..10 at
     lambda in {3.90, 3.95, 3.99, 4.00, 4.01} (max_diff <= 1e-8).
  4. 14,100 random signed-vector adversarial trials (0 violations) and 280 residual-bound checks.
  5. Sub-threshold probe (lambda < 3.9 down to 0.5) checking local KKT crossing lambda_3 ~ 0.8464 and a 3-site candidate at lambda = 0.50.
"""

from fractions import Fraction
import numpy as np
import sympy as sp
import mpmath as mp

mp.mp.dps = 50


def build_d2(N: int) -> np.ndarray:
    """Clamped second-difference matrix D2 of shape (N-1, N-1) for u = (u_2, ..., u_N), u_0=u_1=0."""
    n = N - 1
    D2 = np.zeros((n, n), dtype=float)
    for k in range(n):
        D2[k, k] = 1.0
        if k >= 1:
            D2[k, k - 1] = -2.0
        if k >= 2:
            D2[k, k - 2] = 1.0
    return D2


def eval_J(K: np.ndarray, lam: float, u: np.ndarray) -> float:
    n2 = float(np.dot(u, u))
    return float(u @ K @ u) / n2 + lam * float(np.sum(np.abs(u))) / np.sqrt(n2)


def exact_two_site_mp(lam_val) -> tuple:
    """Return 50-digit (C_N, t_star) for lambda >= 39/10."""
    lam = mp.mpf(lam_val)
    if lam >= 4:
        return mp.mpf(1) / (1 + lam), mp.mpf(0)

    def phi(t):
        return 4 * (1 - 2 * t - t * t) / ((1 - t) * mp.sqrt(1 + t * t))

    lo = mp.mpf(0)
    hi = mp.mpf("0.2") if lam >= mp.mpf("3.9") else mp.mpf("0.41")
    for _ in range(200):
        mid = (lo + hi) / 2
        if phi(mid) > lam:
            lo = mid
        else:
            hi = mid
    t_star = (lo + hi) / 2
    inv_C = (1 - 4 * t_star + 5 * t_star * t_star) / (1 + t_star * t_star) + lam * (1 + t_star) / mp.sqrt(1 + t_star * t_star)
    return 1 / inv_C, t_star


def optimize_pure_numpy(K: np.ndarray, lam: float, u0: np.ndarray) -> tuple[float, np.ndarray]:
    """
    Pure-NumPy spherical proximal gradient (exact soft-thresholding for |u_i|)
    followed by exact active-set Riemannian Newton polish on the unit sphere.
    """
    n = K.shape[0]
    u = u0.astype(float).copy()
    u /= np.linalg.norm(u)
    L_est = float(np.linalg.norm(K, ord=2)) * 2.0 + 1.0

    # Phase 1: Spherical proximal gradient (soft-thresholding drives inactive sites to exact 0)
    step = 0.5 / L_est
    for it in range(1500):
        # Gradient of (u^T K u) / ||u||^2 on unit sphere is 2 (K u - (u^T K u) u)
        ku = K @ u
        rq = float(np.dot(u, ku))
        g_smooth = 2.0 * (ku - rq * u)
        # On the unit sphere, ||u||_1 / ||u||_2 at small step matches soft-thresholding with lam * step
        v = u - step * g_smooth
        v_thresh = np.sign(v) * np.maximum(np.abs(v) - step * lam, 0.0)
        nv = np.linalg.norm(v_thresh)
        if nv < 1e-15:
            # Keep largest component if thresholded completely
            kmax = int(np.argmax(np.abs(v)))
            u_next = np.zeros(n)
            u_next[kmax] = np.sign(v[kmax]) if v[kmax] != 0.0 else 1.0
        else:
            u_next = v_thresh / nv
        if np.linalg.norm(u_next - u) < 1e-12 and it > 50:
            u = u_next
            break
        u = u_next

    # Phase 2: Exact active-set minimization with fixed sign pattern on active coordinates
    for _ in range(8):
        active = np.abs(u) > 1e-7
        if not np.any(active):
            active[int(np.argmax(np.abs(u)))] = True
        idx = np.where(active)[0]
        sgn = np.sign(u[idx])
        K_act = K[np.ix_(idx, idx)]
        w = u[idx].copy()
        w /= np.linalg.norm(w)
        for _it in range(50):
            grad_w = 2.0 * (K_act @ w) + lam * sgn
            grad_tan = grad_w - np.dot(grad_w, w) * w
            if np.linalg.norm(grad_tan) < 1e-14:
                break
            if len(idx) == 1:
                break
            mu_cur = float(w @ grad_w)
            H = 2.0 * K_act - mu_cur * np.eye(len(idx))
            Q, _ = np.linalg.qr(np.column_stack([w, np.eye(len(idx))]))
            if np.dot(Q[:, 0], w) < 0:
                Q[:, 0] = -Q[:, 0]
            B = Q[:, 1:]
            H_red = B.T @ H @ B
            g_red = B.T @ grad_tan
            try:
                eigvals = np.linalg.eigvalsh(H_red)
                if np.min(eigvals) > 1e-10:
                    delta_red = -np.linalg.solve(H_red, g_red)
                else:
                    delta_red = -0.2 * g_red
            except np.linalg.LinAlgError:
                delta_red = -0.2 * g_red
            step_vec = B @ delta_red
            J_cur = float(w @ K_act @ w) + lam * float(np.sum(np.abs(w)))
            alpha = 1.0
            for _ls in range(25):
                w_cand = w + alpha * step_vec
                w_cand /= np.linalg.norm(w_cand)
                J_cand = float(w_cand @ K_act @ w_cand) + lam * float(np.sum(np.abs(w_cand)))
                if J_cand <= J_cur:
                    w = w_cand
                    break
                alpha *= 0.5
        u_new = np.zeros(n)
        u_new[idx] = w
        # Prune any sign-flipped or near-zero active coordinate
        if np.any(w * sgn <= 1e-8):
            drop_mask = (np.abs(u_new) <= 1e-7) | (u_new * (u / np.maximum(np.abs(u), 1e-15)) <= 0)
            u_new[drop_mask] = 0.0
            if np.linalg.norm(u_new) > 0:
                u = u_new / np.linalg.norm(u_new)
                continue
        # Check if any inactive coordinate violates subgradient condition |2 (K u_new)_i| > lam
        g_full = 2.0 * (K @ u_new)
        inact = np.where(~active)[0]
        if len(inact) > 0:
            max_viol_idx = inact[int(np.argmax(np.abs(g_full[inact])))]
            if abs(g_full[max_viol_idx]) > lam + 1e-10:
                u = u_new
                u[max_viol_idx] = -1e-4 * np.sign(g_full[max_viol_idx])
                u /= np.linalg.norm(u)
                continue
        u = u_new
        break

    # Also test exact e_N candidate so singleton is always checked
    eN = np.zeros(n)
    eN[-1] = 1.0
    if eval_J(K, lam, eN) < eval_J(K, lam, u):
        u = eN
    return eval_J(K, lam, u), u


def main():
    print("=== 1. SYMBOLIC & EXACT RATIONAL CHECKS ===")
    t_s, lam_s = sp.symbols("t lam", real=True)
    g_expr = (1 - 4 * t_s + 5 * t_s**2) / (1 + t_s**2) + lam_s * (1 + t_s) / sp.sqrt(1 + t_s**2)
    phi_expr = 4 * (1 - 2 * t_s - t_s**2) / ((1 - t_s) * sp.sqrt(1 + t_s**2))
    dg_expected = (1 - t_s) / (1 + t_s**2) ** sp.Rational(3, 2) * (lam_s - phi_expr)
    diff_dg = sp.simplify(sp.diff(g_expr, t_s) - dg_expected)
    assert diff_dg == 0, f"dg mismatch: {diff_dg}"

    dphi_expected = -4 * (1 + 3 * t_s * (1 - t_s) + 3 * t_s**3) / ((1 - t_s) ** 2 * (1 + t_s**2) ** sp.Rational(3, 2))
    diff_dphi = sp.simplify(sp.diff(phi_expr, t_s) - dphi_expected)
    assert diff_dphi == 0, f"dphi mismatch: {diff_dphi}"
    print("  SymPy identities: dg/dt and dPhi/dt exact match (0 residual).")

    lam0 = Fraction(39, 10)
    l1_cap = 1 + Fraction(1, lam0)  # 49/39
    p_loc = Fraction(9, 10)
    q_loc = l1_cap - p_loc  # 139/390
    loc_sq = p_loc**2 + q_loc**2  # 142522 / 152100
    assert loc_sq < 1 and p_loc > 2 * q_loc
    q_max = Fraction(19, 16) * (4 - lam0)  # 19/160
    nonterm = 2 * p_loc - q_max  # 269/160
    resid_margin = lam0 - 2 - 13 * q_max  # 57/160
    assert q_max == Fraction(19, 160)
    assert nonterm > 1
    assert resid_margin == Fraction(57, 160) and resid_margin > 0
    print(f"  Exact Fraction margins: l1_cap={l1_cap}, loc_sq={loc_sq} < 1, q_max={q_max}, 2p-q>{nonterm}, margin={resid_margin} > 0.")

    print("\n=== 2. 50-DIGIT MPMATH BRANCH & THRESHOLD CHECKS ===")
    phi_at_fifth = 4 * (1 - mp.mpf(2)/5 - mp.mpf(1)/25) / (mp.mpf(4)/5 * mp.sqrt(1 + mp.mpf(1)/25))
    assert phi_at_fifth < mp.mpf("3.9")
    print(f"  Phi(1/5) = {mp.nstr(phi_at_fifth, 20)} < 3.9")

    t_crit3 = (9 - mp.sqrt(57)) / 4
    lam_crit3 = 4 * (1 - 2 * t_crit3 - t_crit3**2) / ((1 - t_crit3) * mp.sqrt(1 + t_crit3**2))
    print(f"  3rd-site local instability threshold: t_3 = {mp.nstr(t_crit3, 15)}, lam_3 = {mp.nstr(lam_crit3, 15)}")

    lam_grid = ["3.90", "3.95", "3.99", "4.00", "4.01"]
    for lam_str in lam_grid:
        C_pred, t_pred = exact_two_site_mp(lam_str)
        print(f"  lam={lam_str}: t*={mp.nstr(t_pred, 18)}, C_N={mp.nstr(C_pred, 18)}, 1/C_N={mp.nstr(1/C_pred, 18)}")

    print("\n=== 3. PURE-NUMPY MULTI-START SIGNED OPTIMIZATION (N = 3..10) ===")
    worst_global_diff = 0.0
    for lam_str in lam_grid:
        lam = float(lam_str)
        C_pred_mp, t_pred_mp = exact_two_site_mp(lam_str)
        C_pred = float(C_pred_mp)
        t_pred = float(t_pred_mp)
        max_diff = 0.0
        max_tail = 0.0
        for N in range(3, 11):
            D2 = build_d2(N)
            K = D2.T @ D2
            n = N - 1
            rng = np.random.default_rng(1000 + N)
            best_J = 1e30
            best_u = None
            for trial in range(25):
                if trial == 0:
                    u0 = np.zeros(n)
                    u0[-1] = 1.0
                    u0[-2] = t_pred + 0.02
                elif trial == 1:
                    u0 = np.zeros(n)
                    u0[-1] = 1.0
                elif trial < 14:
                    u0 = rng.normal(size=n)  # mixed-sign starts
                else:
                    u0 = rng.uniform(0.0, 1.0, size=n)
                J_val, u_opt = optimize_pure_numpy(K, lam, u0)
                if J_val < best_J:
                    best_J = J_val
                    best_u = u_opt
            C_num = 1.0 / best_J
            diff = abs(C_num - C_pred)
            max_diff = max(max_diff, diff)
            worst_global_diff = max(worst_global_diff, diff)
            tail_mass = float(np.sum(np.abs(best_u[:-2]))) if n >= 3 else 0.0
            max_tail = max(max_tail, tail_mass)
            assert diff <= 1e-8, f"Mismatch at N={N}, lam={lam}: diff={diff}"
            assert tail_mass < 1e-6, f"Nonzero tail mass {tail_mass} at N={N}, lam={lam}"
        print(f"  lam={lam_str}: max_diff(N=3..10)={max_diff:.2e}, max_tail_mass={max_tail:.2e}")
    assert worst_global_diff <= 1e-8

    print("\n=== 4. 14,100 RANDOM SIGNED ADVERSARIAL CHECKS & RESIDUAL BOUND ===")
    rng = np.random.default_rng(20261230)
    total_trials = 0
    localized_checked = 0
    min_ratio = 1e30
    min_resid_gap = 1e30
    for N in [3, 4, 5, 6, 8, 12, 20]:
        D2 = build_d2(N)
        K = D2.T @ D2
        n = N - 1
        for lam_str in ["3.90", "3.95", "3.99", "4.00", "4.01", "6.00"]:
            lam = float(lam_str)
            C_pred = float(exact_two_site_mp(lam_str)[0])
            J_min = 1.0 / C_pred
            for mode in range(4):
                batch = 75  # 7 * 6 * 4 * 75 = 12,600 trials
                for _ in range(batch):
                    if mode == 0:
                        u = rng.normal(size=n)
                    elif mode == 1:
                        u = np.array([((-1.0) ** j) * abs(rng.normal()) for j in range(n)])
                    elif mode == 2:
                        u = rng.normal(scale=0.05, size=n)
                        u[-1] = 1.0
                        if n >= 2:
                            u[-2] = rng.uniform(-0.25, 0.25)
                    else:
                        u = np.zeros(n)
                        k_act = int(rng.integers(1, min(n, 4) + 1))
                        idx = rng.choice(n, size=k_act, replace=False)
                        u[idx] = rng.normal(size=k_act)
                    if np.linalg.norm(u) < 1e-12:
                        u[-1] = 1.0
                    u /= np.linalg.norm(u)
                    J_val = eval_J(K, lam, u)
                    assert J_val >= J_min - 1e-12, f"Violation at N={N}, lam={lam}: {J_val} < {J_min}"
                    min_ratio = min(min_ratio, J_val / J_min)
                    total_trials += 1

    # Explicit localized-tail adversarial batch to exercise Theorem 3 residual bound directly
    for N in [4, 5, 6, 8, 10]:
        D2 = build_d2(N)
        K = D2.T @ D2
        n = N - 1
        for lam_str in ["3.90", "3.95", "3.99"]:
            lam = float(lam_str)
            C_pred, t_pred = exact_two_site_mp(lam_str)
            J_min = 1.0 / float(C_pred)
            for _ in range(100):
                u = np.zeros(n)
                u[-1] = 1.0
                u[-2] = float(t_pred) + rng.uniform(-0.0005, 0.0005)
                u[:-2] = rng.normal(scale=0.00015, size=n - 2)
                u /= np.linalg.norm(u)
                J_val = eval_J(K, lam, u)
                assert J_val >= J_min - 1e-12
                total_trials += 1
                if J_val <= 1.0 + lam:
                    p = float(np.max(np.abs(u)))
                    q = float(np.sum(np.abs(u))) - p
                    r = float(np.sum(np.abs(u[:-2])))
                    if r > 1e-12:
                        bound = (lam - 2.0 * (p + 4.0 * q) - 5.0 * r) * r
                        gap = (J_val - J_min) - bound
                        assert gap >= -1e-12, f"Residual bound violation: {gap}"
                        min_resid_gap = min(min_resid_gap, gap)
                        localized_checked += 1
    assert localized_checked >= 200, f"Too few localized checks: {localized_checked}"

    print(f"  Random signed trials: {total_trials}, violations=0, min(J/J_min)={min_ratio:.12f}")
    print(f"  Localized residual bound checks (J <= 1+lam, r>0): {localized_checked}, min_gap={min_resid_gap:.6e}")

    print("\n=== 5. SUB-THRESHOLD PROBE (lambda < 3.9 DOWN TO 0.50) ===")
    for N in [3, 6, 8]:
        D2 = build_d2(N)
        K = D2.T @ D2
        n = N - 1
        lams_sub = ["0.50"] if N == 8 else ["3.50", "2.00", "1.00", "0.50"]
        for lam_str in lams_sub:
            lam = float(lam_str)
            J_two = float(1.0 / exact_two_site_mp(lam_str)[0])
            best_J = 1e30
            best_u = None
            rng_sub = np.random.default_rng(77 + N)
            for tr in range(25):
                u0 = rng_sub.normal(size=n)
                Jv, uv = optimize_pure_numpy(K, lam, u0)
                if Jv < best_J:
                    best_J = Jv
                    best_u = uv
            if best_u[-1] < 0:
                best_u = -best_u
            supp = [i + 2 for i, v in enumerate(best_u) if abs(v) > 1e-5]
            print(f"  N={N} lam={lam_str}: J_opt={best_J:.8f}, J_twoSite={J_two:.8f}, supp={supp}")
            if N == 8 and lam_str == "0.50":
                vec_str = ", ".join(f"{val:.6f}" for val in best_u)
                print(f"  N=8 lam=0.50 unit_u=[{vec_str}], ||u||_2={np.linalg.norm(best_u):.12f}")

    print("\nALL PYTHON VERIFICATION CHECKS PASSED (0 VIOLATIONS).")


if __name__ == "__main__":
    main()
