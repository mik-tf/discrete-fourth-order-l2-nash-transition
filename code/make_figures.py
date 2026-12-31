#!/usr/bin/env python3
"""
Generate publication figures for:
  Discrete Fourth-Order L2-L1-H2 Clamped Terminal Support Transition

Pure NumPy + mpmath + Matplotlib (zero SciPy).
Designed for zero legend/text/curve/spine collisions (MT-392).
"""

from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt


def phi_curve(t: np.ndarray) -> np.ndarray:
    return 4.0 * (1.0 - 2.0 * t - t * t) / ((1.0 - t) * np.sqrt(1.0 + t * t))


def solve_t_star(lam: float) -> float:
    if lam >= 4.0:
        return 0.0
    lo, hi = 0.0, 0.41
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if float(phi_curve(np.array([mid]))[0]) > lam:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def inv_c_two_site(t: float, lam: float) -> float:
    return (1.0 - 4.0 * t + 5.0 * t * t) / (1.0 + t * t) + lam * (1.0 + t) / np.sqrt(1.0 + t * t)


def make_fig1(out_path: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    plt.subplots_adjust(wspace=0.26, left=0.07, right=0.98, top=0.90, bottom=0.14)

    # Panel (a): Sharp constant C_N(lambda) on [3.5, 4.5]
    lams_ext = np.linspace(3.50, 3.90, 120)
    lams_cert = np.linspace(3.90, 4.00, 80)
    lams_left = np.linspace(3.50, 4.00, 200)
    lams_right = np.linspace(4.00, 4.50, 100)
    c_ext = np.array([1.0 / inv_c_two_site(solve_t_star(l), l) for l in lams_ext])
    c_cert = np.array([1.0 / inv_c_two_site(solve_t_star(l), l) for l in lams_cert])

    ax1.plot(lams_ext, c_ext, color="#1f4e78", lw=1.8, ls=":",
             label=r"Two-site continuation ($\lambda < 39/10$, unproved)")
    ax1.plot(lams_cert, c_cert, color="#1f4e78", lw=2.4,
             label=r"Proved branch $C_N(\lambda)$ ($\lambda \geq 39/10$)")
    ax1.plot(lams_right, 1.0 / (1.0 + lams_right), color="#1f4e78", lw=2.4)
    ax1.plot(lams_left, 1.0 / (1.0 + lams_left), color="#b45309", lw=1.6, ls="--",
             label=r"Singleton formula $1/(1+\lambda)$ ($\lambda < 4$)")

    # Formula points matched separately by N = 3..10 multi-start optimization
    pts_lam = np.array([3.90, 3.95, 3.99, 4.00, 4.01])
    pts_c = np.array([1.0 / inv_c_two_site(solve_t_star(l), l) if l < 4.0 else 1.0 / (1.0 + l) for l in pts_lam])
    ax1.scatter(pts_lam, pts_c, color="#b91c1c", s=34, zorder=5, label=r"Formula pts (matched by $N=3\dots 10$)")

    ax1.axvline(3.90, color="#6b7280", lw=1.1, ls=":")
    ax1.axvline(4.00, color="#374151", lw=1.2, ls="-.")

    ax1.set_xlim(3.48, 4.52)
    ax1.set_ylim(0.175, 0.232)
    ax1.set_xlabel(r"Penalty parameter $\lambda$", fontsize=10.5)
    ax1.set_ylabel(r"Sharp constant $C_N(\lambda)$", fontsize=10.5)
    ax1.set_title(r"(a) Sharp Nash constant across $\lambda = 4$", fontsize=11, pad=8)
    ax1.grid(True, alpha=0.22, lw=0.6)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#d1d5db", fontsize=8.5)

    # Clear annotations well away from curves and spines
    ax1.annotate(r"$\lambda_0 = 39/10$", xy=(3.90, 0.179), xytext=(3.60, 0.181),
                 arrowprops=dict(arrowstyle="->", color="#4b5563", lw=1.0),
                 fontsize=9, color="#374151")
    ax1.annotate(r"$\lambda_1 = 4$", xy=(4.00, 0.200), xytext=(4.12, 0.209),
                 arrowprops=dict(arrowstyle="->", color="#374151", lw=1.0),
                 fontsize=9, color="#111827")

    # Panel (b): Stationary curve Phi(t) on [0, 0.40]
    ts_cert = np.linspace(0.0, 0.20, 150)
    ts_ext = np.linspace(0.20, 0.40, 150)
    ax2.plot(ts_cert, phi_curve(ts_cert), color="#1f4e78", lw=2.4,
             label=r"$\Phi(t)$ on $[0, 1/5]$ (proved decreasing)")
    ax2.plot(ts_ext, phi_curve(ts_ext), color="#6b7280", lw=1.8, ls="--",
             label=r"$\Phi(t)$ for $t > 1/5$ (unproved optimality)")

    t39 = solve_t_star(3.90)
    t3 = (9.0 - np.sqrt(57.0)) / 4.0
    lam3 = float(phi_curve(np.array([t3]))[0])
    lam_fifth = float(phi_curve(np.array([0.20]))[0])

    ax2.scatter([0.0, t39, 0.20, t3], [4.0, 3.90, lam_fifth, lam3],
                color=["#111827", "#b91c1c", "#1f4e78", "#b45309"], s=36, zorder=5)
    ax2.axhline(3.90, color="#b91c1c", lw=1.0, ls=":")
    ax2.axvline(0.20, color="#1f4e78", lw=1.0, ls=":")

    ax2.set_xlim(-0.02, 0.42)
    ax2.set_ylim(0.0, 4.55)
    ax2.set_xlabel(r"Two-site amplitude ratio $t = u_{N-1}/u_N$", fontsize=10.5)
    ax2.set_ylabel(r"Stationary curve $\Phi(t)$", fontsize=10.5)
    ax2.set_title(r"(b) Monotone curve $\lambda = \Phi(t)$", fontsize=11, pad=8)
    ax2.grid(True, alpha=0.22, lw=0.6)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95, edgecolor="#d1d5db", fontsize=8.5)

    ax2.annotate(r"$(t^*(3.9),\, 3.9)$", xy=(t39, 3.90), xytext=(0.06, 4.18),
                 arrowprops=dict(arrowstyle="->", color="#b91c1c", lw=1.0),
                 fontsize=8.5, color="#991b1b")
    ax2.annotate(r"$t = 1/5,\ \Phi = 14/\sqrt{26}$", xy=(0.20, lam_fifth), xytext=(0.23, 3.05),
                 arrowprops=dict(arrowstyle="->", color="#1f4e78", lw=1.0),
                 fontsize=8.5, color="#1f4e78")
    ax2.annotate(r"Local KKT threshold $(t_3, \lambda_3)$", xy=(t3, lam3), xytext=(0.11, 0.45),
                 arrowprops=dict(arrowstyle="->", color="#b45309", lw=1.0),
                 fontsize=8.5, color="#92400e")

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def make_fig2(out_path: Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.5), dpi=300)
    plt.subplots_adjust(wspace=0.26, left=0.07, right=0.98, top=0.90, bottom=0.14)

    # Panel (a): Discarded-mass residual bound J_N(u) - J_min vs r at lam = 3.90
    lam = 3.90
    t_star = solve_t_star(lam)
    J_min = inv_c_two_site(t_star, lam)
    N = 8
    n = N - 1
    D2 = np.zeros((n, n))
    for k in range(n):
        D2[k, k] = 1.0
        if k >= 1:
            D2[k, k - 1] = -2.0
        if k >= 2:
            D2[k, k - 2] = 1.0
    K = D2.T @ D2

    rng = np.random.default_rng(42)
    rs = []
    diffs = []
    for scale in np.linspace(0.00005, 0.00055, 25):
        for _ in range(8):
            u = np.zeros(n)
            u[-1] = 1.0
            u[-2] = t_star
            u[:-2] = rng.normal(scale=scale, size=n - 2)
            u /= np.linalg.norm(u)
            J_val = float(u @ K @ u) + lam * float(np.sum(np.abs(u)))
            r_val = float(np.sum(np.abs(u[:-2])))
            if J_val <= 1.0 + lam and r_val > 0:
                rs.append(r_val)
                diffs.append(J_val - J_min)

    rs = np.array(rs)
    diffs = np.array(diffs)
    r_line = np.linspace(0.0, float(np.max(rs)) * 1.05, 100)
    margin_line = (57.0 / 160.0) * r_line

    ax1.scatter(rs * 1e4, diffs, color="#1f4e78", s=22, alpha=0.80, label=r"Signed perturbations ($N=8$, $\lambda=3.9$)")
    ax1.plot(r_line * 1e4, margin_line, color="#b91c1c", lw=2.2,
             label=r"Theorem 3 lower bound $\frac{57}{160}\,r$")

    ax1.set_xlim(0.0, float(np.max(rs)) * 1.08e4)
    ax1.set_ylim(0.0, float(np.max(diffs)) * 1.12)
    ax1.set_xlabel(r"Discarded tail mass $r \times 10^4$ ($r = \|u_{\leq N-2}\|_1$)", fontsize=10.5)
    ax1.set_ylabel(r"Excess $J_N(u; \lambda) - J_{\min}(\lambda)$", fontsize=10.5)
    ax1.set_title(r"(a) Linear spectral gap against signed tails", fontsize=11, pad=8)
    ax1.grid(True, alpha=0.22, lw=0.6)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#d1d5db", fontsize=8.5)

    # Panel (b): Minimizer profile comparison at N = 8 (lam = 3.90 vs lam = 0.50)
    sites = np.arange(2, N + 1)
    u_39 = np.zeros(n)
    u_39[-1] = 1.0 / np.sqrt(1.0 + t_star**2)
    u_39[-2] = t_star / np.sqrt(1.0 + t_star**2)

    # Normalized 3-site numerical minimizer at N=8, lam=0.50 from results/verify_py.txt
    u_05 = np.array([0.0, 0.0, 0.0, 0.0, 0.101204, 0.427763, 0.898207])
    u_05 = u_05 / np.linalg.norm(u_05)

    w = 0.34
    ax2.bar(sites - w / 2, u_39, width=w, color="#1f4e78", label=r"$\lambda = 3.90$ (two-site $\{7, 8\}$)")
    ax2.bar(sites + w / 2, u_05, width=w, color="#d97706", label=r"$\lambda = 0.50$ (3-site candidate $\{6, 7, 8\}$)")

    ax2.set_xticks(sites)
    ax2.set_xlim(1.3, N + 0.7)
    ax2.set_ylim(0.0, 1.18)
    ax2.set_xlabel(r"Site index $j \in \{2, \dots, 8\}$", fontsize=10.5)
    ax2.set_ylabel(r"Unit-sphere profile $u_j$", fontsize=10.5)
    ax2.set_title(r"(b) Terminal collapse vs sub-threshold activation ($N=8$)", fontsize=11, pad=8)
    ax2.grid(True, axis="y", alpha=0.22, lw=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.95, edgecolor="#d1d5db", fontsize=8.5)

    ax2.annotate(r"All $j \leq 6$ identically $0$ for $\lambda \geq 3.9$",
                 xy=(4.0, 0.02), xytext=(2.0, 0.30),
                 arrowprops=dict(arrowstyle="->", color="#1f4e78", lw=1.0),
                 fontsize=8.5, color="#1f4e78")

    fig.savefig(out_path, dpi=300)
    plt.close(fig)


def main():
    fig_dir = Path(__file__).resolve().parent.parent / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(fig_dir / "fig1_transition_branch.png")
    make_fig2(fig_dir / "fig2_exclusion_mechanism.png")
    print("Generated fig1_transition_branch.png and fig2_exclusion_mechanism.png")


if __name__ == "__main__":
    main()
