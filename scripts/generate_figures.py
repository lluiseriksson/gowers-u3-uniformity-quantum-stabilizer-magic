#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for Cycle #19:
  Gowers U^3 Uniformity as Quantum Stabilizer Magic.
"""
import itertools
import math
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "mathtext.fontset": "stix",
    "font.family": "STIXGeneral",
    "font.size": 10.5,
    "axes.titlesize": 11.0,
    "axes.labelsize": 10.5,
    "legend.fontsize": 8.6,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.spines.top": False,
    "axes.spines.right": False,
})

OUT_DIR = Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def c3_subset_zd(S, d):
    Sset = set(S)
    tot = 0
    for a in range(d):
        inter = [x for x in S if (x - a) % d in Sset]
        cnt = {}
        for x in inter:
            for y in inter:
                s = (x + y) % d
                cnt[s] = cnt.get(s, 0) + 1
        tot += sum(v * v for v in cnt.values())
    return tot


def make_fig1():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.88, bottom=0.14)

    # Panel (a): Zauner Stability Parabola vs Gowers U^2 <= U^3 at d = 8
    d = 8
    P = np.linspace(1.0 / d, 1.0, 400)
    xi_parab = ((d + 1) * P**2 - 4 * P + 2) / (d - 1)
    xi_u2 = P**2
    xi_sic = np.full_like(P, 2.0 / (d + 1))

    ax1.fill_between(P, xi_u2, xi_parab, color="#3b82f6", alpha=0.16,
                     label=r"Strict sharpening $\frac{2(1-P)^2}{d-1}$")
    ax1.plot(P, xi_parab, color="#1d4ed8", lw=2.3,
             label=r"Zauner parabola $\frac{2}{d+1}+\frac{d+1}{d-1}(P-\frac{2}{d+1})^2$")
    ax1.plot(P, xi_u2, color="#64748b", lw=1.7, ls="--",
             label=r"Gowers $U^2 \leq U^3$ bound ($\Xi \geq P^2$)")
    ax1.axhline(2.0 / (d + 1), color="#dc2626", lw=1.3, ls=":",
                label=r"Zauner SIC floor $\Xi_{\mathrm{SIC}} = 2/9$")

    # Key points at d = 8
    ax1.scatter([2.0 / 9.0], [2.0 / 9.0], s=68, color="#dc2626", zorder=6)
    ax1.annotate("Hoggar SIC $(2/9, 2/9)$", xy=(2.0 / 9.0, 2.0 / 9.0),
                 xytext=(0.48, 0.09), fontsize=8.6, color="#991b1b",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=1.0))

    ax1.scatter([1.0 / 8.0], [15.0 / 64.0], s=62, color="#0f766e", marker="D", zorder=6)
    ax1.annotate("Flat-phase $(1/8, 15/64)$", xy=(1.0 / 8.0, 15.0 / 64.0),
                 xytext=(0.29, 0.42), fontsize=8.6, color="#115e59",
                 arrowprops=dict(arrowstyle="->", color="#115e59", lw=1.0))

    ax1.scatter([1.0 / 8.0], [11.0 / 32.0], s=68, color="#9333ea", marker="s", zorder=6)
    ax1.annotate(r"$\mathrm{CCZ}$ ($11/32$)", xy=(1.0 / 8.0, 11.0 / 32.0),
                 xytext=(0.25, 0.60), fontsize=8.6, color="#6b21a8",
                 arrowprops=dict(arrowstyle="->", color="#6b21a8", lw=1.0))

    ax1.scatter([1.0], [1.0], s=62, color="#111827", zorder=6)
    ax1.annotate("Stabilizer\n$(1, 1)$", xy=(1.0, 1.0), xytext=(0.76, 0.87),
                 fontsize=8.6, color="#111827",
                 arrowprops=dict(arrowstyle="->", color="#111827", lw=1.0))

    ax1.set_xlim(0.08, 1.04)
    ax1.set_ylim(0.0, 1.06)
    ax1.set_xlabel(r"Computational $\ell^4$ purity $P(|\psi\rangle) = 2^{-H_2(|\psi\rangle)}$")
    ax1.set_ylabel(r"Inverse magic $\Xi_8(|\psi\rangle) = 8^4\|\psi\|_{U^3}^8$")
    ax1.set_title(r"(a) Zauner Stability Parabola ($d = 8$)")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.grid(alpha=0.22)

    # Panel (b): Magic ceilings vs dimension d (log scale): SIC, Alltop flat-phase, Boolean barrier, n=4 Walsh
    ds = np.linspace(3, 64, 300)
    m_sic = np.log2((ds + 1) / 2.0)
    m_flat = np.log2(ds**2 / (2 * ds - 1))
    m_bool = np.log2(ds**2 / (3 * ds - 2))

    ax2.plot(ds, m_sic, color="#dc2626", lw=2.0, ls=":", label=r"Zauner SIC ceiling $\log_2\frac{d+1}{2}$")
    ax2.plot(ds, m_flat, color="#0f766e", lw=2.1, label=r"Flat-phase barrier $\log_2\frac{d^2}{2d-1}$")
    ax2.plot(ds, m_bool, color="#9333ea", lw=2.1, ls="--", label=r"Boolean barrier $\log_2\frac{d^2}{3d-2}$")

    primes = np.array([5, 7, 11, 13, 19, 29, 43, 61])
    ax2.scatter(primes, np.log2(primes**2 / (2 * primes - 1)), color="#0f766e", s=34, zorder=6,
                label=r"Alltop cubics $\omega^{x^3}$ ($p \geq 5$)")
    ax2.scatter([8], [math.log2(32 / 11)], color="#9333ea", marker="s", s=58, zorder=7,
                label=r"$\mathrm{CCZ}$ ($n=3$, exact $11/32$)")
    ax2.scatter([16], [math.log2(64 / 19)], color="#ea580c", marker="^", s=64, zorder=7,
                label=r"$n=4$ per-shift Walsh floor $\log_2(64/19)$")
    ax2.scatter([16, 32, 64], [math.log2(32 / 11), math.log2(128 / 23), math.log2(4096 / 379)],
                color="#475569", marker="x", s=46, lw=1.6, zorder=7,
                label=r"$\mathrm{Tr}(x^{-1})$ ($n=4$ exact global max $\log_2(32/11)$)")

    ax2.set_xscale("log", base=2)
    ax2.set_xticks([4, 8, 16, 32, 64])
    ax2.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax2.set_xlim(3.5, 72)
    ax2.set_ylim(0.5, 5.5)
    ax2.set_xlabel(r"Hilbert-space dimension $d$")
    ax2.set_ylabel(r"Stabilizer $2$-Rényi magic $M_2$ (bits)")
    ax2.set_title(r"(b) Phase-State Magic Hierarchy & Exact Saturators")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.8)
    ax2.grid(alpha=0.22, which="both")

    fig.savefig(OUT_DIR / "fig1_zauner_parabola_and_phase_barriers.png")
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.88, bottom=0.14)

    # Panel (a): Sidon odd vs char-2 vs Interval octahedral magic vs support size r
    rs = np.arange(2, 21)
    m_sidon_odd = np.log2(rs**3 / (3 * rs - 2))
    m_sidon_f2 = np.log2(rs**3 / (7 * rs - 6))
    m_interval = np.log2(3 * rs**2 / (rs**2 + 2))

    ax1.fill_between(rs, m_sidon_f2, m_sidon_odd, color="#f59e0b", alpha=0.16,
                     label=r"Char-$2$ penalty $\to \log_2(7/3) \approx 1.222$ bits")
    ax1.plot(rs, m_sidon_odd, color="#1d4ed8", lw=2.2, marker="o", ms=3.5,
             label=r"Odd Sidon ceiling $\log_2\frac{r^3}{3r-2}$")
    ax1.plot(rs, m_sidon_f2, color="#d97706", lw=2.2, marker="s", ms=3.5,
             label=r"$\mathbb{F}_2^n$ Sidon ceiling $\log_2\frac{r^3}{7r-6}$")
    ax1.plot(rs, m_interval, color="#0f766e", lw=2.1, ls="--",
             label=r"Interval $I_r$: $\log_2\frac{3r^2}{r^2+2} < \log_2 3$")
    ax1.axhline(math.log2(3), color="#0f766e", lw=1.1, ls=":", alpha=0.8)
    ax1.text(13.6, math.log2(3) + 0.14, r"$\log_2 3 \approx 1.585$", color="#0f766e", fontsize=8.8)

    # Highlight exact F_2^4 r=6 BCH Sidon point (C_3=216, M_2 = log2(6))
    ax1.scatter([6], [math.log2(6)], s=72, color="#b45309", edgecolor="black", lw=0.8, zorder=7)
    ax1.annotate(r"$\mathbb{F}_2^4$ Sidon ($r=6$)" + "\n" + r"$M_2 = \log_2 6$",
                 xy=(6, math.log2(6)), xytext=(8.2, 2.05), fontsize=8.5, color="#92400e",
                 arrowprops=dict(arrowstyle="->", color="#92400e", lw=1.0))

    ax1.set_xlim(1.6, 20.5)
    ax1.set_ylim(-0.1, 7.6)
    ax1.set_xlabel(r"Support cardinality $r = |S|$")
    ax1.set_ylabel(r"Subset magic $M_2(|\Phi_S\rangle)$ (bits)")
    ax1.set_title(r"(a) Characteristic-Odd vs $\mathbb{F}_2^n$ Sidon Ceilings")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.1)
    ax1.grid(alpha=0.22)

    # Panel (b): Planar Singer difference sets PG(2, q) vs Zauner SIC ceiling
    qs = np.array([2, 3, 4, 5, 7, 8, 9, 11, 13, 16])
    ds = qs**2 + qs + 1
    rs_s = qs + 1
    m_singer = np.log2(rs_s**3 / (3 * rs_s - 2))
    m_sic_s = np.log2((ds + 1) / 2.0)
    gap = m_sic_s - m_singer

    ax2.plot(ds, m_sic_s, color="#dc2626", lw=2.0, ls=":", label=r"Zauner SIC ceiling $M_2^{\mathrm{SIC}}(d)$")
    ax2.plot(ds, m_singer, color="#1d4ed8", lw=2.2, marker="o", ms=4.8,
             label=r"Planar Singer $\{0,1\}$-states $\mathrm{PG}(2,q)$")

    # Inset showing the gap converging below log2(3/2)
    ax_in = ax2.inset_axes([0.52, 0.12, 0.45, 0.39], facecolor="white")
    ax_in.plot(qs, gap, color="#1d4ed8", lw=1.8, marker="o", ms=3.5)
    ax_in.axhline(math.log2(1.5), color="#dc2626", lw=1.2, ls="--")
    ax_in.text(2.4, math.log2(1.5) + 0.03, r"$\log_2(3/2) \approx 0.585$", color="#dc2626", fontsize=7.5)
    ax_in.set_xlim(1.3, 17)
    ax_in.set_ylim(0.0, 0.70)
    ax_in.set_xlabel(r"$q$", fontsize=8.0, labelpad=1)
    ax_in.set_ylabel(r"SIC gap (bits)", fontsize=8.0, labelpad=1)
    ax_in.tick_params(labelsize=7.4)
    ax_in.grid(alpha=0.22)

    ax2.set_xscale("log")
    ax2.set_xlim(5.5, 340)
    ax2.set_ylim(1.2, 7.6)
    ax2.set_xlabel(r"Dimension $d = q^2 + q + 1$")
    ax2.set_ylabel(r"Stabilizer $2$-Rényi magic $M_2$ (bits)")
    ax2.set_title(r"(b) Binary $\{0,1\}$ Singer States Near Zauner Ceiling")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.2)
    ax2.grid(alpha=0.22, which="both")

    fig.savefig(OUT_DIR / "fig2_sidon_singer_magic_ceilings.png")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.35))
    fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.88, bottom=0.14)

    # Panel (a): Exhaustive subset magic spectrum in Z_11 (r = 2..10)
    p = 11
    rs = list(range(2, p))
    min_ms, max_ms, int_ms = [], [], []
    all_r, all_m = [], []
    for r in rs:
        vals = set()
        for rest in itertools.combinations(range(1, p), r - 1):
            S = (0,) + rest
            c3 = c3_subset_zd(S, p)
            m2 = math.log2((r**4) / c3)
            vals.add(round(m2, 6))
        sv = sorted(vals)
        min_ms.append(sv[0])
        max_ms.append(sv[-1])
        int_c3 = c3_subset_zd(list(range(r)), p)
        int_ms.append(math.log2((r**4) / int_c3))
        for v in sv:
            all_r.append(r)
            all_m.append(v)

    ax1.scatter(all_r, all_m, color="#94a3b8", s=16, alpha=0.65, label=r"All distinct $M_2(|\Phi_S\rangle)$ in $\mathbb{Z}_{11}$")
    ax1.plot(rs, max_ms, color="#1d4ed8", lw=2.0, marker="o", ms=4.5, label=r"Maximum subset magic")
    ax1.plot(rs, int_ms, color="#0f766e", lw=2.2, marker="D", ms=5.0, label=r"Interval $I_r$ (exact global minimum)")
    ax1.axhline(math.log2(3), color="#0f766e", lw=1.1, ls=":", alpha=0.8)
    ax1.text(8.45, math.log2(3) + 0.07, r"$\log_2 3$", color="#0f766e", fontsize=8.8)

    ax1.set_xticks(rs)
    ax1.set_xlim(1.5, 10.5)
    ax1.set_ylim(0.3, 2.85)
    ax1.set_xlabel(r"Support size $r = |S|$ in $\mathbb{Z}_{11}$")
    ax1.set_ylabel(r"Subset magic $M_2(|\Phi_S\rangle)$ (bits)")
    ax1.set_title(r"(a) Exhaustive Subset Magic Spectrum in $\mathbb{Z}_{11}$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.1)
    ax1.grid(alpha=0.22)

    # Panel (b): Exact complement magic M_2(Z_d \ {0}) vs asymptotic 4/(d ln 2) for d = 3..20
    ds = np.arange(3, 21)
    c3_comp = np.array([(d - 1) * (d**3 - 7 * d**2 + 21 * d - 23) + (2 if d % 2 == 0 else 0) for d in ds], dtype=float)
    m_comp = np.log2(((ds - 1.0)**4) / c3_comp)
    asymp = 4.0 / (ds * math.log(2))

    odd_mask = (ds % 2 == 1)
    even_mask = (ds % 2 == 0)
    ax2.plot(ds, asymp, color="#dc2626", lw=1.8, ls="--", label=r"Asymptotic $\frac{4}{d\ln 2}$")
    ax2.plot(ds, m_comp, color="#334155", lw=1.4, alpha=0.7)
    ax2.scatter(ds[odd_mask], m_comp[odd_mask], color="#1d4ed8", s=44, zorder=6, label=r"Odd $d$ (no involution jump)")
    ax2.scatter(ds[even_mask], m_comp[even_mask], color="#ea580c", marker="s", s=42, zorder=6, label=r"Even $d$ ($+2$ involution jump)")

    ax2.annotate(r"$d=3, 5$: exact $1$ bit", xy=(5, 1.0), xytext=(8.0, 1.15),
                 fontsize=8.6, color="#1e3a8a",
                 arrowprops=dict(arrowstyle="->", color="#1e3a8a", lw=1.0))
    ax2.annotate(r"$d=4$: $\log_2(81/41)$", xy=(4, math.log2(81 / 41)), xytext=(2.8, 0.56),
                 fontsize=8.4, color="#9a3412",
                 arrowprops=dict(arrowstyle="->", color="#9a3412", lw=1.0))

    ax2.set_xlim(2.4, 20.6)
    ax2.set_ylim(0.15, 2.05)
    ax2.set_xlabel(r"Dimension $d$ (complement support $r = d - 1$)")
    ax2.set_ylabel(r"Complement magic $M_2(|\Phi_{\mathbb{Z}_d \setminus \{0\}}\rangle)$ (bits)")
    ax2.set_title(r"(b) Exact Complement $U^3$ Decay & Parity Jump")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.1)
    ax2.grid(alpha=0.22)

    fig.savefig(OUT_DIR / "fig3_octahedral_extremality_and_complement_decay.png")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("C19_FIGURES_GENERATED_OK")
