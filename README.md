# Gowers $U^3$ Uniformity as Quantum Stabilizer Magic

**Author:** Lluis Eriksson (2026)

This repository contains the complete manuscript, standalone zero-import Lean 4.36.0 formalization, AST-pure zero-float exact-$\mathbb{Q}$ / exact cyclotomic $\mathbb{Z}[\zeta_p]$ verification suite, adversarial `pytest` suite, and 300-DPI figure generator for:

> **Gowers $U^3$ Uniformity as Quantum Stabilizer Magic: The Zauner Stability Parabola, Exact Alltop and $\mathrm{CCZ}$ Phase Saturation, Characteristic-$2$ vs Odd Sidon--Singer Ceilings, and Octahedral Subset Polynomials**

## Main Results
1. **Exact Abelian Gowers $U^3$--Stabilizer Identity & Zauner Stability Parabola:** For every finite abelian group $G$ of order $d \ge 2$ and every pure state $|\psi\rangle \in \mathbb{C}^G$,
   $$2^{-M_2(|\psi\rangle)} = d^4\|\psi\|_{U^3(G)}^8 \ge \frac{2}{d+1} + \frac{d+1}{d-1}\!\left(P(C|\psi\rangle) - \frac{2}{d+1}\right)^2 \quad (\forall\, C \in \mathrm{Cliff}(G)),$$
   strictly sharpening Gowers $U^2 \le U^3$ monotonicity ($2^{-M_2} \ge P^2$) by $\frac{2(1-P)^2}{d-1}$ and recovering Zauner's SIC-POVM ceiling $\frac{2}{d+1}$ at the unique vertex $P^* = \frac{2}{d+1}$.
2. **Exact Flat-Phase & Boolean-Phase Saturation:** Flat-amplitude states obey $\Xi_G \ge \frac{2d-1}{d^2}$ (saturated exactly by Alltop cubic states $\omega^{x^3}/\sqrt{p}$ for all primes $p \ge 5$). Real Boolean phase states $(-1)^{f(x)}/2^{n/2}$ on $\mathbb{F}_2^n$ obey $\Xi_{2^n} \ge \frac{3\cdot 2^n - 2}{2^{2n}}$ (saturated exactly by $|\mathrm{CCZ}\rangle$ at $n=3$ with $\Xi_8 = 11/32$), while even $n$ triggers a strict Walsh integrality obstruction ($\Xi_{16} \ge 19/64 > 23/128$ at $n=4$).
3. **Characteristic-Odd vs Characteristic-$2$ Sidon--Singer Ceilings:** Uniform binary support states $|\Phi_S\rangle$ obey $C_3^{\mathbb{Z}_d}(S) \ge r(3r-2)$ (odd/involution-free, equality iff Sidon) versus $C_3^{\mathbb{F}_2^n}(S) \ge r(7r-6)$ on $n$-qubits (an asymptotic $\log_2(7/3)$ bit penalty). Planar Singer difference sets $\mathrm{PG}(2,q)$ come within $<\log_2(3/2) \approx 0.585$ bits of the universal quantum SIC ceiling using purely $\{0,1\}$ amplitudes.
4. **Exact Octahedral Interval & Complement $U^3$ Polynomials:** $C_3^{\mathbb{Z}_d}(I_r) = \frac{r^2(r^2+2)}{3}$ for $r \le \lfloor(d+1)/2\rfloor$ and $C_3^{\mathbb{Z}_d}(\mathbb{Z}_d \setminus \{0\}) = (d-1)(d^3 - 7d^2 + 21d - 23) + 2\cdot\mathbf{1}_{2\mid d}$ for all $d \ge 3$, resolving flat-spectrum non-divisor magic decay $M_2 \sim \frac{4}{d\ln 2}$.

## Reproduction
```bash
lean -DwarningAsError=true lean/GowersU3StabilizerMagic.lean
python verify_gowers_u3_magic.py
pytest -q tests/test_adversarial.py
python scripts/generate_figures.py
```
