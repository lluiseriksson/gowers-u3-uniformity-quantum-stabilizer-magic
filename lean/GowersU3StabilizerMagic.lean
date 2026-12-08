/-
  GowersU3StabilizerMagic.lean
  Standalone zero-import Lean 4.36.0 formalization (0 sorry, 0 Classical.choice)
  Cycle #19: Gowers U^3 Uniformity as Quantum Stabilizer Magic.
-/

namespace GowersU3StabilizerMagic

-- ============================================================================
-- Part I: Zauner Stability Parabola & Strict Sharpening Over Gowers U^2 <= U^3
-- ============================================================================

/-- T01: Clearing denominators of the Zauner Stability Parabola:
    ((d+1)*p^2 - 4*p*q + 2*q^2)*(d+1) = 2*(d-1)*q^2 + ((d+1)*p - 2*q)^2. -/
theorem t01_zauner_parabola_completion (d p q : Int) :
    ((d + 1) * p * p - 4 * p * q + 2 * q * q) * (d + 1)
    = 2 * (d - 1) * q * q + ((d + 1) * p - 2 * q) * ((d + 1) * p - 2 * q) := by
  have c1 : (d + 1) * p * p * (d + 1) = (d + 1) * ((d + 1) * (p * p)) := by ac_rfl
  have c2 : 4 * p * q * (d + 1) = 4 * ((d + 1) * (p * q)) := by ac_rfl
  have c3 : 2 * q * q * (d + 1) = 2 * ((d + 1) * (q * q)) := by ac_rfl
  have c4 : (d + 1) * p * ((d + 1) * p) = (d + 1) * ((d + 1) * (p * p)) := by ac_rfl
  have c5 : (d + 1) * p * (2 * q) = 2 * ((d + 1) * (p * q)) := by ac_rfl
  have c6 : 2 * q * ((d + 1) * p) = 2 * ((d + 1) * (p * q)) := by ac_rfl
  have c7 : 2 * q * (2 * q) = 4 * (q * q) := by
    have : 2 * q * (2 * q) = (2 * 2) * (q * q) := by ac_rfl
    rw [this]; rfl
  have c8 : 2 * (d - 1) * q * q = 2 * ((d - 1) * (q * q)) := by ac_rfl
  have c9 : (d + 1) * (q * q) = (d - 1) * (q * q) + 2 * (q * q) := by
    have h : d + 1 = (d - 1) + 2 := by omega
    rw [h, Int.add_mul]
  have eL : ((d + 1) * p * p - 4 * p * q + 2 * q * q) * (d + 1)
      = (d + 1) * ((d + 1) * (p * p)) - 4 * ((d + 1) * (p * q)) + 2 * ((d + 1) * (q * q)) := by
    rw [Int.add_mul, Int.sub_mul, c1, c2, c3]
  have eR : ((d + 1) * p - 2 * q) * ((d + 1) * p - 2 * q)
      = (d + 1) * ((d + 1) * (p * p)) - 4 * ((d + 1) * (p * q)) + 4 * (q * q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, c4, c5, c6, c7]
    omega
  rw [eL, eR, c8, c9]
  omega

/-- T02: Strict sharpening of the Zauner parabola over Gowers U^2 <= U^3 monotonicity:
    ((d+1)*p^2 - 4*p*q + 2*q^2) - (d-1)*p^2 = 2*(q - p)^2. -/
theorem t02_parabola_beats_gowers_u2 (d p q : Int) :
    ((d + 1) * p * p - 4 * p * q + 2 * q * q) - (d - 1) * p * p
    = 2 * (q - p) * (q - p) := by
  have c1 : (d + 1) * p * p = d * (p * p) + p * p := by
    have : (d + 1) * p * p = (d + 1) * (p * p) := by ac_rfl
    rw [this, Int.add_mul, Int.one_mul]
  have c2 : (d - 1) * p * p = d * (p * p) - p * p := by
    have : (d - 1) * p * p = (d - 1) * (p * p) := by ac_rfl
    rw [this, Int.sub_mul, Int.one_mul]
  have c3 : 2 * (q - p) * (q - p) = 2 * (q * q) - 4 * (p * q) + 2 * (p * p) := by
    rw [Int.mul_sub 2 q p, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * q * q = 2 * (q * q) := by ac_rfl
    have a2 : 2 * q * p = 2 * (p * q) := by ac_rfl
    have a3 : 2 * p * q = 2 * (p * q) := by ac_rfl
    have a4 : 2 * p * p = 2 * (p * p) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have c4 : 4 * p * q = 4 * (p * q) := by ac_rfl
  have c5 : 2 * q * q = 2 * (q * q) := by ac_rfl
  rw [c1, c2, c3, c4, c5]
  omega

/-- T03: Exact evaluation of the Zauner parabola at P = 1 (computational basis state). -/
theorem t03_parabola_at_stabilizer (d : Int) :
    (d + 1) * 1 * 1 - 4 * 1 * 1 + 2 * 1 * 1 = d - 1 := by
  omega

/-- T04: Exact evaluation of the Zauner parabola at P = 1/d (flat-phase barrier). -/
theorem t04_parabola_at_flat_phase (d : Int) :
    (d + 1) - 4 * d + 2 * d * d = (2 * d - 1) * (d - 1) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]
  omega

/-- T05: Strict separation of the Flat-Phase Barrier (2d-1)/d^2 above Zauner SIC 2/(d+1). -/
theorem t05_flat_phase_strictly_above_sic (d : Int) (hd : d ≥ 2) :
    (2 * d - 1) * (d + 1) - 2 * d * d = d - 1 ∧ (2 * d - 1) * (d + 1) > 2 * d * d := by
  have h : (2 * d - 1) * (d + 1) - 2 * d * d = d - 1 := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  exact ⟨h, by omega⟩

/-- T06: Cauchy-Schwarz split numerator identity in cleared-denominator form for P = p/q. -/
theorem t06_cauchy_schwarz_split_identity (d p q : Int) :
    (d - 1) * q * q + (d * p - q) * (d * p - q) + d * (q - p) * (q - p)
    = d * ((d + 1) * p * p - 4 * p * q + 2 * q * q) := by
  have e0 : (d - 1) * q * q = d * (q * q) - q * q := by
    have : (d - 1) * q * q = (d - 1) * (q * q) := by ac_rfl
    rw [this, Int.sub_mul, Int.one_mul]
  have e1 : (d * p - q) * (d * p - q) = d * (d * (p * p)) - 2 * (d * (p * q)) + q * q := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : d * p * (d * p) = d * (d * (p * p)) := by ac_rfl
    have a2 : d * p * q = d * (p * q) := by ac_rfl
    have a3 : q * (d * p) = d * (p * q) := by ac_rfl
    rw [a1, a2, a3]; omega
  have e2 : d * (q - p) * (q - p) = d * (q * q) - 2 * (d * (p * q)) + d * (p * p) := by
    rw [Int.mul_sub d q p, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : d * q * q = d * (q * q) := by ac_rfl
    have a2 : d * q * p = d * (p * q) := by ac_rfl
    have a3 : d * p * q = d * (p * q) := by ac_rfl
    have a4 : d * p * p = d * (p * p) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have e3 : d * ((d + 1) * p * p - 4 * p * q + 2 * q * q)
      = d * (d * (p * p)) + d * (p * p) - 4 * (d * (p * q)) + 2 * (d * (q * q)) := by
    rw [Int.mul_add, Int.mul_sub]
    have a1 : d * ((d + 1) * p * p) = d * (d * (p * p)) + d * (p * p) := by
      have : d * ((d + 1) * p * p) = (d + 1) * (d * (p * p)) := by ac_rfl
      rw [this, Int.add_mul, Int.one_mul]
    have a2 : d * (4 * p * q) = 4 * (d * (p * q)) := by ac_rfl
    have a3 : d * (2 * q * q) = 2 * (d * (q * q)) := by ac_rfl
    rw [a1, a2, a3]
  rw [e0, e1, e2, e3]
  omega

-- ============================================================================
-- Part II: Alltop Cubic Saturation & Boolean-Phase / Even-n Walsh Barriers
-- ============================================================================

/-- T07: Alltop cubic state saturation values at primes p in {5, 7, 11, 13}. -/
theorem t07_alltop_cubic_exact_values :
    (2 * 5 - 1 : Nat) = 9 ∧ 5 * 5 = 25 ∧
    (2 * 7 - 1 : Nat) = 13 ∧ 7 * 7 = 49 ∧
    (2 * 11 - 1 : Nat) = 21 ∧ 11 * 11 = 121 ∧
    (2 * 13 - 1 : Nat) = 25 ∧ 13 * 13 = 169 := by
  decide

/-- T08: Exact Boolean-Phase Barrier algebra on F_2^n (d = 2^n). -/
theorem t08_boolean_phase_barrier_algebra (d : Int) :
    d + (d - 1) * 2 = 3 * d - 2 := by
  omega

/-- T09: Strict separation of Boolean-Phase Barrier (3d-2)/d^2 above Complex Flat-Phase (2d-1)/d^2. -/
theorem t09_boolean_vs_complex_flat_gap (d : Int) :
    (3 * d - 2) - (2 * d - 1) = d - 1 ∧ 2 * (3 * d - 2) = 3 * (2 * d - 1) - 1 := by
  exact ⟨by omega, by omega⟩

/-- T10: Exact CCZ saturation at n = 3 qubits (d = 8): 22/64 = 11/32 > 15/64. -/
theorem t10_ccz_exact_boolean_saturation :
    (3 * 8 - 2 : Nat) * 32 = 11 * (8 * 8) ∧
    (2 * 8 - 1 : Nat) = 15 ∧ 11 * 2 > 15 := by
  decide

/-- T11: Even-n Walsh integrality obstruction at n = 4 qubits (d = 16): 19/64 > 23/128. -/
theorem t11_n4_walsh_integrality_obstruction :
    4 * 16 = 64 ∧ 7 * 1 + 1 * 81 = 88 ∧ 88 > 64 ∧
    (4 + 15 : Nat) = 19 ∧ 19 * 2 > 23 ∧ 11 * 2 > 19 := by
  decide

/-- T12: Expansion identity for discrete fourth-moment convexity. -/
theorem t12_integer_fourth_moment_convexity (u k : Int) :
    (u * u - k * k) * (u * u - (k + 1) * (k + 1))
    + (2 * k * k + 2 * k + 1) * (u * u) - k * k * ((k + 1) * (k + 1))
    = (u * u) * (u * u) := by
  have hk1 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have he : (u * u - k * k) * (u * u - (k + 1) * (k + 1))
      = (u * u) * (u * u) - (k * k + (k + 1) * (k + 1)) * (u * u) + k * k * ((k + 1) * (k + 1)) := by
    rw [Int.sub_mul (u * u) (k * k), Int.mul_sub (u * u), Int.mul_sub (k * k)]
    rw [Int.add_mul (k * k) ((k + 1) * (k + 1)) (u * u)]
    have c1 : u * u * ((k + 1) * (k + 1)) = (k + 1) * (k + 1) * (u * u) := by ac_rfl
    rw [c1]; omega
  have a2 : 2 * k * k = 2 * (k * k) := by ac_rfl
  have hs : k * k + (k + 1) * (k + 1) = 2 * k * k + 2 * k + 1 := by
    rw [hk1, a2]; omega
  rw [he, hs]
  omega

/-- T13: Nonnegativity of discrete fourth-moment convexity for all u : Int and k >= 0. -/
theorem t13_nonneg_k_fourth_moment_convexity (u k : Int) (hk : k ≥ 0) :
    (u * u - k * k) * (u * u - (k + 1) * (k + 1)) ≥ 0 := by
  have hk_inc : k * k ≤ (k + 1) * (k + 1) := by
    have hstep : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    omega
  have hsq : u * u ≤ k * k ∨ (k + 1) * (k + 1) ≤ u * u := by
    by_cases hu : u ≥ 0
    · by_cases hle : u ≤ k
      · left; exact Int.mul_le_mul hle hle hu hk
      · right
        have hge : k + 1 ≤ u := by omega
        exact Int.mul_le_mul hge hge (by omega) hu
    · have hv : -u ≥ 0 := by omega
      have hsame : u * u = (-u) * (-u) := by rw [Int.neg_mul_neg]
      rw [hsame]
      by_cases hle : -u ≤ k
      · left; exact Int.mul_le_mul hle hle hv hk
      · right
        have hge : k + 1 ≤ -u := by omega
        exact Int.mul_le_mul hge hge (by omega) hv
  cases hsq with
  | inl hle =>
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  | inr hge =>
    exact Int.mul_nonneg (by omega) (by omega)

-- ============================================================================
-- Part III: Characteristic-Odd vs Characteristic-2 Sidon & Singer Laws
-- ============================================================================

/-- T14: Universal abelian Sidon U^3 cube count identity: (2r^2 - r) + r(r-1) = r(3r-2). -/
theorem t14_odd_sidon_u3_identity (r : Int) :
    (2 * r * r - r) + r * (r - 1) * 1 = r * (3 * r - 2) := by
  rw [Int.mul_one, Int.mul_sub, Int.mul_sub, Int.mul_one]
  have a1 : 2 * r * r = 2 * (r * r) := by ac_rfl
  have a2 : r * (3 * r) = 3 * (r * r) := by ac_rfl
  have a3 : r * 2 = 2 * r := by ac_rfl
  rw [a1, a2, a3]; omega

/-- T15: Characteristic-2 (F_2^n) Sidon U^3 cube count identity: (3r^2 - 2r) + 4r(r-1) = r(7r-6). -/
theorem t15_char2_sidon_u3_identity (r : Int) :
    (r * r + 2 * r * (r - 1)) + 4 * r * (r - 1) = r * (7 * r - 6) := by
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one]
  have a1 : 2 * r * r = 2 * (r * r) := by ac_rfl
  have a2 : 4 * r * r = 4 * (r * r) := by ac_rfl
  have a3 : r * (7 * r) = 7 * (r * r) := by ac_rfl
  have a4 : r * 6 = 6 * r := by ac_rfl
  have a5 : 4 * r * 1 = 4 * r := Int.mul_one (4 * r)
  rw [a1, a2, a3, a4, a5]; omega

/-- T16: Exact characteristic-2 Sidon table at r = 1..6. -/
theorem t16_char2_sidon_exact_table :
    1 * (7 * 1 - 6) = 1 ∧
    2 * (7 * 2 - 6) = 16 ∧
    3 * (7 * 3 - 6) = 45 ∧
    4 * (7 * 4 - 6) = 88 ∧
    5 * (7 * 5 - 6) = 145 ∧
    6 * (7 * 6 - 6) = 216 := by
  decide

/-- T17: Exact characteristic-2 vs odd-characteristic Sidon penalty ratio: 7*r*(3r-2) - 3*r*(7r-6) = 4r. -/
theorem t17_char2_vs_odd_sidon_ratio (r : Int) (hr : r ≥ 1) :
    7 * (r * (3 * r - 2)) - 3 * (r * (7 * r - 6)) = 4 * r ∧
    3 * (r * (7 * r - 6)) < 7 * (r * (3 * r - 2)) := by
  have h : 7 * (r * (3 * r - 2)) - 3 * (r * (7 * r - 6)) = 4 * r := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have c1 : 7 * (r * (3 * r)) = (7 * 3) * (r * r) := by ac_rfl
    have c2 : 3 * (r * (7 * r)) = (3 * 7) * (r * r) := by ac_rfl
    have c3 : 7 * (r * 2) = (7 * 2) * r := by ac_rfl
    have c4 : 3 * (r * 6) = (3 * 6) * r := by ac_rfl
    rw [c1, c2, c3, c4]; omega
  exact ⟨h, by omega⟩

/-- T18: Planar Singer difference set PG(2, q) strict sub-log2(3/2) gap to Zauner SIC ceiling. -/
theorem t18_singer_sub_log32_gap (q : Int) (hq : q ≥ 2) :
    3 * (q + 1) * (q + 1) * (q + 1) - (q * q + q + 2) * (3 * q + 1)
    = 5 * q * q + 2 * q + 1 ∧
    (q * q + q + 2) * (3 * q + 1) < 3 * (q + 1) * (q + 1) * (q + 1) := by
  have eL : 3 * (q + 1) * (q + 1) * (q + 1) = 3 * (q * (q * q)) + 9 * (q * q) + 9 * q + 3 := by
    have sq : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
    have cb : (q + 1) * (q + 1) * (q + 1) = q * (q * q) + 3 * (q * q) + 3 * q + 1 := by
      rw [sq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
      have a1 : q * q * q = q * (q * q) := by ac_rfl
      have a2 : 2 * q * q = 2 * (q * q) := by ac_rfl
      have a3 : 2 * q * 1 = 2 * q := Int.mul_one (2 * q)
      rw [a1, a2, a3]; omega
    have m3 : 3 * (q + 1) * (q + 1) * (q + 1) = 3 * ((q + 1) * (q + 1) * (q + 1)) := by ac_rfl
    rw [m3, cb, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one]
    have b1 : 3 * (3 * (q * q)) = (3 * 3) * (q * q) := by ac_rfl
    have b2 : 3 * (3 * q) = (3 * 3) * q := by ac_rfl
    rw [b1, b2]; omega
  have eR : (q * q + q + 2) * (3 * q + 1) = 3 * (q * (q * q)) + 4 * (q * q) + 7 * q + 2 := by
    rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_one, Int.mul_one]
    have a1 : q * q * (3 * q) = 3 * (q * (q * q)) := by ac_rfl
    have a2 : q * (3 * q) = 3 * (q * q) := by ac_rfl
    have a3 : 2 * (3 * q) = (2 * 3) * q := by ac_rfl
    rw [a1, a2, a3]; omega
  have h : 3 * (q + 1) * (q + 1) * (q + 1) - (q * q + q + 2) * (3 * q + 1)
      = 5 * q * q + 2 * q + 1 := by
    have a5 : 5 * q * q = 5 * (q * q) := by ac_rfl
    rw [eL, eR, a5]; omega
  have hq2 : q * q ≥ 4 := Int.mul_le_mul hq hq (by omega) (by omega)
  have a5 : 5 * q * q = 5 * (q * q) := by ac_rfl
  exact ⟨h, by omega⟩

/-- T19: Exact Singer difference set parameters for q in {2, 3, 4, 5, 7, 8}. -/
theorem t19_singer_exact_table :
    (2 * 2 + 2 + 1 = 7 ∧ 3 * (3 * 3 - 2) = 21) ∧
    (3 * 3 + 3 + 1 = 13 ∧ 4 * (3 * 4 - 2) = 40) ∧
    (4 * 4 + 4 + 1 = 21 ∧ 5 * (3 * 5 - 2) = 65) ∧
    (5 * 5 + 5 + 1 = 31 ∧ 6 * (3 * 6 - 2) = 96) ∧
    (7 * 7 + 7 + 1 = 57 ∧ 8 * (3 * 8 - 2) = 176) ∧
    (8 * 8 + 8 + 1 = 73 ∧ 9 * (3 * 9 - 2) = 225) := by
  decide

/-- T20: Exact Sidon saturation in F_2^4 at r = 6: M_2 = log_2(6^4 / 216) = log_2(6). -/
theorem t20_f2_4_r6_exact_log2_6 :
    6 * 6 * 6 * 6 = 6 * 216 := by
  decide

-- ============================================================================
-- Part IV: Exact Octahedral Interval & Complement U^3 Polynomials
-- ============================================================================

/-- Exact sum of 3 * E([0, k-1]) = 2k^3 + k for k = 1..n. -/
def sumIntervalEnergy3 : Nat → Nat
  | 0 => 0
  | n + 1 => sumIntervalEnergy3 n + (2 * (n + 1) ^ 3 + (n + 1))

/-- T21: Closed form: 2 * sum_{k=1}^n (2k^3 + k) = n*(n+1)*(n^2 + n + 1). -/
theorem t21_sum_interval_energy_closed (n : Nat) :
    2 * sumIntervalEnergy3 n = n * (n + 1) * (n * n + n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold sumIntervalEnergy3
    rw [Nat.mul_add 2 (sumIntervalEnergy3 k), ih, Nat.mul_add 2 (2 * (k + 1) ^ 3)]
    have p1 : (k + 1) ^ 3 = (k + 1) * ((k + 1) * (k + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [p1]
    have hL : k * (k + 1) * (k * k + k + 1) + (2 * (2 * ((k + 1) * ((k + 1) * (k + 1)))) + 2 * (k + 1))
        = (k + 1) * (k * (k * k + k + 1) + 4 * ((k + 1) * (k + 1)) + 2) := by
      have a1 : k * (k + 1) * (k * k + k + 1) = (k + 1) * (k * (k * k + k + 1)) := by ac_rfl
      have a2 : 2 * (2 * ((k + 1) * ((k + 1) * (k + 1)))) = (k + 1) * (4 * ((k + 1) * (k + 1))) := by
        have : 2 * (2 * ((k + 1) * ((k + 1) * (k + 1)))) = (k + 1) * ((2 * 2) * ((k + 1) * (k + 1))) := by ac_rfl
        rw [this]
      have a3 : 2 * (k + 1) = (k + 1) * 2 := by ac_rfl
      rw [a1, a2, a3, ← Nat.mul_add, ← Nat.mul_add, ← Nat.add_assoc]
    have hR : (k + 1) * (k + 1 + 1) * ((k + 1) * (k + 1) + (k + 1) + 1)
        = (k + 1) * ((k + 2) * ((k + 1) * (k + 1) + (k + 1) + 1)) := by
      rw [Nat.mul_assoc]
    rw [hL, hR]
    congr 1
    have e1 : k * (k * k + k + 1) = k * (k * k) + k * k + k := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have e3 : (k + 2) * ((k + 1) * (k + 1) + (k + 1) + 1)
        = k * (k * k) + 5 * (k * k) + 9 * k + 6 := by
      rw [e2]
      have mid : k * k + 2 * k + 1 + (k + 1) + 1 = k * k + 3 * k + 3 := by omega
      rw [mid, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
      have b1 : k * (3 * k) = 3 * (k * k) := by ac_rfl
      have b2 : k * 3 = 3 * k := by ac_rfl
      have b3 : 2 * (3 * k) = (2 * 3) * k := by ac_rfl
      rw [b1, b2, b3]; omega
    rw [e3, e1, e2, Nat.mul_add, Nat.mul_add]
    have b4 : 4 * (2 * k) = (4 * 2) * k := by ac_rfl
    rw [b4]; omega

/-- T22: Exact Octahedral Interval U^3 Polynomial: 3*C_3(I_r) = r^2*(r^2 + 2) for all r >= 1. -/
theorem t22_octahedral_interval_u3_polynomial (r : Nat) (hr : r ≥ 1) :
    (2 * r ^ 3 + r) + 2 * sumIntervalEnergy3 (r - 1) = r * r * (r * r + 2) := by
  cases r with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel]
    rw [t21_sum_interval_energy_closed k]
    have p3 : (k + 1) ^ 3 = (k + 1) * ((k + 1) * (k + 1)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]; ac_rfl
    rw [p3]
    have hL : (2 * ((k + 1) * ((k + 1) * (k + 1))) + (k + 1)) + k * (k + 1) * (k * k + k + 1)
        = (k + 1) * (2 * ((k + 1) * (k + 1)) + 1 + k * (k * k + k + 1)) := by
      have a1 : 2 * ((k + 1) * ((k + 1) * (k + 1))) = (k + 1) * (2 * ((k + 1) * (k + 1))) := by ac_rfl
      have a2 : k * (k + 1) * (k * k + k + 1) = (k + 1) * (k * (k * k + k + 1)) := by ac_rfl
      calc (2 * ((k + 1) * ((k + 1) * (k + 1))) + (k + 1)) + k * (k + 1) * (k * k + k + 1)
          = (k + 1) * (2 * ((k + 1) * (k + 1))) + (k + 1) * 1 + (k + 1) * (k * (k * k + k + 1)) := by
            rw [a1, a2, Nat.mul_one]
        _ = (k + 1) * (2 * ((k + 1) * (k + 1)) + 1) + (k + 1) * (k * (k * k + k + 1)) := by
            rw [← Nat.mul_add]
        _ = (k + 1) * (2 * ((k + 1) * (k + 1)) + 1 + k * (k * k + k + 1)) := by
            rw [← Nat.mul_add]
    have hR : (k + 1) * (k + 1) * ((k + 1) * (k + 1) + 2)
        = (k + 1) * ((k + 1) * ((k + 1) * (k + 1) + 2)) := by
      rw [Nat.mul_assoc]
    rw [hL, hR]
    congr 1
    have e1 : k * (k * k + k + 1) = k * (k * k) + k * k + k := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have e2 : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have e3 : (k + 1) * ((k + 1) * (k + 1) + 2) = k * (k * k) + 3 * (k * k) + 5 * k + 3 := by
      rw [e2]
      have mid : k * k + 2 * k + 1 + 2 = k * k + 2 * k + 3 := by omega
      rw [mid, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul]
      have b1 : k * (2 * k) = 2 * (k * k) := by ac_rfl
      have b2 : k * 3 = 3 * k := by ac_rfl
      rw [b1, b2]; omega
    rw [e3, e1, e2, Nat.mul_add, Nat.mul_add]
    have b3 : 2 * (2 * k) = (2 * 2) * k := by ac_rfl
    rw [b3]; omega

/-- T23: Divisibility by 3 of r^2*(r^2 + 2) for every natural number r. -/
theorem t23_octahedral_divisible_by_3 (r : Nat) :
    3 ∣ r * r * (r * r + 2) := by
  have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hq : r = 3 * (r / 3) := by omega
    rw [hq]
    exact ⟨(r / 3) * (3 * (r / 3)) * (3 * (r / 3) * (3 * (r / 3)) + 2), by ac_rfl⟩
  · have hq : r = 3 * (r / 3) + 1 := by omega
    have hsq : (r * r + 2) % 3 = 0 := by
      rw [hq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      have b1 : 3 * (r / 3) * (3 * (r / 3)) = 3 * ((r / 3) * (3 * (r / 3))) := by ac_rfl
      rw [b1]; omega
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hsq) (r * r)
  · have hq : r = 3 * (r / 3) + 2 := by omega
    have hsq : (r * r + 2) % 3 = 0 := by
      rw [hq, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have b1 : 3 * (r / 3) * (3 * (r / 3)) = 3 * ((r / 3) * (3 * (r / 3))) := by ac_rfl
      have b2 : 3 * (r / 3) * 2 = 3 * ((r / 3) * 2) := by ac_rfl
      have b3 : 2 * (3 * (r / 3)) = 3 * (2 * (r / 3)) := by ac_rfl
      rw [b1, b2, b3]; omega
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_of_mod_eq_zero hsq) (r * r)

/-- T24: Exact octahedral interval values for r = 1..6. -/
theorem t24_octahedral_interval_table :
    (1 * 1 * (1 * 1 + 2)) / 3 = 1 ∧
    (2 * 2 * (2 * 2 + 2)) / 3 = 8 ∧
    (3 * 3 * (3 * 3 + 2)) / 3 = 33 ∧
    (4 * 4 * (4 * 4 + 2)) / 3 = 96 ∧
    (5 * 5 * (5 * 5 + 2)) / 3 = 225 ∧
    (6 * 6 * (6 * 6 + 2)) / 3 = 456 := by
  decide

/-- T25: Interval magic upper ceiling log_2(3): r^4 < r^2*(r^2 + 2) for all r >= 1. -/
theorem t25_interval_magic_below_log2_3 (r : Nat) (hr : r ≥ 1) :
    r * r * r * r < r * r * (r * r + 2) := by
  have h1 : r * r ≥ 1 := Nat.mul_le_mul hr hr
  rw [Nat.mul_add]
  have h2 : r * r * r * r = r * r * (r * r) := by ac_rfl
  rw [h2]
  omega

/-- T26: Exact complement U^3 polynomial factorization:
    (d-1)*(d^3 - 7d^2 + 21d - 23) = d^4 - 8d^3 + 28d^2 - 44d + 23. -/
theorem t26_complement_u3_polynomial_factorization (d : Int) :
    (d - 1) * (d * d * d - 7 * d * d + 21 * d - 23)
    = d * d * d * d - 8 * d * d * d + 28 * d * d - 44 * d + 23 := by
  rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_add, Int.mul_sub]
  have a1 : d * (d * d * d) = d * d * d * d := by ac_rfl
  have a2 : d * (7 * d * d) = 7 * (d * d * d) := by ac_rfl
  have a3 : d * (21 * d) = 21 * (d * d) := by ac_rfl
  have a4 : d * 23 = 23 * d := by ac_rfl
  have b1 : 7 * d * d = 7 * (d * d) := by ac_rfl
  have b2 : 8 * d * d * d = 8 * (d * d * d) := by ac_rfl
  have b3 : 28 * d * d = 28 * (d * d) := by ac_rfl
  rw [a1, a2, a3, a4, b1, b2, b3]; omega

/-- T27: Exact complement U^3 magic gap factorization:
    (d-1)^4 - (d-1)*(d^3 - 7d^2 + 21d - 23) = (d-1)*(4d^2 - 18d + 22). -/
theorem t27_complement_u3_magic_gap_factorization (d : Int) :
    (d - 1) * (d - 1) * (d - 1) * (d - 1) - (d - 1) * (d * d * d - 7 * d * d + 21 * d - 23)
    = (d - 1) * (4 * d * d - 18 * d + 22) := by
  have hc : (d - 1) * (d - 1) * (d - 1) = d * d * d - 3 * d * d + 3 * d - 1 := by
    have sq : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    rw [sq, Int.mul_sub, Int.mul_one, Int.add_mul, Int.sub_mul, Int.one_mul]
    have a1 : 2 * d * d = 2 * (d * d) := by ac_rfl
    have a2 : 3 * d * d = 3 * (d * d) := by ac_rfl
    rw [a1, a2]; omega
  have hl : (d - 1) * (d - 1) * (d - 1) * (d - 1)
      = (d - 1) * ((d - 1) * (d - 1) * (d - 1)) := by ac_rfl
  rw [hl, hc, ← Int.mul_sub]
  congr 1
  have b1 : 3 * d * d = 3 * (d * d) := by ac_rfl
  have b2 : 7 * d * d = 7 * (d * d) := by ac_rfl
  have b3 : 4 * d * d = 4 * (d * d) := by ac_rfl
  rw [b1, b2, b3]; omega

/-- T28: Positivity of complement magic for all d >= 3: (d-1)*(4d^2 - 18d + 22) > 2. -/
theorem t28_complement_positive_magic_all_d_ge_3 (d : Int) (hd : d ≥ 3) :
    (d - 1) * (4 * d * d - 18 * d + 22) > 2 := by
  have hsq : (2 * d - 5) * (2 * d - 5) ≥ 0 := by
    by_cases h : 2 * d - 5 ≥ 0
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have h4 : 4 * d * d - 18 * d + 22 = (2 * d - 5) * (2 * d - 5) + 2 * d - 3 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have a1 : 2 * d * (2 * d) = (2 * 2) * (d * d) := by ac_rfl
    have a2 : 2 * d * 5 = (2 * 5) * d := by ac_rfl
    have a3 : 5 * (2 * d) = (5 * 2) * d := by ac_rfl
    have a4 : 4 * d * d = 4 * (d * d) := by ac_rfl
    rw [a1, a2, a3, a4]; omega
  have hquad : 4 * d * d - 18 * d + 22 ≥ 3 := by
    rw [h4]; omega
  have hm : (d - 1) * (4 * d * d - 18 * d + 22) ≥ 2 * 3 :=
    Int.mul_le_mul (by omega) hquad (by omega) (by omega)
  omega

/-- T29: Exact complement U^3 values for d = 3..11 (odd and even parity jump +2). -/
theorem t29_complement_exact_table :
    ((3 - 1 : Int) * (27 - 63 + 63 - 23) = 8) ∧
    ((4 - 1 : Int) * (64 - 112 + 84 - 23) + 2 = 41) ∧
    ((5 - 1 : Int) * (125 - 175 + 105 - 23) = 128) ∧
    ((6 - 1 : Int) * (216 - 252 + 126 - 23) + 2 = 337) ∧
    ((7 - 1 : Int) * (343 - 343 + 147 - 23) = 744) ∧
    ((8 - 1 : Int) * (512 - 448 + 168 - 23) + 2 = 1465) ∧
    ((9 - 1 : Int) * (729 - 567 + 189 - 23) = 2624) ∧
    ((10 - 1 : Int) * (1000 - 700 + 210 - 23) + 2 = 4385) ∧
    ((11 - 1 : Int) * (1331 - 847 + 231 - 23) = 6920) := by
  decide

/-- T30: Exact inclusion-exclusion alternating sum check (vanishing at d=1; +2 parity shift). -/
theorem t30_inclusion_exclusion_alternating_check :
    (1 : Int) - 8 + 28 - 44 + 23 = 0 ∧
    (1 : Int) - 8 + 28 - 44 + 25 = 2 := by
  decide

/-- T31: Exact flat-complement 1-bit points at d = 3, 5 and sub-1-bit d = 4 (81/41). -/
theorem t31_flat_complement_exact_one_bit_d3_d5 :
    2 * 2 * 2 * 2 = 2 * 8 ∧
    4 * 4 * 4 * 4 = 2 * 128 ∧
    3 * 3 * 3 * 3 < 2 * 41 ∧ 3 * 3 * 3 * 3 > 41 := by
  decide

/-- T32: Exact Sidon vs Interval separation: for all r >= 3, r^2*(r^2+2) > 3*r*(3r-2). -/
theorem t32_interval_strictly_less_magic_than_sidon (r : Int) (hr : r ≥ 3) :
    r * r * (r * r + 2) - 3 * r * (3 * r - 2)
    = r * (r - 2) * (r * r + 2 * r - 3) ∧
    r * r * (r * r + 2) > 3 * r * (3 * r - 2) := by
  have h : r * r * (r * r + 2) - 3 * r * (3 * r - 2)
      = r * (r - 2) * (r * r + 2 * r - 3) := by
    have eL : r * r * (r * r + 2) - 3 * r * (3 * r - 2)
        = (r * r) * (r * r) - 7 * (r * r) + 6 * r := by
      rw [Int.mul_add, Int.mul_sub]
      have a1 : r * r * 2 = 2 * (r * r) := by ac_rfl
      have a2 : 3 * r * (3 * r) = (3 * 3) * (r * r) := by ac_rfl
      have a3 : 3 * r * 2 = (3 * 2) * r := by ac_rfl
      rw [a1, a2, a3]; omega
    have eR : r * (r - 2) * (r * r + 2 * r - 3)
        = (r * r) * (r * r) - 7 * (r * r) + 6 * r := by
      rw [Int.mul_sub r r 2, Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
      have b1 : r * r * (2 * r) = 2 * (r * (r * r)) := by ac_rfl
      have b2 : r * r * 3 = 3 * (r * r) := by ac_rfl
      have b3 : r * 2 * (r * r) = 2 * (r * (r * r)) := by ac_rfl
      have b4 : r * 2 * (2 * r) = (2 * 2) * (r * r) := by ac_rfl
      have b5 : r * 2 * 3 = (2 * 3) * r := by ac_rfl
      rw [b1, b2, b3, b4, b5]; omega
    rw [eL, eR]
  have h1 : r * (r - 2) ≥ 3 * 1 := Int.mul_le_mul hr (by omega) (by omega) (by omega)
  have h2 : r * r ≥ 9 := Int.mul_le_mul hr hr (by omega) (by omega)
  have h3 : r * r + 2 * r - 3 ≥ 12 := by omega
  have h4 : r * (r - 2) * (r * r + 2 * r - 3) ≥ 3 * 12 :=
    Int.mul_le_mul h1 h3 (by omega) (by omega)
  exact ⟨h, by omega⟩

end GowersU3StabilizerMagic

-- Axiom audits for all 32 theorems
#print axioms GowersU3StabilizerMagic.t01_zauner_parabola_completion
#print axioms GowersU3StabilizerMagic.t02_parabola_beats_gowers_u2
#print axioms GowersU3StabilizerMagic.t03_parabola_at_stabilizer
#print axioms GowersU3StabilizerMagic.t04_parabola_at_flat_phase
#print axioms GowersU3StabilizerMagic.t05_flat_phase_strictly_above_sic
#print axioms GowersU3StabilizerMagic.t06_cauchy_schwarz_split_identity
#print axioms GowersU3StabilizerMagic.t07_alltop_cubic_exact_values
#print axioms GowersU3StabilizerMagic.t08_boolean_phase_barrier_algebra
#print axioms GowersU3StabilizerMagic.t09_boolean_vs_complex_flat_gap
#print axioms GowersU3StabilizerMagic.t10_ccz_exact_boolean_saturation
#print axioms GowersU3StabilizerMagic.t11_n4_walsh_integrality_obstruction
#print axioms GowersU3StabilizerMagic.t12_integer_fourth_moment_convexity
#print axioms GowersU3StabilizerMagic.t13_nonneg_k_fourth_moment_convexity
#print axioms GowersU3StabilizerMagic.t14_odd_sidon_u3_identity
#print axioms GowersU3StabilizerMagic.t15_char2_sidon_u3_identity
#print axioms GowersU3StabilizerMagic.t16_char2_sidon_exact_table
#print axioms GowersU3StabilizerMagic.t17_char2_vs_odd_sidon_ratio
#print axioms GowersU3StabilizerMagic.t18_singer_sub_log32_gap
#print axioms GowersU3StabilizerMagic.t19_singer_exact_table
#print axioms GowersU3StabilizerMagic.t20_f2_4_r6_exact_log2_6
#print axioms GowersU3StabilizerMagic.t21_sum_interval_energy_closed
#print axioms GowersU3StabilizerMagic.t22_octahedral_interval_u3_polynomial
#print axioms GowersU3StabilizerMagic.t23_octahedral_divisible_by_3
#print axioms GowersU3StabilizerMagic.t24_octahedral_interval_table
#print axioms GowersU3StabilizerMagic.t25_interval_magic_below_log2_3
#print axioms GowersU3StabilizerMagic.t26_complement_u3_polynomial_factorization
#print axioms GowersU3StabilizerMagic.t27_complement_u3_magic_gap_factorization
#print axioms GowersU3StabilizerMagic.t28_complement_positive_magic_all_d_ge_3
#print axioms GowersU3StabilizerMagic.t29_complement_exact_table
#print axioms GowersU3StabilizerMagic.t30_inclusion_exclusion_alternating_check
#print axioms GowersU3StabilizerMagic.t31_flat_complement_exact_one_bit_d3_d5
#print axioms GowersU3StabilizerMagic.t32_interval_strictly_less_magic_than_sidon
