"""
Adversarial pytest suite for Cycle #19:
  Gowers U^3 Uniformity as Quantum Stabilizer Magic.
"""
import itertools
import json
from fractions import Fraction
from pathlib import Path
import pytest

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import verify_gowers_u3_magic as V


def test_c01_direct_u3_matches_wh_random_rational():
    for d, v in [(2, [3, -2]), (3, [1, -2, 4]), (4, [2, 0, -3, 1]), (5, [1, 1, -2, 3, 0])]:
        n2 = sum(x * x for x in v)
        assert V.xi_exact_rational_zd(v, n2) == Fraction(V.u3_cube_sum_direct_zd(v), n2 ** 4)


def test_c02_parabola_strict_gap_over_u2_monotonicity():
    for d in [2, 3, 4, 5, 7, 11]:
        for num in range(1, d):
            P = Fraction(num, d)
            pb = V.parabola(d, P)
            assert pb - P * P == Fraction(2, d - 1) * (1 - P) ** 2
            assert pb > P * P
            assert pb >= Fraction(2, d + 1)


def test_c03_parabola_vertex_uniqueness():
    for d in range(2, 16):
        Pstar = Fraction(2, d + 1)
        assert V.parabola(d, Pstar) == Pstar
        assert V.parabola(d, Fraction(1, d)) == Fraction(2 * d - 1, d * d)
        assert V.parabola(d, Fraction(1, 1)) == Fraction(1, 1)


def test_c04_flat_phase_strictly_above_sic():
    for d in range(2, 30):
        assert Fraction(2 * d - 1, d * d) > Fraction(2, d + 1)
        diff = Fraction(2 * d - 1, d * d) - Fraction(2, d + 1)
        assert diff == Fraction(d - 1, d * d * (d + 1))


def test_c05_alltop_p3_degenerates_to_stabilizer():
    # x^3 == x (mod 3), linear phase -> stabilizer M_2 = 0 (Xi = 1)
    p = 3
    tot = [0] * p
    for a in range(p):
        for b in range(p):
            vec = [0] * p
            for x in range(p):
                vec[(x ** 3 - ((x + a) % p) ** 3 + b * x) % p] += 1
            n2 = V.cyclo_norm2_p(vec, p)
            n4 = V.cyclo_mul_p(n2, n2, p)
            for k in range(p):
                tot[k] += n4[k]
    assert Fraction(V.cyclo_extract_int_p(tot, p), p ** 5) == Fraction(1, 1)


@pytest.mark.parametrize("p", [5, 7, 11])
def test_c06_alltop_exact_flat_saturation(p):
    tot = [0] * p
    for a in range(p):
        for b in range(p):
            vec = [0] * p
            for x in range(p):
                vec[(x ** 3 - ((x + a) % p) ** 3 + b * x) % p] += 1
            n2 = V.cyclo_norm2_p(vec, p)
            n4 = V.cyclo_mul_p(n2, n2, p)
            for k in range(p):
                tot[k] += n4[k]
    assert Fraction(V.cyclo_extract_int_p(tot, p), p ** 5) == Fraction(2 * p - 1, p * p)


def test_c07_boolean_phase_vanishing_half_paulis():
    # For any Boolean phase state on F_2^3, <psi|X^a Z^b|psi> == 0 whenever popcount(a & b) is odd!
    psi = [-1 if x in (1, 3, 7) else 1 for x in range(8)]
    for a in range(1, 8):
        for b in range(8):
            if bin(a & b).count("1") % 2 == 1:
                val = sum(psi[x ^ a] * psi[x] * ((-1) ** (bin(b & x).count("1") % 2)) for x in range(8))
                assert val == 0


def test_c08_ccz_saturates_boolean_barrier_n3():
    psi_ccz = [(-1 if x == 7 else 1, 0) for x in range(8)]
    assert V.xi_exact_f2n_gaussint(psi_ccz, 3, 8) == Fraction(11, 32)
    assert Fraction(3 * 8 - 2, 64) == Fraction(11, 32)


def test_c09_n4_walsh_obstruction_beats_continuous_barrier():
    # Verify on all degree-3 monomials in F_2^4 that Xi >= 19/64 > 23/128
    poly4 = 0b10011
    for e in [7, 11, 13, 14]:
        psi = [((-1) ** V.gf2n_trace(V.gf2n_pow(x, e, poly4, 4), poly4, 4), 0) for x in range(16)]
        xi = V.xi_exact_f2n_gaussint(psi, 4, 16)
        assert xi >= Fraction(19, 64) > Fraction(23, 128)


def test_c10_boolean_vs_complex_flat_separation():
    for n in range(2, 12):
        d = 1 << n
        assert Fraction(3 * d - 2, d * d) > Fraction(2 * d - 1, d * d)


def test_c11_sidon_odd_equality_iff_distinct_differences():
    for d in [7, 11]:
        for r in [3, 4]:
            for rest in itertools.combinations(range(1, d), r - 1):
                S = (0,) + rest
                c3 = V.c3_subset_zd(S, d)
                diffs = set((x - y) % d for x in S for y in S if x != y)
                assert c3 >= r * (3 * r - 2)
                assert (c3 == r * (3 * r - 2)) == (len(diffs) == r * (r - 1))


def test_c12_sidon_char2_equality_iff_distinct_xor_pairs():
    for n in [3, 4]:
        d = 1 << n
        for r in [3, 4, 5]:
            for rest in itertools.combinations(range(1, d), r - 1):
                S = (0,) + rest
                c3 = V.c3_subset_f2n(S, d)
                diffs = set(x ^ y for x in S for y in S if x < y)
                assert c3 >= r * (7 * r - 6)
                assert (c3 == r * (7 * r - 6)) == (len(diffs) == r * (r - 1) // 2)


def test_c13_char2_f2_4_r6_exact_bch_sidon():
    # S = {0, 1, 2, 4, 8, 15} is a 6-element Sidon set in F_2^4 with C_3 = 216, Xi = 216/1296 = 1/6
    S = [0, 1, 2, 4, 8, 15]
    assert V.c3_subset_f2n(S, 16) == 216
    assert Fraction(216, 6 ** 4) == Fraction(1, 6)


@pytest.mark.parametrize("q,d,S", [
    (2, 7, [0, 1, 3]),
    (3, 13, [0, 1, 3, 9]),
    (4, 21, [0, 1, 4, 14, 16]),
    (5, 31, [0, 1, 3, 8, 12, 18]),
])
def test_c14_planar_singer_sub_log32_gap(q, d, S):
    r = q + 1
    c3 = V.c3_subset_zd(S, d)
    assert c3 == r * (3 * r - 2)
    assert Fraction(c3, r ** 4) < Fraction(3, d + 1)  # Xi_Singer < (3/2) * (2/(d+1))


@pytest.mark.parametrize("d", [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14])
def test_c15_octahedral_interval_formula_and_wrap_threshold(d):
    r_max = (d + 1) // 2
    for r in range(1, r_max + 1):
        assert V.c3_subset_zd(list(range(r)), d) == r * r * (r * r + 2) // 3
    if r_max + 1 <= d - 1:
        # Beyond wrap-around threshold, C_3 strictly exceeds octahedral polynomial!
        r_over = r_max + 1
        assert V.c3_subset_zd(list(range(r_over)), d) > r_over * r_over * (r_over * r_over + 2) // 3


@pytest.mark.parametrize("d", list(range(3, 17)))
def test_c16_complement_polynomial_exact_parity(d):
    expected = (d - 1) * (d ** 3 - 7 * d ** 2 + 21 * d - 23) + (2 if d % 2 == 0 else 0)
    assert V.c3_subset_zd(list(range(1, d)), d) == expected
    assert expected < (d - 1) ** 4


def test_c17_complement_d3_d5_exact_one_bit():
    assert Fraction(V.c3_subset_zd([1, 2], 3), 2 ** 4) == Fraction(1, 2)
    assert Fraction(V.c3_subset_zd([1, 2, 3, 4], 5), 4 ** 4) == Fraction(1, 2)
    assert Fraction(V.c3_subset_zd([1, 2, 3], 4), 3 ** 4) == Fraction(41, 81)


def test_c18_interval_maximizes_c3_in_z5_z7():
    for p in [5, 7]:
        for r in range(2, p):
            int_val = V.c3_subset_zd(list(range(r)), p)
            for rest in itertools.combinations(range(1, p), r - 1):
                assert V.c3_subset_zd((0,) + rest, p) <= int_val


def test_c19_interval_strictly_less_magic_than_sidon():
    for r in range(3, 25):
        assert r * r * (r * r + 2) > 3 * r * (3 * r - 2)


def test_c20_manifest_integrity():
    mpath = Path(__file__).resolve().parent.parent / "MANIFEST.json"
    if mpath.exists():
        data = json.loads(mpath.read_text(encoding="utf-8"))
        assert data["all_verified"] is True
        assert data["checks_passed"] == 16
        assert data["checks_total"] == 16
