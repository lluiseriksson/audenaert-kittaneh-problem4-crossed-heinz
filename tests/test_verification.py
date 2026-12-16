"""Pytest verification suite with adversarial negative controls (-W error)."""

from fractions import Fraction
import pathlib
import sys
import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as zf
import hp_check as hp


def test_ast_zero_float_strict():
    assert zf.audit_ast_zero_float(REPO_ROOT / "verify" / "verify_zero_float.py") == (0, 0, 0)


def test_all_exact_witnesses_pass():
    r2 = zf.verify_all_2x2_witnesses()
    assert r2["W1_p1_2"]["d_S_432"] == -25352
    assert r2["W1_p1_2"]["d_C_neg1105"] == -3149
    r3 = zf.verify_3x3_cayley_witness()
    assert r3["L3_pow4"] > r3["U1_U3_pow3"]
    r4 = zf.verify_shifted_and_p_gt_1()
    assert r4["lift_M_hi"] == 50000


def test_hp_50_digit_cross_check():
    r1 = hp.check_2x2_witness("W1", 1, 2, 200, 1, 26, 1, Fraction(1105), Fraction(432))
    assert float(r1["ratio_s2"]) > 2.56
    r5 = hp.check_3x3_witness()
    assert float(r5["ratio_vs_exp_p"]) > 1.10
    hp.check_asymptotic_rank1_family()


# ---------------------------------------------------------------------------
# Adversarial negative controls: perturbed / invalid certificates MUST fail!
# ---------------------------------------------------------------------------

def test_negative_control_tightened_W1_bounds_must_fail():
    # True sigma_2(C_{1/2}) ~ 1105.504, so claiming lower bound 1106 MUST fail
    _, _, _, _, _, _, Cp, _, S = zf.build_2x2_witness(1, 2, 200, 1, 26, 1)
    with pytest.raises(AssertionError):
        zf.certify_2x2_sigma2_bounds(Cp, Fraction(1106), Fraction(1107), "bad W1 lower")
    # True sigma_2(A+B) ~ 431.363, so claiming upper bound 431 MUST fail
    with pytest.raises(AssertionError):
        zf.certify_2x2_sigma2_bounds(S, Fraction(430), Fraction(431), "bad W1 upper")


def test_negative_control_commuting_pair_cannot_violate_AK_problem4():
    # For commuting A, B > 0 and p in (0, 1), C_p(A, B) <= A + B pointwise!
    A = zf.mat_diag([40000, 1])
    B = zf.mat_diag([676, 1])
    Ap = zf.mat_diag([200, 1])
    Bp = zf.mat_diag([26, 1])
    Cp = zf.mat_add(zf.mat_mul(Ap, Bp), zf.mat_mul(Bp, Ap))
    S = zf.mat_add(A, B)
    # sigma_2(Cp) = 2, sigma_2(S) = 2 -> cannot certify sigma_2(Cp) > 2
    with pytest.raises(AssertionError):
        zf.certify_2x2_sigma2_bounds(Cp, Fraction(2), Fraction(3), "commuting cannot violate")


def test_negative_control_ordinary_heinz_cannot_violate_AK_problem4():
    # Audenaert (2007): sigma_i(H_p(A,B)) <= sigma_i(A+B) always holds!
    # On W1, sigma_2(H_{1/2}) ~ 3.329 < 431.363 = sigma_2(A+B), so claiming > 4 MUST fail
    _, _, _, _, _, _, _, Hp, _ = zf.build_2x2_witness(1, 2, 200, 1, 26, 1)
    with pytest.raises(AssertionError):
        zf.certify_2x2_sigma2_bounds(Hp, Fraction(4), Fraction(5), "H_{1/2} cannot exceed 4")


def test_negative_control_W5_overclaimed_L3_must_fail():
    # True sigma_3(C_{1/4}) ~ 358.48, so claiming L3 = 359 must fail cubic certification
    U3 = zf.cayley_so3(Fraction(-2, 5), Fraction(3, 10), Fraction(1, 1))
    a_base = [7, 20, 1]
    b_base = [20, 1, 7]
    Ap = zf.mat_diag(a_base)
    A1p = zf.mat_diag([x ** 3 for x in a_base])
    conj3 = lambda vec: zf.mat_mul(zf.mat_mul(U3, zf.mat_diag(vec)), zf.mat_T(U3))
    Bp = conj3(b_base)
    B1p = conj3([x ** 3 for x in b_base])
    Cp = zf.mat_add(zf.mat_mul(Ap, B1p), zf.mat_mul(Bp, A1p))
    G = zf.mat_mul(zf.mat_T(Cp), Cp)
    cG = zf.charpoly3_coeffs(G)
    # p_G(359^2) > 0 (past the smallest root!), so claiming p_G(359^2) < 0 fails!
    assert zf.eval_charpoly3(cG, Fraction(359) ** 2) > 0


def test_negative_control_non_pd_matrix_rejected():
    bad = [[Fraction(1), Fraction(2)], [Fraction(2), Fraction(1)]]
    with pytest.raises(AssertionError):
        zf.assert_symmetric_pd(bad, "indefinite matrix")

def test_paper_constants_and_branding_parity():
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    # Canonical branding and prose hygiene
    assert r"\author{Lluis Eriksson}" in tex
    assert "Lluís" not in tex and r"\'i" not in tex
    assert "--" not in tex and "\u2014" not in tex and "\u2013" not in tex
    assert "axiom-free" not in tex.lower() and "no axioms" not in tex.lower()
    # Exact digit-by-digit parity with verify_zero_float.py
    r2 = zf.verify_all_2x2_witnesses()
    assert str(r2["W1_p1_2"]["d_S_432"]) in tex
    assert str(r2["W1_p1_2"]["d_S_431"]) in tex
    assert str(r2["W1_p1_2"]["d_C_neg1105"]) in tex
    assert str(r2["W1_p1_2"]["d_C_neg1106"]) in tex
    r3 = zf.verify_3x3_cayley_witness()
    assert f"{int(r3['L3_pow4']):,}".replace(",", "{,}") in tex
    assert f"{int(r3['U1_U3_pow3']):,}".replace(",", "{,}") in tex
    r4 = zf.verify_shifted_and_p_gt_1()
    assert str(r4["lift_M_hi"]) in tex


def test_W8_3x3_compression_witness_and_negative_control():
    r8 = zf.verify_3x3_compression_witness_W8()
    assert r8["abs_comp_lb"] == 11524421
    assert r8["lam3_ub"] == 3653422
    assert r8["ratio_lb_gt_3"] is True
    # Adversarial negative control: true ratio is ~3.1818, so claiming > 4 * lam3_ub must fail
    assert not (r8["abs_comp_lb"] > 4 * r8["lam3_ub"])
    r8_hp = hp.check_3x3_compression_W8()
    assert abs(float(r8_hp["ratio_u3"])) > 3.18
    assert abs(float(r8_hp["ratio_u3"])) < 3.19
    tex = (REPO_ROOT / "paper" / "main.tex").read_text(encoding="utf-8")
    assert "11524421" in tex and "3653422" in tex and "10885" in tex
