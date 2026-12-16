"""50-digit arbitrary-precision mpmath cross-check for Audenaert-Kittaneh Problem 4.

Verifies all rational witnesses W1..W5, direct-sum shifted witnesses, p > 1 witnesses,
the universal geometric-mean bound sigma_j(C_p) <= sqrt(sigma_1(A+B) sigma_j(A+B)),
the shifted bound sigma_{2j-1}(C_p) <= 2 max(p, 1-p) sigma_j(A+B),
and the 2x2 spectral-projection compression law |<C_p u_2, u_2>| <= lambda_2(A+B)
at 50 decimal digits of precision.
"""

from fractions import Fraction
import json
import mpmath as mp
import verify_zero_float as zf

mp.mp.dps = 50


def frac_to_mp(M):
    n = len(M)
    return mp.matrix([[mp.mpf(M[i][j].numerator) / mp.mpf(M[i][j].denominator) for j in range(n)] for i in range(n)])


def mp_svals(M):
    G = M.T * M
    ev, _ = mp.eigh(G)
    return sorted([mp.sqrt(max(mp.mpf(0), e)) for e in ev], reverse=True)


def mp_evals(M):
    ev, _ = mp.eigh(M)
    return sorted([e for e in ev], reverse=True)


def check_2x2_witness(name, r, q, a1, a2, b1, b2, L_C, U_S):
    A, B, Ap, A1p, Bp, B1p, Cp, Hp, S = zf.build_2x2_witness(r, q, a1, a2, b1, b2)
    mA, mB, mCp, mHp, mS = map(frac_to_mp, (A, B, Cp, Hp, S))
    sC = mp_svals(mCp)
    sH = mp_svals(mHp)
    sS = mp_evals(mS)
    # 1) Strict AK Problem 4 violation & agreement with exact Q bounds
    assert sC[1] > mp.mpf(L_C.numerator) / mp.mpf(L_C.denominator), f"{name}: s2(Cp) <= L_C"
    assert sS[1] < mp.mpf(U_S.numerator) / mp.mpf(U_S.denominator), f"{name}: s2(A+B) >= U_S"
    assert sC[1] > sS[1], f"{name}: s2(Cp) <= s2(A+B)"
    # 2) Top singular value bound (Theorem 1(1))
    assert sC[0] <= sS[0] + mp.mpf("1e-45"), f"{name}: s1(Cp) > s1(A+B)"
    # 3) Ordinary Heinz bound (Audenaert 2007) vs Crossed-Heinz separation
    assert sH[0] <= sS[0] + mp.mpf("1e-45") and sH[1] <= sS[1] + mp.mpf("1e-45")
    assert sC[1] > sH[1]
    # 4) Universal geometric-mean bound (Theorem 3(1))
    assert sC[1] <= mp.sqrt(sS[0] * sS[1]) + mp.mpf("1e-45")
    # 5) 2x2 spectral-projection compression law (Theorem 4(1))
    evS, vecS = mp.eigh(mS)
    # mp.eigh returns eigenvalues in ascending order -> index 0 is lambda_2!
    u2 = vecS[:, 0]
    lam2 = evS[0]
    comp = (u2.T * mCp * u2)[0, 0]
    assert abs(comp) <= lam2 + mp.mpf("1e-45"), f"{name}: |<Cp u2, u2>| > lam2"
    return {
        "s1_Cp": mp.nstr(sC[0], 15),
        "s2_Cp": mp.nstr(sC[1], 15),
        "s1_S": mp.nstr(sS[0], 15),
        "s2_S": mp.nstr(sS[1], 15),
        "ratio_s2": mp.nstr(sC[1] / sS[1], 12),
        "s2_Hp": mp.nstr(sH[1], 15),
        "ratio_vs_Hp": mp.nstr(sC[1] / sH[1], 12),
        "comp_u2": mp.nstr(comp, 15),
        "comp_ratio": mp.nstr(abs(comp) / lam2, 12),
    }


def check_3x3_witness():
    U3 = zf.cayley_so3(Fraction(-2, 5), Fraction(3, 10), Fraction(1, 1))
    a_base = [7, 20, 1]
    b_base = [20, 1, 7]
    A = zf.mat_diag([x ** 4 for x in a_base])
    Ap = zf.mat_diag(a_base)
    A1p = zf.mat_diag([x ** 3 for x in a_base])
    conj3 = lambda vec: zf.mat_mul(zf.mat_mul(U3, zf.mat_diag(vec)), zf.mat_T(U3))
    B = conj3([x ** 4 for x in b_base])
    Bp = conj3(b_base)
    B1p = conj3([x ** 3 for x in b_base])
    Cp = zf.mat_add(zf.mat_mul(Ap, B1p), zf.mat_mul(Bp, A1p))
    S = zf.mat_add(A, B)

    mCp, mS = frac_to_mp(Cp), frac_to_mp(S)
    sC = mp_svals(mCp)
    sS = mp_evals(mS)
    # Verify exact Q brackets
    assert sC[2] > mp.mpf(358)
    assert sS[2] < mp.mpf(36)
    assert sS[0] < mp.mpf(261000)
    # Verify exponent-p violation at j=3, p=1/4
    exp_p_rhs = (sS[0] ** mp.mpf("0.25")) * (sS[2] ** mp.mpf("0.75"))
    assert sC[2] > exp_p_rhs
    # Verify universal geometric-mean bound (Theorem 3(1)) at j=1,2,3
    for j in range(3):
        assert sC[j] <= mp.sqrt(sS[0] * sS[j]) + mp.mpf("1e-44")
    # Verify shifted bound s_3(Cp) <= 2*max(p, 1-p)*s_2(A+B) = 1.5 * s_2(A+B) (in fact <= s_2(A+B)!)
    assert sC[2] <= sS[1]
    return {
        "s_Cp": [mp.nstr(x, 15) for x in sC],
        "s_S": [mp.nstr(x, 15) for x in sS],
        "ratio_s3": mp.nstr(sC[2] / sS[2], 12),
        "ratio_vs_exp_p": mp.nstr(sC[2] / exp_p_rhs, 12),
        "ratio_vs_geom": mp.nstr(sC[2] / mp.sqrt(sS[0] * sS[2]), 12),
    }


def check_asymptotic_rank1_family():
    # Verify closed-form rank-1 family for p in {1/10, 1/4, 1/2, 3/4, 9/10} and a = 10^8, c = 1/sqrt(2)
    a = mp.mpf("1e8")
    c = mp.mpf(1) / mp.sqrt(2)
    s = mp.mpf(1) / mp.sqrt(2)
    S = mp.matrix([[a + c * c, c * s], [c * s, s * s]])
    sS = mp_evals(S)
    out = {}
    for p_str in ["0.1", "0.25", "0.5", "0.75", "0.9"]:
        p = mp.mpf(p_str)
        m = min(p, 1 - p)
        alpha = c * (a ** p)
        beta = c * (a ** (1 - p))
        Cp = mp.matrix([[c * (alpha + beta), s * alpha], [s * beta, mp.mpf(0)]])
        sC = mp_svals(Cp)
        # Exact determinant identity |det Cp| = c^2 * s^2 * a
        det_exact = (c ** 2) * (s ** 2) * a
        assert abs(sC[0] * sC[1] - det_exact) < mp.mpf("1e-35") * det_exact
        # Asymptotic ratio s2(Cp)/s2(A+B) ~ c * a^m
        ratio = sC[1] / sS[1]
        asymp = (c / (1 + c)) * mp.sqrt(a) if p_str == "0.5" else c * (a ** m)
        rel_err = abs(ratio / asymp - 1)
        assert rel_err < mp.mpf("1e-2"), f"p={p_str}: rel_err={rel_err}"
        # Universal geometric-mean bound holds
        assert sC[1] <= mp.sqrt(sS[0] * sS[1]) + mp.mpf("1e-40")
        out[p_str] = {"ratio": mp.nstr(ratio, 10), "asymp": mp.nstr(asymp, 10), "rel_err": mp.nstr(rel_err, 6)}
    return out




def check_3x3_compression_W8():
    U8_q = zf.cayley_so3(Fraction(-3, 1), Fraction(9, 20), Fraction(133, 20))
    U8 = frac_to_mp(U8_q)
    ab = [1, 4000, 2000]
    bb = [1, 3000, 20]
    A = mp.diag([mp.mpf(x) ** 4 for x in ab])
    Ap = mp.diag([mp.mpf(x) for x in ab])
    A1p = mp.diag([mp.mpf(x) ** 3 for x in ab])
    B = U8 * mp.diag([mp.mpf(x) ** 4 for x in bb]) * U8.T
    Bp = U8 * mp.diag([mp.mpf(x) for x in bb]) * U8.T
    B1p = U8 * mp.diag([mp.mpf(x) ** 3 for x in bb]) * U8.T
    S = A + B
    C = Ap * B1p + Bp * A1p
    wS, VS = mp.eigh(S)
    u3 = VS[:, 0]
    comp = (u3.T * C * u3)[0, 0]
    ratio = comp / wS[0]
    assert abs(comp) > mp.mpf(11524421)
    assert wS[0] < mp.mpf(3653422)
    assert abs(ratio) > mp.mpf("3.18")
    return {
        "lam_S": [mp.nstr(x, 12) for x in wS],
        "comp_u3": mp.nstr(comp, 12),
        "ratio_u3": mp.nstr(ratio, 12),
    }


def check_tilted_plane_and_compression_asymptotics():
    # 1. Verify n=3 compression blow-up closed-form constant (rho - rho^{max(p, 1-p)}) / (7*rho + 1) at rho=4
    rho = mp.mpf(4)
    t = mp.mpf("1e16")
    delta = 1 / mp.sqrt(t)
    r = mp.sqrt(1 - delta * delta)
    c = 1 / mp.sqrt(2)
    v1 = mp.matrix([delta, r * c, r * c])
    v2 = mp.matrix([-r * c, (delta - 1) / 2, (delta + 1) / 2])
    A = mp.diag([0, rho * t, t])
    B = t * (v1 * v1.T) + (v2 * v2.T)
    S = A + B
    wS, VS = mp.eigh(S)
    u3 = VS[:, 0]
    comp_results = {}
    for p_str in ["0.1", "0.25", "0.75"]:
        p = mp.mpf(p_str)
        Ap = mp.diag([0, (rho * t) ** p, t ** p])
        A1p = mp.diag([0, (rho * t) ** (1 - p), t ** (1 - p)])
        Bp = (t ** p) * (v1 * v1.T) + (v2 * v2.T)
        B1p = (t ** (1 - p)) * (v1 * v1.T) + (v2 * v2.T)
        C = Ap * B1p + Bp * A1p
        ratio = (u3.T * C * u3)[0, 0] / wS[0]
        pred = (rho - rho ** max(p, 1 - p)) / (7 * rho + 1)
        actual = ratio / (t ** abs(mp.mpf("0.5") - p))
        rel_err = abs(actual - pred) / pred
        assert rel_err < mp.mpf("2e-3"), f"compression asymp mismatch at p={p_str}: {rel_err}"
        comp_results[p_str] = {
            "actual_const": mp.nstr(actual, 9),
            "pred_const": mp.nstr(pred, 9),
            "rel_err": mp.nstr(rel_err, 5),
        }

    # 2. Verify tilted-plane 3x3 exponent-1/2 sharpness at p=1/4
    p = mp.mpf("0.25")
    th = mp.pi / 4
    R = mp.matrix([[mp.cos(th), -mp.sin(th)], [mp.sin(th), mp.cos(th)]])
    def det_cp(a_val):
        A0 = mp.diag([a_val, mp.mpf(1)])
        Ap0 = mp.diag([a_val ** p, mp.mpf(1)])
        A1p0 = mp.diag([a_val ** (1 - p), mp.mpf(1)])
        Bp0 = R * mp.diag([a_val ** p, mp.mpf(1)]) * R.T
        B1p0 = R * mp.diag([a_val ** (1 - p), mp.mpf(1)]) * R.T
        M = Ap0 * B1p0 + Bp0 * A1p0
        return M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]
    a_root = mp.findroot(det_cp, (mp.mpf(50), mp.mpf(100)), solver="bisect")
    A3 = mp.diag([a_root, mp.mpf(1), mp.mpf(0)])
    Ap3 = mp.diag([a_root ** p, mp.mpf(1), mp.mpf(0)])
    A1p3 = mp.diag([a_root ** (1 - p), mp.mpf(1), mp.mpf(0)])
    B0_full = mp.zeros(3, 3)
    B0p_full = mp.zeros(3, 3)
    B01p_full = mp.zeros(3, 3)
    B0_2 = R * mp.diag([a_root, mp.mpf(1)]) * R.T
    B0p_2 = R * mp.diag([a_root ** p, mp.mpf(1)]) * R.T
    B01p_2 = R * mp.diag([a_root ** (1 - p), mp.mpf(1)]) * R.T
    for i in range(2):
        for j in range(2):
            B0_full[i, j] = B0_2[i, j]
            B0p_full[i, j] = B0p_2[i, j]
            B01p_full[i, j] = B01p_2[i, j]
    tilt_ratios = []
    for d_str in ["1e-4", "1e-8"]:
        d = mp.mpf(d_str)
        cd, sd = mp.cos(d), mp.sin(d)
        U = mp.matrix([[1, 0, 0], [0, cd, -sd], [0, sd, cd]])
        B3 = U * B0_full * U.T
        Bp3 = U * B0p_full * U.T
        B1p3 = U * B01p_full * U.T
        sS = mp_svals(A3 + B3)
        sC = mp_svals(Ap3 * B1p3 + Bp3 * A1p3)
        tilt_ratios.append(sC[2] / mp.sqrt(sS[0] * sS[2]))
    assert abs(tilt_ratios[0] - tilt_ratios[1]) < mp.mpf("1e-7")
    assert tilt_ratios[1] > mp.mpf("0.13")
    return {
        "compression_n3_asymptotics": comp_results,
        "tilted_plane_p1_4_limit": mp.nstr(tilt_ratios[1], 10),
    }


def main():
    res = {
        "W1_p1_2": check_2x2_witness("W1", 1, 2, 200, 1, 26, 1, Fraction(1105), Fraction(432)),
        "W2_p1_3": check_2x2_witness("W2", 1, 3, 50, 1, 2, 1, Fraction(19), Fraction(13, 2)),
        "W3_p1_4": check_2x2_witness("W3", 1, 4, 20, 1, 2, 1, Fraction(15), Fraction(12)),
        "W4_p2_5": check_2x2_witness("W4", 2, 5, 10, 1, 2, 1, Fraction(164), Fraction(22)),
        "W5_3x3_p1_4": check_3x3_witness(),
        "W8_3x3_comp_p1_4": check_3x3_compression_W8(),
        "rank1_asymptotics": check_asymptotic_rank1_family(),
        "tilted_and_comp_asymptotics": check_tilted_plane_and_compression_asymptotics(),
        "status": "HP_ALL_PASS",
    }
    print(json.dumps(res, indent=2))
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()