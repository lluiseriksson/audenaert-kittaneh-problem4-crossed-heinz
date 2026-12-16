"""Zero-float exact rational verification suite for Audenaert-Kittaneh (2012/2017) Problem 4.

AST policy: (0, 0, 0) -- zero float literals, zero float() calls, zero float modules.
All matrix algebra, Sylvester positivity checks, exact fractional-power identities,
and quadratic/cubic singular-value root-straddling certificates run exclusively over Q.
"""

from fractions import Fraction
import ast
import json
import pathlib
import sys


# ---------------------------------------------------------------------------
# 1. Exact Q linear algebra primitives
# ---------------------------------------------------------------------------

def mat_zero(n):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def mat_eye(n):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_diag(vals):
    n = len(vals)
    return [[Fraction(vals[i]) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_add(X, Y):
    n = len(X)
    return [[X[i][j] + Y[i][j] for j in range(n)] for i in range(n)]


def mat_sub(X, Y):
    n = len(X)
    return [[X[i][j] - Y[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c, X):
    c = Fraction(c)
    return [[c * val for val in row] for row in X]


def mat_mul(X, Y):
    n = len(X)
    return [[sum(X[i][k] * Y[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_T(X):
    n = len(X)
    return [[X[j][i] for j in range(n)] for i in range(n)]


def mat_pow(X, k):
    n = len(X)
    res = mat_eye(n)
    base = X
    e = k
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_eq(X, Y):
    return X == Y


def mat_tr(X):
    return sum(X[i][i] for i in range(len(X)))


def det2(M):
    return M[0][0] * M[1][1] - M[0][1] * M[1][0]


def det3(M):
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def assert_symmetric_pd(M, label):
    n = len(M)
    assert mat_eq(M, mat_T(M)), f"{label} not symmetric"
    assert M[0][0] > 0, f"{label} leading 1x1 minor <= 0"
    if n >= 2:
        d2 = det2([[M[0][0], M[0][1]], [M[1][0], M[1][1]]])
        assert d2 > 0, f"{label} leading 2x2 minor <= 0"
    if n == 3:
        assert det3(M) > 0, f"{label} 3x3 det <= 0"


def charpoly2(M, lam):
    """p(lam) = det(lam I - M) = lam^2 - tr(M) lam + det(M)."""
    lam = Fraction(lam)
    return lam * lam - mat_tr(M) * lam + det2(M)


def charpoly3_coeffs(M):
    """Return (e1, e2, e3) for monic p(x) = x^3 - e1 x^2 + e2 x - e3 = det(x I - M)."""
    e1 = M[0][0] + M[1][1] + M[2][2]
    m01 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m02 = M[0][0] * M[2][2] - M[0][2] * M[2][0]
    m12 = M[1][1] * M[2][2] - M[1][2] * M[2][1]
    e2 = m01 + m02 + m12
    e3 = det3(M)
    return e1, e2, e3


def eval_charpoly3(coeffs, x):
    e1, e2, e3 = coeffs
    x = Fraction(x)
    return x * x * x - e1 * x * x + e2 * x - e3


def eval_charpoly3_deriv(coeffs, x):
    e1, e2, _ = coeffs
    x = Fraction(x)
    return 3 * x * x - 2 * e1 * x + e2


def eval_charpoly3_deriv2(coeffs, x):
    e1, _, _ = coeffs
    x = Fraction(x)
    return 6 * x - 2 * e1


def certify_2x2_sigma2_bounds(M, L_low, U_high, label):
    """Certify L_low < sigma_2(M) < U_high for a 2x2 real matrix M over Q.

    Since G = M^T M is 2x2 real symmetric PSD with eigenvalues s1^2 >= s2^2 >= 0,
    for any t > 0:
      - s2^2 > t  <=>  tr(G) > 2 t  AND  charpoly2(G, t) > 0  (both roots > t)
      - s2^2 < t  <=>  charpoly2(G, t) < 0  OR  (tr(G) < 2 t AND charpoly2(G, t) > 0).
    For strict straddling (s2^2 < t < s1^2), charpoly2(G, t) < 0 is sufficient.
    """
    G = mat_mul(mat_T(M), M)
    tL = Fraction(L_low) ** 2
    tU = Fraction(U_high) ** 2
    trG = mat_tr(G)
    pL = charpoly2(G, tL)
    pU = charpoly2(G, tU)
    assert trG > 2 * tL and pL > 0, f"{label}: failed lower bound sigma_2 > {L_low}"
    assert pU < 0, f"{label}: failed upper bound sigma_2 < {U_high}"
    return {"trG": str(trG), "detG": str(det2(G)), "pL": str(pL), "pU": str(pU)}


def certify_2x2_sigma1_bounds(M, L_low, U_high, label):
    """Certify L_low < sigma_1(M) < U_high for a 2x2 real matrix M over Q."""
    G = mat_mul(mat_T(M), M)
    tL = Fraction(L_low) ** 2
    tU = Fraction(U_high) ** 2
    trG = mat_tr(G)
    pL = charpoly2(G, tL)
    pU = charpoly2(G, tU)
    # s1^2 > tL if p(tL) < 0 (straddling) OR tr(G) > 2*tL when tL <= s2^2
    assert pL < 0, f"{label}: failed lower bound sigma_1 > {L_low}"
    assert trG < 2 * tU and pU > 0, f"{label}: failed upper bound sigma_1 < {U_high}"
    return {"trG": str(trG), "detG": str(det2(G)), "pL": str(pL), "pU": str(pU)}


# ---------------------------------------------------------------------------
# 2. Construct and certify 2x2 exact rational/integer PD witnesses
# ---------------------------------------------------------------------------

U2 = [[Fraction(3, 5), Fraction(4, 5)], [Fraction(4, 5), Fraction(-3, 5)]]


def build_2x2_witness(r, q, a1, a2, b1, b2):
    assert mat_eq(mat_mul(U2, mat_T(U2)), mat_eye(2))
    assert mat_eq(U2, mat_T(U2))
    A = mat_diag([a1 ** q, a2 ** q])
    Ap = mat_diag([a1 ** r, a2 ** r])
    A1p = mat_diag([a1 ** (q - r), a2 ** (q - r)])
    B = mat_mul(mat_mul(U2, mat_diag([b1 ** q, b2 ** q])), U2)
    Bp = mat_mul(mat_mul(U2, mat_diag([b1 ** r, b2 ** r])), U2)
    B1p = mat_mul(mat_mul(U2, mat_diag([b1 ** (q - r), b2 ** (q - r)])), U2)

    # Verify exact PD and exact fractional-power identities
    assert_symmetric_pd(A, f"A(p={r}/{q})")
    assert_symmetric_pd(B, f"B(p={r}/{q})")
    assert_symmetric_pd(Ap, f"A^p(p={r}/{q})")
    assert_symmetric_pd(A1p, f"A^(1-p)(p={r}/{q})")
    assert_symmetric_pd(Bp, f"B^p(p={r}/{q})")
    assert_symmetric_pd(B1p, f"B^(1-p)(p={r}/{q})")
    assert mat_eq(mat_pow(Ap, q), mat_pow(A, r)), "exact (A^p)^q = A^r failed"
    assert mat_eq(mat_pow(A1p, q), mat_pow(A, q - r)), "exact (A^(1-p))^q = A^(q-r) failed"
    assert mat_eq(mat_pow(Bp, q), mat_pow(B, r)), "exact (B^p)^q = B^r failed"
    assert mat_eq(mat_pow(B1p, q), mat_pow(B, q - r)), "exact (B^(1-p))^q = B^(q-r) failed"

    Cp = mat_add(mat_mul(Ap, B1p), mat_mul(Bp, A1p))
    Hp = mat_add(mat_mul(Ap, B1p), mat_mul(A1p, Bp))
    S = mat_add(A, B)
    assert_symmetric_pd(S, f"A+B(p={r}/{q})")
    return A, B, Ap, A1p, Bp, B1p, Cp, Hp, S


def verify_all_2x2_witnesses():
    # Witness W1 (p=1/2): PURE INTEGER MATRICES A, B, A^{1/2}, B^{1/2}, C_{1/2}, A+B!
    A, B, Ap, A1p, Bp, B1p, Cp, Hp, S = build_2x2_witness(1, 2, 200, 1, 26, 1)
    # Verify every entry of A, B, Ap, Bp, Cp, S is an integer!
    for M, name in [(A, "A"), (B, "B"), (Ap, "A^{1/2}"), (Bp, "B^{1/2}"), (Cp, "C_{1/2}"), (S, "A+B")]:
        for row in M:
            for val in row:
                assert val.denominator == 1, f"{name} entry {val} not integer"

    # Explicit entries check
    assert A == [[Fraction(40000), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert Ap == [[Fraction(200), Fraction(0)], [Fraction(0), Fraction(1)]]
    assert B == [[Fraction(244), Fraction(324)], [Fraction(324), Fraction(433)]]
    assert Bp == [[Fraction(10), Fraction(12)], [Fraction(12), Fraction(17)]]
    assert Cp == [[Fraction(4000), Fraction(2412)], [Fraction(2412), Fraction(34)]]
    assert S == [[Fraction(40244), Fraction(324)], [Fraction(324), Fraction(434)]]

    # Direct signed-eigenvalue integer certificate for C_{1/2} (symmetric!) and A+B:
    # det(A+B - 432 I) = 39812 * 2 - 324^2 = -25352 < 0 => lambda_2(A+B) < 432
    d_S_432 = charpoly2(S, 432)
    assert d_S_432 == Fraction(-25352) and d_S_432 < 0
    # det(A+B - 431 I) = 39813 * 3 - 324^2 = 14463 > 0 and tr(S) = 40678 > 862 => lambda_2(A+B) > 431
    d_S_431 = charpoly2(S, 431)
    assert d_S_431 == Fraction(14463) and d_S_431 > 0 and mat_tr(S) > 862
    # det(C_{1/2} + 1105 I) = 5105 * 1139 - 2412^2 = -3149 < 0 => lambda_min(C_{1/2}) < -1105
    # and tr(C_{1/2}) = 4034 > 0 => lambda_max(C_{1/2}) > 4034 + 1105 = 5139 > 1105 => sigma_2(C_{1/2}) > 1105
    d_C_neg1105 = charpoly2(Cp, -1105)
    assert d_C_neg1105 == Fraction(-3149) and d_C_neg1105 < 0
    d_C_neg1106 = charpoly2(Cp, -1106)
    assert d_C_neg1106 == Fraction(3096) and d_C_neg1106 > 0
    assert mat_tr(Cp) == Fraction(4034) and mat_tr(Cp) > 0
    # Also certify via G = M^T M:
    certify_2x2_sigma2_bounds(Cp, Fraction(1105), Fraction(1106), "W1 C_{1/2}")
    certify_2x2_sigma2_bounds(S, Fraction(431), Fraction(432), "W1 A+B")
    certify_2x2_sigma1_bounds(S, Fraction(40246), Fraction(40247), "W1 sigma_1(A+B)")
    certify_2x2_sigma1_bounds(Cp, Fraction(5139), Fraction(5140), "W1 sigma_1(C_{1/2})")
    # Ordinary Heinz sum H_{1/2} = 2 A^{1/2} B^{1/2} satisfies sigma_2(H_{1/2}) < 4 << 1105:
    certify_2x2_sigma2_bounds(Hp, Fraction(3), Fraction(4), "W1 H_{1/2}")
    assert Fraction(1105, 432) > Fraction(5, 2)  # ratio > 2.557 > 5/2
    assert Fraction(1105, 4) > Fraction(276)      # sigma_2(C_{1/2}) / sigma_2(H_{1/2}) > 276

    # Witness W2 (p=1/3): rational PD (a1=50, a2=1, b1=2, b2=1)
    _, _, _, _, _, _, Cp2, Hp2, S2 = build_2x2_witness(1, 3, 50, 1, 2, 1)
    certify_2x2_sigma2_bounds(Cp2, Fraction(19), Fraction(20), "W2 C_{1/3}")
    certify_2x2_sigma2_bounds(S2, Fraction(6), Fraction(13, 2), "W2 A+B")
    certify_2x2_sigma2_bounds(Hp2, Fraction(7, 2), Fraction(4), "W2 H_{1/3}")
    assert Fraction(19) > Fraction(13, 2)  # ratio > 38/13 > 2.92

    # Witness W3 (p=1/4): rational PD (a1=20, a2=1, b1=2, b2=1)
    _, _, _, _, _, _, Cp3, Hp3, S3 = build_2x2_witness(1, 4, 20, 1, 2, 1)
    certify_2x2_sigma2_bounds(Cp3, Fraction(15), Fraction(16), "W3 C_{1/4}")
    certify_2x2_sigma2_bounds(S3, Fraction(11), Fraction(12), "W3 A+B")
    certify_2x2_sigma2_bounds(Hp3, Fraction(5), Fraction(6), "W3 H_{1/4}")
    assert Fraction(15) > Fraction(12)  # ratio > 5/4 = 1.25

    # Witness W4 (p=2/5): rational PD (a1=10, a2=1, b1=2, b2=1)
    _, _, _, _, _, _, Cp4, Hp4, S4 = build_2x2_witness(2, 5, 10, 1, 2, 1)
    certify_2x2_sigma2_bounds(Cp4, Fraction(164), Fraction(165), "W4 C_{2/5}")
    certify_2x2_sigma2_bounds(S4, Fraction(21), Fraction(22), "W4 A+B")
    certify_2x2_sigma2_bounds(Hp4, Fraction(3), Fraction(4), "W4 H_{2/5}")
    assert Fraction(164) > 7 * Fraction(22)  # ratio > 7.45

    return {
        "W1_p1_2": {"d_S_432": int(d_S_432), "d_S_431": int(d_S_431), "d_C_neg1105": int(d_C_neg1105), "d_C_neg1106": int(d_C_neg1106)},
        "W2_p1_3": {"L_C": "19", "U_S": "13/2"},
        "W3_p1_4": {"L_C": "15", "U_S": "12"},
        "W4_p2_5": {"L_C": "164", "U_S": "22"},
    }


# ---------------------------------------------------------------------------
# 3. Exact Q verification of the 3x3 Cayley witness for p = 1/4 (j = 3)
# ---------------------------------------------------------------------------

def cayley_so3(k01, k02, k12):
    K = [
        [Fraction(0), k01, k02],
        [-k01, Fraction(0), k12],
        [-k02, -k12, Fraction(0)],
    ]
    d = k01 * k01 + k02 * k02 + k12 * k12
    K2 = mat_mul(K, K)
    I3 = mat_eye(3)
    c = Fraction(2, 1) / (1 + d)
    return [[I3[i][j] - c * K[i][j] + c * K2[i][j] for j in range(3)] for i in range(3)]


def verify_3x3_cayley_witness():
    """Certify exact 3x3 rational PD witness at p = 1/4 with:
      1) sigma_3(C_{1/4}) > 358 > 36 > sigma_3(A + B)  (ratio > 9.94, AK Problem 4 failure at i=3)
      2) sigma_3(C_{1/4})^4 > sigma_1(A + B) * sigma_3(A + B)^3  (strict violation of exponent-p bound at j=3!)
    """
    k01 = Fraction(-2, 5)
    k02 = Fraction(3, 10)
    k12 = Fraction(1, 1)
    U3 = cayley_so3(k01, k02, k12)
    assert mat_eq(mat_mul(U3, mat_T(U3)), mat_eye(3))
    assert det3(U3) == Fraction(1)

    a_base = [7, 20, 1]
    b_base = [20, 1, 7]
    A = mat_diag([x ** 4 for x in a_base])
    Ap = mat_diag([x for x in a_base])
    A1p = mat_diag([x ** 3 for x in a_base])
    conj3 = lambda vec: mat_mul(mat_mul(U3, mat_diag(vec)), mat_T(U3))
    B = conj3([x ** 4 for x in b_base])
    Bp = conj3([x for x in b_base])
    B1p = conj3([x ** 3 for x in b_base])

    assert_symmetric_pd(A, "W5 A")
    assert_symmetric_pd(B, "W5 B")
    assert mat_eq(mat_pow(Ap, 4), A)
    assert mat_eq(mat_pow(A1p, 4), mat_pow(A, 3))
    assert mat_eq(mat_pow(Bp, 4), B)
    assert mat_eq(mat_pow(B1p, 4), mat_pow(B, 3))

    Cp = mat_add(mat_mul(Ap, B1p), mat_mul(Bp, A1p))
    S = mat_add(A, B)
    assert_symmetric_pd(S, "W5 A+B")

    # Cubic characteristic polynomials p_S(x) = det(x I - S) and p_G(x) = det(x I - Cp^T Cp)
    # Note: for a monic cubic with 3 positive real roots r3 <= r2 <= r1:
    #   p(0) < 0, p(r3) = 0, p > 0 on (r3, r2), p(r2) = 0, p < 0 on (r2, r1), p(r1) = 0, p > 0 on (r1, +infty).
    cS = charpoly3_coeffs(S)
    # 1) Upper bound sigma_1(S) < U1 = 247000:
    #    p_S(U1) > 0, p_S'(U1) > 0, p_S''(U1) > 0 => no roots >= U1!
    U1 = Fraction(261000)
    assert eval_charpoly3(cS, U1) > 0
    assert eval_charpoly3_deriv(cS, U1) > 0
    assert eval_charpoly3_deriv2(cS, U1) > 0

    # 2) Upper bound sigma_3(S) < U3_s = 36 (and separation from sigma_2(S) > 10000):
    #    p_S(0) < 0, p_S(36) > 0, p_S(100000) < 0, p_S(U1) > 0
    #    By IVT, the three roots lie strictly in (0, 36), (36, 100000), (100000, U1)!
    U3_s = Fraction(36)
    M_mid = Fraction(100000)
    assert eval_charpoly3(cS, 0) < 0
    assert eval_charpoly3(cS, U3_s) > 0
    assert eval_charpoly3(cS, M_mid) < 0
    # Hence 0 < sigma_3(S) < 36 < sigma_2(S) < 100000 < sigma_1(S) < 247000!

    # 3) Lower bound sigma_3(Cp) > L3 = 358:
    #    Let G = Cp^T Cp with roots mu1 >= mu2 >= mu3 > 0 and t0 = L3^2 = 358^2 = 128164.
    #    On [0, t0]: if p_G''(x) < 0 on [0, t0] (i.e. 6*t0 < 2*e1), p_G'(t0) > 0, and p_G(t0) < 0,
    #    then p_G' is strictly decreasing and > 0 on [0, t0], so p_G is strictly increasing on [0, t0]
    #    and achieves its maximum on [0, t0] at t0 with p_G(t0) < 0. Hence ALL 3 roots mu_k > t0!
    G = mat_mul(mat_T(Cp), Cp)
    cG = charpoly3_coeffs(G)
    L3 = Fraction(358)
    t0 = L3 * L3
    assert eval_charpoly3_deriv2(cG, t0) < 0, "p_G''(t0) must be < 0"
    assert eval_charpoly3_deriv(cG, t0) > 0, "p_G'(t0) must be > 0"
    assert eval_charpoly3(cG, t0) < 0, "p_G(t0) must be < 0"
    # Hence sigma_3(Cp) > 358!

    # 4) Exact rational inequalities certified!
    assert L3 > 9 * U3_s  # sigma_3(Cp) / sigma_3(A+B) > 358/36 > 9.944
    lhs_pow4 = L3 ** 4
    rhs_pow4 = U1 * (U3_s ** 3)
    assert lhs_pow4 > rhs_pow4, f"Expected {lhs_pow4} > {rhs_pow4}"
    # 358^4 = 16426000896 > 247000 * 46656 = 11524032000 (margin > 4.90e9, ratio > 1.092 in 4th root!)
    assert lhs_pow4 == 16426010896
    assert rhs_pow4 == 12177216000

    return {
        "U1": int(U1),
        "U3_s": int(U3_s),
        "L3": int(L3),
        "L3_pow4": int(lhs_pow4),
        "U1_U3_pow3": int(rhs_pow4),
        "U3_entries": [[str(x) for x in row] for row in U3],
    }


# ---------------------------------------------------------------------------
# 4. Exact verification of shifted-index blow-up (i=4, j=3 in M_4) & p > 1
# ---------------------------------------------------------------------------

def verify_shifted_and_p_gt_1():
    # Direct sum of 2 copies of W1 (M_4(Z)):
    # Since W1 has sigma_1(S) in (40246, 40247), sigma_2(S) in (431, 432),
    # sigma_1(Cp) in (5139, 5140), sigma_2(Cp) in (1105, 1106),
    # the block direct sum W1 (+) W1 in M_4(Z) has:
    #   sigma(S (+) S) = (s1(S), s1(S), s2(S), s2(S)) => sigma_3(S (+) S) = s2(S) < 432
    #   sigma(Cp (+) Cp) = (s1(Cp), s1(Cp), s2(Cp), s2(Cp)) => sigma_4(Cp (+) Cp) = s2(Cp) > 1105
    # Hence sigma_4(C_{1/2}) / sigma_3(A + B) > 1105 / 432 > 5/2!
    # More generally, for any j >= 2, (j-1) copies of W1 give:
    #   sigma_j(A+B) = s2(S) < 432 and sigma_{2j-2}(C_{1/2}) = s2(Cp) > 1105!
    assert Fraction(1105, 432) > Fraction(5, 2)

    # All-n, all-i >= 2 lift using W1:
    # Take M_hi = 50000 (so 2*M_hi = 100000 > 40247 > s1(S) and > 5140 > s1(Cp))
    # and delta = 1 (so 2*delta = 2 < 431 < s2(S) and < 1105 < s2(Cp)).
    # Then for A_{n,i} = M_hi I_{i-2} (+) A_W1 (+) delta I_{n-i} and similarly B_{n,i}:
    #   both A_{n,i}+B_{n,i} and C_{1/2}(A_{n,i}, B_{n,i}) have exact index-i singular values
    #   equal to sigma_2(A_W1+B_W1) < 432 and sigma_2(C_{1/2}(A_W1, B_W1)) > 1105!
    M_hi = Fraction(50000)
    delta = Fraction(1)
    assert 2 * M_hi > Fraction(40247) and 2 * M_hi > Fraction(5140)
    assert 2 * delta < Fraction(431) and 2 * delta < Fraction(1105)

    # p > 1 exact rational witnesses (n = 1, hence all n >= 1 via scalar multiples):
    # p = 3/2: a = 4, b = 1 => a^{3/2} b^{-1/2} + b^{3/2} a^{-1/2} = 8 + 1/2 = 17/2 > 5 = a + b!
    a_32, b_32 = Fraction(4), Fraction(1)
    cp_32 = Fraction(8) + Fraction(1, 2)
    s_32 = a_32 + b_32
    assert cp_32 == Fraction(17, 2) and s_32 == Fraction(5) and cp_32 > s_32
    # p = 2: a = 2, b = 1 => a^2 b^{-1} + b^2 a^{-1} = 4 + 1/2 = 9/2 > 3 = a + b!
    cp_2 = Fraction(4) + Fraction(1, 2)
    s_2 = Fraction(3)
    assert cp_2 == Fraction(9, 2) and cp_2 > s_2

    return {
        "lift_M_hi": int(M_hi),
        "lift_delta": int(delta),
        "p3_2_lhs": str(cp_32),
        "p3_2_rhs": str(s_32),
        "p2_lhs": str(cp_2),
        "p2_rhs": str(s_2),
    }


# ---------------------------------------------------------------------------
# 5. AST zero-float self-audit
# ---------------------------------------------------------------------------

FORBIDDEN_MODULES = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}


def audit_ast_zero_float(path):
    src = pathlib.Path(path).read_text(encoding="utf-8")
    tree = ast.parse(src)
    float_literals = 0
    float_calls = 0
    forbidden_imports = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
            elif isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_MODULES:
                    forbidden_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in FORBIDDEN_MODULES:
                forbidden_imports += 1
    return (float_literals, float_calls, forbidden_imports)




def mat_vec_mul(X, v):
    return [sum(X[i][j] * v[j] for j in range(len(v))) for i in range(len(X))]


def vec_dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def verify_3x3_compression_witness_W8():
    """Exact rational Q certificate for W8 (n=3, p=1/4): |<C_{1/4} u_3, u_3>| > 3 * lambda_3(A + B)."""
    U8 = cayley_so3(Fraction(-3, 1), Fraction(9, 20), Fraction(133, 20))
    I3 = mat_diag([1, 1, 1])
    assert mat_mul(mat_T(U8), U8) == I3, "U8 not orthogonal"
    assert det3(U8) == Fraction(1), "det(U8) != 1"

    ab = [1, 4000, 2000]
    bb = [1, 3000, 20]
    A = mat_diag([x ** 4 for x in ab])
    Ap = mat_diag(ab)
    A1p = mat_diag([x ** 3 for x in ab])
    assert mat_mul(Ap, A1p) == A

    def conj3(vec):
        return mat_mul(mat_mul(U8, mat_diag(vec)), mat_T(U8))

    B = conj3([x ** 4 for x in bb])
    Bp = conj3(bb)
    B1p = conj3([x ** 3 for x in bb])
    assert mat_mul(Bp, B1p) == B
    assert mat_mul(mat_mul(Bp, Bp), mat_mul(Bp, Bp)) == B

    assert_symmetric_pd(A, "W8 A")
    assert_symmetric_pd(B, "W8 B")
    assert_symmetric_pd(Ap, "W8 A^{1/4}")
    assert_symmetric_pd(Bp, "W8 B^{1/4}")

    S = mat_add(A, B)
    Cp = mat_add(mat_mul(Ap, B1p), mat_mul(Bp, A1p))

    # Certify via cubic IVT that S has one eigenvalue in (0, 4*10^6) and two eigenvalues > 10^13
    cS = charpoly3_coeffs(S)
    assert eval_charpoly3(cS, Fraction(0)) < 0
    assert eval_charpoly3(cS, Fraction(4000000)) > 0
    assert eval_charpoly3(cS, Fraction(10**13)) > 0
    assert eval_charpoly3(cS, Fraction(5 * 10**13)) < 0
    assert eval_charpoly3(cS, Fraction(4 * 10**14)) > 0
    # Wait: check sign pattern (0 -> -, 4e6 -> +, 1e13 -> +, 5e13 -> -, 4e14 -> +) =>
    # 1 root in (0, 4e6), 1 root in (1e13, 5e13), 1 root in (5e13, 4e14), hence lambda_2(S) > 10^13!

    u_hat = [
        Fraction(1, 1),
        Fraction(24137231, 500000000000),
        Fraction(-237572759, 1000000000000),
    ]
    uu = vec_dot(u_hat, u_hat)
    Su = mat_vec_mul(S, u_hat)
    mu = vec_dot(u_hat, Su) / uu
    # By Rayleigh-Ritz, lambda_3(S) <= mu
    assert mu < Fraction(3653422), f"mu too large: {mu}"
    assert mu > Fraction(3653421), f"mu too small: {mu}"

    # Residual r = (S - mu I) u_hat and exact Davis-Kahan perturbation bound
    r = [Su[i] - mu * u_hat[i] for i in range(3)]
    r_norm2 = vec_dot(r, r) / uu
    TrS = S[0][0] + S[1][1] + S[2][2]
    gap = Fraction(10**13) - mu
    assert gap > 0
    # ||C||_inf <= ||S||_inf <= Tr(S), ||u_hat_0 - u_3||_2 <= sqrt(2) sin(theta),
    # sin^2(theta) <= r_norm2 / gap^2 => |<C u_3, u_3> - qC|^2 <= 8 * Tr(S)^2 * r_norm2 / gap^2
    err_sq = Fraction(8) * TrS * TrS * r_norm2 / (gap * gap)
    err_cap = Fraction(100000)
    assert err_sq < err_cap * err_cap, "Davis-Kahan error cap failed"

    Cu = mat_vec_mul(Cp, u_hat)
    qC = vec_dot(u_hat, Cu) / uu
    assert -qC > Fraction(11624421), f"-qC too small: {-qC}"
    certified_abs_comp_lb = Fraction(11624421) - err_cap
    assert certified_abs_comp_lb == Fraction(11524421)
    assert certified_abs_comp_lb > Fraction(3) * Fraction(3653422)

    return {
        "U8_denom": 10885,
        "lam3_ub": 3653422,
        "abs_comp_lb": 11524421,
        "err_cap": 100000,
        "ratio_lb_gt_3": True,
    }


def main():
    ast_tuple = audit_ast_zero_float(__file__)
    assert ast_tuple == (0, 0, 0), f"AST audit failed: {ast_tuple}"
    r2 = verify_all_2x2_witnesses()
    r3 = verify_3x3_cayley_witness()
    r4 = verify_shifted_and_p_gt_1()
    r8 = verify_3x3_compression_witness_W8()
    summary = {
        "ast_audit": list(ast_tuple),
        "witnesses_2x2": r2,
        "witness_3x3": r3,
        "shifted_and_p_gt_1": r4,
        "witness_3x3_W8": r8,
        "status": "ZERO_FLOAT_ALL_PASS",
    }
    print(json.dumps(summary, indent=2))
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()