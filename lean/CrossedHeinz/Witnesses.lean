/-
  CrossedHeinz/Witnesses.lean
  Exact integer and rational matrix certificates for Theorems 1-4 (Init-only, kernel-checked via decide and rfl).
-/
import CrossedHeinz.Basic

namespace CrossedHeinz

-- ===========================================================================
-- Witness W1 (p = 1/2): Pure-integer strictly positive-definite 2x2 matrices
--   A = diag(40000, 1), A^{1/2} = diag(200, 1)
--   B = U diag(676, 1) U = [[244, 324], [324, 433]]
--   B^{1/2} = U diag(26, 1) U = [[10, 12], [12, 17]]
--   where U = (1/5) [[3, 4], [4, -3]] in O(2, Q).
-- ===========================================================================

def U2_scaled : Mat2 := ⟨3, 4, 4, -3⟩
def A1 : Mat2 := ⟨40000, 0, 0, 1⟩
def A1_sqrt : Mat2 := ⟨200, 0, 0, 1⟩
def B1 : Mat2 := ⟨244, 324, 324, 433⟩
def B1_sqrt : Mat2 := ⟨10, 12, 12, 17⟩
def C1_half : Mat2 := (A1_sqrt.mul B1_sqrt).add (B1_sqrt.mul A1_sqrt)
def H1_half : Mat2 := (A1_sqrt.mul B1_sqrt).add (A1_sqrt.mul B1_sqrt)
def S1 : Mat2 := A1.add B1

theorem U2_orthogonal : U2_scaled.T.mul U2_scaled = ⟨25, 0, 0, 25⟩ := by
  decide

theorem W1_sqrt_identities :
    A1_sqrt.mul A1_sqrt = A1 ∧ B1_sqrt.mul B1_sqrt = B1 := by
  decide

theorem W1_pd :
    A1.isPD ∧ B1.isPD ∧ A1_sqrt.isPD ∧ B1_sqrt.isPD ∧ S1.isPD := by
  unfold Mat2.isPD Mat2.isSym Mat2.det
  decide

theorem W1_exact_matrices :
    C1_half = ⟨4000, 2412, 2412, 34⟩ ∧
    S1 = ⟨40244, 324, 324, 434⟩ ∧
    H1_half = ⟨4000, 4800, 24, 34⟩ := by
  decide

/-- Signed-eigenvalue exact integer certificates for W1:
    - charPoly(S1, 432) = -25352 < 0 and charPoly(S1, 431) = 14463 > 0
      with tr(S1) = 40678 > 862 => 431 < lambda_2(A+B) < 432.
    - charPoly(C1_half, -1105) = -3149 < 0 and charPoly(C1_half, -1106) = 3096 > 0
      with tr(C1_half) = 4034 > 0 => lambda_min(C1_half) in (-1106, -1105) and lambda_max > 5139,
      so 1105 < sigma_2(C_{1/2}) < 1106.
    - Ratio sigma_2(C_{1/2}) / sigma_2(A+B) > 1105 / 432 > 5/2. -/
theorem W1_sigma2_certificate :
    S1.charPoly 432 = -25352 ∧
    S1.charPoly 431 = 14463 ∧
    S1.tr = 40678 ∧
    C1_half.charPoly (-1105) = -3149 ∧
    C1_half.charPoly (-1106) = 3096 ∧
    C1_half.tr = 4034 ∧
    2 * 1105 > 5 * 432 := by
  decide

/-- Gram-matrix singular-value certificates for W1 (certifying via G = M^T M):
    sigma_2(C_{1/2}) > 1105, sigma_2(A+B) < 432, and sigma_2(H_{1/2}) < 4. -/
theorem W1_gram_and_heinz_certificate :
    C1_half.gram.tr > 2 * (1105 * 1105) ∧
    C1_half.gram.charPoly (1105 * 1105) > 0 ∧
    S1.gram.charPoly (432 * 432) < 0 ∧
    H1_half.gram.charPoly (4 * 4) < 0 ∧
    1105 > 276 * 4 := by
  decide

/-- All-dimension lift threshold verification (M_hi = 50000, delta = 1):
    2*M_hi = 100000 exceeds sigma_1(S1) < 40247 and sigma_1(C1_half) < 5140;
    2*delta = 2 lies strictly below sigma_2(S1) > 431 and sigma_2(C1_half) > 1105. -/
theorem W1_all_dim_lift_brackets :
    S1.gram.tr < 2 * (40247 * 40247) ∧
    S1.gram.charPoly (40247 * 40247) > 0 ∧
    C1_half.gram.tr < 2 * (5140 * 5140) ∧
    C1_half.gram.charPoly (5140 * 5140) > 0 ∧
    2 * 50000 > 40247 ∧
    2 * 1 < 431 := by
  decide

-- ===========================================================================
-- Witness W5 (p = 1/4, n = 3): Exact SO(3, Q) matrix U3 = (1/225) U3_scaled
-- and strict 4th-power margin 358^4 > 261000 * 36^3
-- ===========================================================================

def U3_scaled : Mat3 :=
  ⟨175, 20, -140,
   -140, -7, -176,
   -20, 224, 7⟩

theorem W5_U3_so3 :
    U3_scaled.T.mul U3_scaled = Mat3.scaleI (225 * 225) ∧
    U3_scaled.det = 225 * 225 * 225 := by
  decide

theorem W5_pow4_separation :
    (358 : Int) ^ 4 = 16426010896 ∧
    (261000 : Int) * (36 : Int) ^ 3 = 12177216000 ∧
    (358 : Int) ^ 4 > (261000 : Int) * (36 : Int) ^ 3 ∧
    (358 : Int) > 9 * 36 := by
  decide

-- ===========================================================================
-- Exact p > 1 witnesses (n = 1, hence all n >= 1 via scalar multiples)
-- ===========================================================================

theorem p_gt_1_witnesses :
    -- p = 3/2, a = 4, b = 1: 2 * (4^{3/2} 1^{-1/2} + 1^{3/2} 4^{-1/2}) = 17 > 10 = 2 * (4 + 1)
    (2 * 8 + 1 : Int) > 2 * (4 + 1) ∧
    -- p = 2, a = 2, b = 1: 2 * (2^2 1^{-1} + 1^2 2^{-1}) = 9 > 6 = 2 * (2 + 1)
    (2 * 4 + 1 : Int) > 2 * (2 + 1) := by
  decide


-- ===========================================================================
-- Exact 3x3 Cayley compression-failure witness W8 (p = 1/4)
-- ===========================================================================

def U8_scaled : Mat3 :=
  ⟨7204, 3, -8160,
   -2397, -10404, -2120,
   -7800, 3200, -6885⟩

theorem W8_U8_so3 :
    U8_scaled.T.mul U8_scaled = Mat3.scaleI (10885 * 10885) ∧
    U8_scaled.det = 10885 * 10885 * 10885 := by
  decide

theorem W8_compression_margin :
    (11624421 - 100000 : Int) = 11524421 ∧
    (11524421 : Int) > 3 * 3653422 := by
  decide

end CrossedHeinz
