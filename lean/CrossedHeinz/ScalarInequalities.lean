/-
  CrossedHeinz/ScalarInequalities.lean
  Universal algebraic inequalities supporting Theorems 1-4 (Init-only).
-/

namespace CrossedHeinz

theorem sq_nonneg (z : Int) : 0 ≤ z * z := by
  rcases Int.le_total 0 z with hz | hz
  · exact Int.mul_nonneg hz hz
  · have hneg : 0 ≤ -z := Int.neg_nonneg_of_nonpos hz
    have hmul : 0 ≤ (-z) * (-z) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

theorem am_gm_int (x y : Int) : 2 * (x * y) ≤ x * x + y * y := by
  have h : 0 ≤ (x - y) * (x - y) := sq_nonneg (x - y)
  have hexp : (x - y) * (x - y) = x * x + y * y - 2 * (x * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : y * x = x * y := Int.mul_comm y x
    rw [hc]
    omega
  rw [hexp] at h
  omega

/-- Exact identity for the off-diagonal modulus squared of a 2x2 Hermitian matrix:
    if x + y = a1 + a2 and w^2 = x * y - a1 * a2, then w^2 = (a1 - y) * (y - a2). -/
theorem offdiag_factor_identity (x y a1 a2 : Int) (htr : x + y = a1 + a2) :
    x * y - a1 * a2 = (a1 - y) * (y - a2) := by
  have hx : x = a1 + a2 - y := by omega
  rw [hx]
  rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have h1 : a2 * y = y * a2 := Int.mul_comm a2 y
  rw [h1]
  omega

/-- Core AM-GM step of Theorem 4(1): for y and s1, s2 (representing sqrt(a1), sqrt(a2)),
    y * (s1 - s2)^2 - (s1^2 - y) * (y - s2^2) = (y - s1 * s2)^2 >= 0. -/
theorem schur_am_gm_core (y s1 s2 : Int) :
    (s1 * s1 - y) * (y - s2 * s2) ≤ y * ((s1 - s2) * (s1 - s2)) := by
  have hsq : 0 ≤ (y - s1 * s2) * (y - s1 * s2) := sq_nonneg (y - s1 * s2)
  have hid :
      y * ((s1 - s2) * (s1 - s2)) - (s1 * s1 - y) * (y - s2 * s2)
        = (y - s1 * s2) * (y - s1 * s2) := by
    have e1 : (s1 - s2) * (s1 - s2) = s1 * s1 - 2 * (s1 * s2) + s2 * s2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s2 s1]
      omega
    have e2 : (y - s1 * s2) * (y - s1 * s2) = y * y - 2 * (y * (s1 * s2)) + (s1 * s2) * (s1 * s2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (s1 * s2) y]
      omega
    have e3 : (s1 * s1 - y) * (y - s2 * s2)
        = (s1 * s1) * y - (s1 * s1) * (s2 * s2) - y * y + y * (s2 * s2) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have e4 : (s1 * s1) * (s2 * s2) = (s1 * s2) * (s1 * s2) := by
      rw [Int.mul_assoc s1 s1 (s2 * s2), ← Int.mul_assoc s1 s2 s2, Int.mul_comm s1 s2]
      rw [Int.mul_assoc s2 s1 s2, ← Int.mul_assoc s1 s2 (s1 * s2)]
      rw [Int.mul_comm s1 s2]
    rw [e1, e2, e3]
    rw [Int.mul_add, Int.mul_sub, Int.mul_comm (s1 * s1) y]
    have e5 : y * (2 * (s1 * s2)) = 2 * (y * (s1 * s2)) := by
      rw [← Int.mul_assoc, Int.mul_comm y 2, Int.mul_assoc]
    rw [e5, e4]
    omega
  omega

/-- Linear-combination monotonicity step in the 5-line Loewner-Heinz proof
    of ||K_r(A,B)|| <= ||A+B|| for 0 <= r <= 1/2 (scaled by denominator d > 0). -/
theorem loewner_young_linear_comb (d r s : Int)
    (hr : 2 * r ≤ d) (hs : s ≤ d) :
    (d - 2 * r) * s + 2 * r * d ≤ d * d := by
  have h1 : 0 ≤ d - 2 * r := by omega
  have h2 : 0 ≤ d - s := by omega
  have hmul : 0 ≤ (d - 2 * r) * (d - s) := Int.mul_nonneg h1 h2
  have hexp : (d - 2 * r) * (d - s) = d * d - ((d - 2 * r) * s + 2 * r * d) := by
    rw [Int.mul_sub, Int.sub_mul]
    omega
  rw [hexp] at hmul
  omega

/-- Sandwich inequality completing Theorem 4(1): if D, E in [0, L], then |D - E| <= L. -/
theorem compression_sandwich (D E L : Int)
    (hD0 : 0 ≤ D) (hDL : D ≤ L) (hE0 : 0 ≤ E) (hEL : E ≤ L) :
    -L ≤ D - E ∧ D - E ≤ L := by
  constructor
  · have h1 : -L ≤ -E := Int.neg_le_neg hEL
    have h2 : -E ≤ D + (-E) := by
      have h0 : 0 + (-E) ≤ D + (-E) := Int.add_le_add_right hD0 (-E)
      rwa [Int.zero_add] at h0
    have h3 : -L ≤ D + (-E) := Int.le_trans h1 h2
    rwa [← Int.sub_eq_add_neg] at h3
  · have h1 : -E ≤ 0 := Int.neg_nonpos_of_nonneg hE0
    have h2 : D + (-E) ≤ D + 0 := Int.add_le_add_left h1 D
    rw [Int.add_zero, ← Int.sub_eq_add_neg] at h2
    exact Int.le_trans h2 hDL

/-- Index-counting lemma for the all-dimension lift (Theorem 1(2)) and
    shifted-index impossibility (Theorem 2(1)):
    (j - 1) copies of a 2x2 block yield 2*(j-1) = 2j - 2 singular values
    while the j-th singular value of A+B drops to the smaller block eigenvalue. -/
theorem shifted_index_counting (j : Nat) (hj : j ≥ 2) :
    2 * (j - 1) = 2 * j - 2 ∧ (j - 1) + 1 = j := by
  cases j with
  | zero => cases hj
  | succ m =>
    cases m with
    | zero => exact absurd hj (by decide)
    | succ k =>
      constructor
      · simp [Nat.mul_add, Nat.add_sub_cancel]
      · simp

/-- Exact algebraic cancellation behind the all-dimension `j = 2` exponent theorem
    (Theorem 1.2(2)): clearing the `v_A` component in `g_2 - lambda * g_1` gives the exact
    scaled residual identities with numerator `alpha_1 + c^2 * alpha_2`. -/
theorem j2_rank1_subtraction_identity (s c a1 a2 : Int) :
    let denom := a1 + c * c * a2
    (s * c * a2) * denom - (s * c * a2) * (a1 + c * c * a2) = 0 ∧
    (s * s * a2) * denom - (s * c * a2) * (c * s * a2) = s * s * a1 * a2 ∧
    s * denom - (s * c * a2) * c = s * a1 := by
  dsimp only
  constructor
  · exact Int.sub_self _
  · constructor
    · calc
        s * s * a2 * (a1 + c * c * a2) - s * c * a2 * (c * s * a2)
            = s * s * a2 * a1 + s * s * a2 * (c * c * a2) - s * c * a2 * (c * s * a2) := by
                rw [Int.mul_add]
        _   = s * s * a1 * a2 := by
                have h1 : s * s * a2 * a1 = s * s * a1 * a2 := by
                  rw [Int.mul_assoc (s * s), Int.mul_comm a2 a1, ← Int.mul_assoc]
                have h2 : s * s * a2 * (c * c * a2) = s * c * a2 * (c * s * a2) := by
                  have ha : s * s * a2 = s * (s * a2) := Int.mul_assoc s s a2
                  have hb : c * c * a2 = c * (c * a2) := Int.mul_assoc c c a2
                  calc
                    s * s * a2 * (c * c * a2)
                        = s * (s * a2) * (c * (c * a2)) := by rw [ha, hb]
                    _   = s * ((s * a2) * (c * (c * a2))) := by rw [Int.mul_assoc]
                    _   = s * (c * ((s * a2) * (c * a2))) := by
                            rw [Int.mul_left_comm (s * a2) c (c * a2)]
                    _   = s * c * ((s * a2) * (c * a2)) := by rw [← Int.mul_assoc]
                    _   = s * c * (a2 * (s * (c * a2))) := by
                            rw [Int.mul_comm s a2, Int.mul_assoc a2 s (c * a2)]
                    _   = s * c * a2 * (s * (c * a2)) := by rw [← Int.mul_assoc]
                    _   = s * c * a2 * (c * s * a2) := by
                            rw [Int.mul_left_comm s c a2, ← Int.mul_assoc c s a2]
                rw [h1, h2, Int.add_sub_cancel]
    · calc
        s * (a1 + c * c * a2) - s * c * a2 * c
            = s * a1 + s * (c * c * a2) - s * c * a2 * c := by rw [Int.mul_add]
        _   = s * a1 := by
                have h3 : s * (c * c * a2) = s * c * a2 * c := by
                  calc
                    s * (c * c * a2)
                        = s * (c * (c * a2)) := by rw [Int.mul_assoc c c a2]
                    _   = s * c * (c * a2) := by rw [← Int.mul_assoc]
                    _   = s * c * (a2 * c) := by rw [Int.mul_comm c a2]
                    _   = s * c * a2 * c := by rw [← Int.mul_assoc]
                rw [h3, Int.add_sub_cancel]

end CrossedHeinz
