/-
  CrossedHeinz/Basic.lean
  Pure Init-only 2x2 and 3x3 integer matrix algebra for exact certificates
  resolving Audenaert-Kittaneh (2012/2017) Problem 4.
-/

namespace CrossedHeinz

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def Mat2.add (X Y : Mat2) : Mat2 :=
  ⟨X.a + Y.a, X.b + Y.b, X.c + Y.c, X.d + Y.d⟩

def Mat2.mul (X Y : Mat2) : Mat2 :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def Mat2.T (X : Mat2) : Mat2 :=
  ⟨X.a, X.c, X.b, X.d⟩

def Mat2.tr (X : Mat2) : Int :=
  X.a + X.d

def Mat2.det (X : Mat2) : Int :=
  X.a * X.d - X.b * X.c

def Mat2.charPoly (X : Mat2) (t : Int) : Int :=
  t * t - X.tr * t + X.det

def Mat2.gram (X : Mat2) : Mat2 :=
  X.T.mul X

def Mat2.isSym (X : Mat2) : Prop :=
  X.b = X.c

def Mat2.isPD (X : Mat2) : Prop :=
  X.isSym ∧ X.a > 0 ∧ X.det > 0

theorem rank1_det_identity (c s alpha beta : Int) :
    (Mat2.mk (c * (alpha + beta)) (s * alpha) (s * beta) 0).det = -(s * s * alpha * beta) := by
  dsimp [Mat2.det]
  have h1 : c * (alpha + beta) * 0 = 0 := Int.mul_zero _
  rw [h1, Int.zero_sub]
  have h2 : s * alpha * (s * beta) = s * s * alpha * beta := by
    rw [Int.mul_assoc s alpha (s * beta)]
    rw [← Int.mul_assoc alpha s beta, Int.mul_comm alpha s, Int.mul_assoc s alpha beta]
    rw [← Int.mul_assoc s s (alpha * beta), ← Int.mul_assoc (s * s) alpha beta]
  rw [h2]

structure Mat3 where
  m00 : Int
  m01 : Int
  m02 : Int
  m10 : Int
  m11 : Int
  m12 : Int
  m20 : Int
  m21 : Int
  m22 : Int
  deriving DecidableEq, Repr

def Mat3.T (X : Mat3) : Mat3 :=
  ⟨X.m00, X.m10, X.m20,
   X.m01, X.m11, X.m21,
   X.m02, X.m12, X.m22⟩

def Mat3.mul (X Y : Mat3) : Mat3 :=
  ⟨X.m00 * Y.m00 + X.m01 * Y.m10 + X.m02 * Y.m20,
   X.m00 * Y.m01 + X.m01 * Y.m11 + X.m02 * Y.m21,
   X.m00 * Y.m02 + X.m01 * Y.m12 + X.m02 * Y.m22,
   X.m10 * Y.m00 + X.m11 * Y.m10 + X.m12 * Y.m20,
   X.m10 * Y.m01 + X.m11 * Y.m11 + X.m12 * Y.m21,
   X.m10 * Y.m02 + X.m11 * Y.m12 + X.m12 * Y.m22,
   X.m20 * Y.m00 + X.m21 * Y.m10 + X.m22 * Y.m20,
   X.m20 * Y.m01 + X.m21 * Y.m11 + X.m22 * Y.m21,
   X.m20 * Y.m02 + X.m21 * Y.m12 + X.m22 * Y.m22⟩

def Mat3.det (X : Mat3) : Int :=
  X.m00 * (X.m11 * X.m22 - X.m12 * X.m21)
  - X.m01 * (X.m10 * X.m22 - X.m12 * X.m20)
  + X.m02 * (X.m10 * X.m21 - X.m11 * X.m20)

def Mat3.scaleI (k : Int) : Mat3 :=
  ⟨k, 0, 0, 0, k, 0, 0, 0, k⟩

end CrossedHeinz