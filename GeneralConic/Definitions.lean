import Mathlib

/-! Definitions 2.1–2.3 and the auxiliary quantities of Section 2 of the paper. All variables are real; the cross-term coefficient is B. -/
noncomputable section
namespace GeneralConic

structure Conic where
  A : ℝ
  B : ℝ
  C : ℝ
  D : ℝ
  E : ℝ
  F : ℝ

/-- The sign function, equal to zero at zero. This covers root selection for rectangular hyperbolas. -/
def sgn (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

theorem sgn_neg {x : ℝ} (h : x < 0) : sgn x = -1 := if_pos h
theorem sgn_pos {x : ℝ} (h : 0 < x) : sgn x = 1 := by
  simp [sgn, h, not_lt.mpr h.le]

theorem sign_product_abs (x y : ℝ) : sgn (x * y) * |x| = sgn y * x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx]
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [sgn_neg hy, sgn_pos (mul_pos_of_neg_of_neg hx hy)]
      ring
    · subst y
      simp [sgn]
    · rw [sgn_pos hy, sgn_neg (mul_neg_of_neg_of_pos hx hy)]
      ring
  · subst x
    simp
  · rw [abs_of_pos hx]
    rcases lt_trichotomy y 0 with hy | hy | hy
    · rw [sgn_neg hy, sgn_neg (mul_neg_of_pos_of_neg hx hy)]
    · subst y
      simp
    · rw [sgn_pos hy, sgn_pos (mul_pos hx hy)]

namespace Conic
variable (q : Conic)

def eval (x y : ℝ) : ℝ :=
  q.A*x^2 + q.B*x*y + q.C*y^2 + q.D*x + q.E*y + q.F

def scale (k : ℝ) : Conic :=
  ⟨k*q.A, k*q.B, k*q.C, k*q.D, k*q.E, k*q.F⟩

def matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.A, q.B/2, q.D/2; q.B/2, q.C, q.E/2; q.D/2, q.E/2, q.F]

def delta : ℝ := q.B^2 - 4*q.A*q.C
def eta : ℝ := q.A + q.C
def alpha : ℝ := q.B*q.D*q.E - q.A*q.E^2 - q.C*q.D^2
def smallDelta : ℝ := q.D^2 + q.E^2 - 4*q.F*q.eta
def rad : ℝ := q.delta + q.eta^2
def s : ℝ := Real.sqrt q.rad
def det : ℝ := (-q.F * q.delta + q.alpha) / 4

/-- The constant term after translation to the center. Used only when the discriminant is nonzero. -/
def shifted : ℝ := q.F - q.alpha / q.delta
def centerX : ℝ := (q.B*q.E - 2*q.C*q.D) / (-q.delta)
def centerY : ℝ := (q.B*q.D - 2*q.A*q.E) / (-q.delta)

def HasPoint : Prop := ∃ x y : ℝ, q.eval x y = 0
def Noncircle : Prop := q.B ≠ 0 ∨ q.A ≠ q.C
def mu : ℝ := sgn (q.eta * q.det)
def multiplier : ℝ := -sgn q.det

/-- Equation (3.7), rewritten in t = e². -/
def eccPoly (t : ℝ) : ℝ := q.delta*t^2 - 4*q.rad*t + 4*q.rad

/-- The square of (3.1). The parabolic branch is listed separately to avoid division by zero. -/
def eccSq : ℝ :=
  if q.delta = 0 then 1
  else (2*q.rad + 2*q.mu*|q.eta| *q.s) / q.delta

def eccentricity : ℝ := Real.sqrt q.eccSq

end Conic

/-- Focus (u,v) and directrix ax+by+c=0. The parameter t is the square of the eccentricity. -/
structure Pair where
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ
  t : ℝ

namespace Pair
variable (p : Pair)

def normSq : ℝ := p.a^2 + p.b^2
def line (x y : ℝ) : ℝ := p.a*x + p.b*y + p.c
def Valid : Prop := 0 < p.normSq ∧ 0 < p.t ∧ p.line p.u p.v ≠ 0

def equation : Conic :=
  ⟨p.normSq - p.a^2*p.t, -2*p.a*p.b*p.t, p.normSq - p.b^2*p.t,
   -2*(p.normSq*p.u + p.a*p.c*p.t), -2*(p.normSq*p.v + p.b*p.c*p.t),
   p.normSq*(p.u^2+p.v^2) - p.c^2*p.t⟩

/-- Equation (2.2), with the Euclidean distance in the original coordinates. -/
def Locus (x y : ℝ) : Prop :=
  Real.sqrt ((x-p.u)^2 + (y-p.v)^2) =
    |p.line x y| / Real.sqrt p.normSq * Real.sqrt p.t

end Pair
end GeneralConic
