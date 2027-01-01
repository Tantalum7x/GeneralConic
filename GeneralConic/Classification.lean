import GeneralConic.Center

noncomputable section
namespace GeneralConic

/-- The classification table of Theorem 2.4. A circle counts as a real ellipse. -/
inductive Kind where
  | ellipse | imaginaryEllipse | point
  | parabola | parallel | coincident | imaginaryParallel
  | hyperbola | intersecting
  deriving DecidableEq, Repr

def Kind.degenerate : Kind → Prop
  | .ellipse | .imaginaryEllipse | .parabola | .hyperbola => False
  | _ => True

namespace Conic
variable (q : Conic)

/-- Definition 2.1 must hold before the table is used. -/
def Quadratic : Prop := q.A ≠ 0 ∨ q.B ≠ 0 ∨ q.C ≠ 0

/-- The nine-class table applies only when the quadratic coefficients are not all zero. -/
def classify (_hq : q.Quadratic) : Kind :=
  if q.delta < 0 then
    if q.shifted = 0 then .point
    else if q.A*q.shifted < 0 then .ellipse else .imaginaryEllipse
  else if q.delta = 0 then
    if q.alpha = 0 then
      if q.smallDelta > 0 then .parallel
      else if q.smallDelta = 0 then .coincident else .imaginaryParallel
    else .parabola
  else
    if q.shifted = 0 then .intersecting else .hyperbola

open scoped Classical in
/-- Check the degree first for arbitrary coefficients. Linear equations, constant equations and the zero polynomial return `none`. -/
def classify? : Option Kind :=
  if h : q.Quadratic then some (q.classify h) else none

theorem classify?_of_quadratic (hq : q.Quadratic) :
    q.classify? = some (q.classify hq) := by simp [classify?, hq]

theorem classify?_eq_none : q.classify? = none ↔ ¬ q.Quadratic := by
  by_cases h : q.Quadratic <;> simp [classify?, h]

/-- The degenerate classes are exactly those with vanishing determinant of the coefficient matrix. -/
theorem classify_degenerate (hq : q.Quadratic) :
    (q.classify hq).degenerate ↔ q.matrix.det = 0 := by
  rw [matrix_det]
  unfold classify
  rcases lt_trichotomy q.delta 0 with h | h | h
  · rw [if_pos h, q.degenerate_central h.ne]
    split_ifs <;> simp_all [Kind.degenerate]
  · rw [if_neg (not_lt.mpr h.ge), if_pos h, q.degenerate_parabolic h]
    split_ifs <;> simp_all [Kind.degenerate]
  · rw [if_neg (not_lt.mpr h.le), if_neg h.ne', q.degenerate_central h.ne']
    split_ifs <;> simp_all [Kind.degenerate]

theorem elliptic_definite (hd : q.delta < 0) (x y : ℝ) :
    4*q.A*(q.A*x^2+q.B*x*y+q.C*y^2) = (2*q.A*x+q.B*y)^2 + (-q.delta)*y^2 ∧
    0 ≤ 4*q.A*(q.A*x^2+q.B*x*y+q.C*y^2) := by
  have he : 4*q.A*(q.A*x^2+q.B*x*y+q.C*y^2) =
      (2*q.A*x+q.B*y)^2 + (-q.delta)*y^2 := by unfold delta; ring
  refine ⟨he, ?_⟩
  rw [he]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (neg_pos.mpr hd).le (sq_nonneg y))

theorem elliptic_no_points (hd : q.delta < 0) (hf : 0 < q.A*q.shifted) :
    ¬ q.HasPoint := by
  rintro ⟨x,y,h⟩
  have he := q.translate hd.ne (x-q.centerX) (y-q.centerY)
  rw [sub_add_cancel, sub_add_cancel, h] at he
  have hh := (q.elliptic_definite hd (x-q.centerX) (y-q.centerY)).2
  linarith [congrArg (fun z : ℝ => 4*q.A*z) he]

theorem elliptic_real (hd : q.delta < 0) (hf : q.A*q.shifted < 0) :
    q.HasPoint := by
  have ha : q.A ≠ 0 := by intro hz; rw [hz, zero_mul] at hf; exact lt_irrefl _ hf
  have hp : 0 < -q.shifted/q.A := by
    rcases mul_neg_iff.mp hf with h | h
    · exact div_pos (neg_pos.mpr h.2) h.1
    · exact div_pos_of_neg_of_neg (neg_neg_of_pos h.2) h.1
  refine ⟨Real.sqrt (-q.shifted/q.A) + q.centerX, 0 + q.centerY, ?_⟩
  rw [q.translate hd.ne, Real.sq_sqrt hp.le]
  field_simp [ha]
  ring

theorem elliptic_point (hd : q.delta < 0) (hf : q.shifted = 0) (x y : ℝ) :
    q.eval (x+q.centerX) (y+q.centerY) = 0 ↔ x = 0 ∧ y = 0 := by
  have ha : q.A ≠ 0 := by
    intro he
    unfold delta at hd
    rw [he] at hd
    nlinarith [sq_nonneg q.B]
  rw [q.translate hd.ne, hf, add_zero]
  constructor
  · intro h
    have ht := (q.elliptic_definite hd x y).1
    rw [h, mul_zero] at ht
    have hy : y = 0 := by
      by_contra hn
      have hp := mul_pos (neg_pos.mpr hd) (sq_pos_of_ne_zero hn)
      linarith [sq_nonneg (2*q.A*x+q.B*y)]
    subst y
    simp [ha] at h
    exact ⟨h, rfl⟩
  · rintro ⟨rfl,rfl⟩
    ring

/-- An equivalent form of Case 2 of Appendix A, with plus signs and (B ± √Δ)/(2C). The form used in the paper is `hyperbolic_factors_paper`. -/
theorem hyperbolic_factors (hd : 0 < q.delta) (hc : q.C ≠ 0) (x y : ℝ) :
    q.A*x^2+q.B*x*y+q.C*y^2 =
      q.C * (y + (q.B+Real.sqrt q.delta)/(2*q.C)*x) *
            (y + (q.B-Real.sqrt q.delta)/(2*q.C)*x) := by
  calc
    _ = ((2*q.C*y+q.B*x)^2 - (Real.sqrt q.delta)^2*x^2)/(4*q.C) := by
      rw [Real.sq_sqrt hd.le, eq_div_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hc)]
      unfold delta
      ring
    _ = _ := by
      have hs := Real.sq_sqrt hd.le
      field_simp [hc]
      ring_nf
      rw [hs]

/-- Case 2 of Appendix A as written in the paper: m, n = (−B ± √Δ)/(2C), with minus signs in the factors. -/
theorem hyperbolic_factors_paper (hd : 0 < q.delta) (hc : q.C ≠ 0) (x y : ℝ) :
    q.A*x^2+q.B*x*y+q.C*y^2 =
      q.C * (y - (-q.B+Real.sqrt q.delta)/(2*q.C)*x) *
            (y - (-q.B-Real.sqrt q.delta)/(2*q.C)*x) := by
  rw [q.hyperbolic_factors hd hc]
  ring

/-- In Case 2 of Appendix A, m and n are the two distinct real roots of Ct² + Bt + A = 0. -/
theorem hyperbolic_roots (hd : 0 < q.delta) (hc : q.C ≠ 0) :
    let m := (-q.B+Real.sqrt q.delta)/(2*q.C)
    let n := (-q.B-Real.sqrt q.delta)/(2*q.C)
    q.C*m^2+q.B*m+q.A = 0 ∧ q.C*n^2+q.B*n+q.A = 0 ∧ m ≠ n := by
  intro m n
  have h1 := q.hyperbolic_factors_paper hd hc 1 m
  have h2 := q.hyperbolic_factors_paper hd hc 1 n
  refine ⟨?_,?_,?_⟩
  · have hz : q.A*1^2+q.B*1*m+q.C*m^2 = 0 := by rw [h1]; simp [m]
    linarith
  · have hz : q.A*1^2+q.B*1*n+q.C*n^2 = 0 := by rw [h2]; simp [n]
    linarith
  · intro he
    have hs := Real.sqrt_pos.mpr hd
    have hn : (2*q.C) ≠ 0 := mul_ne_zero (by norm_num) hc
    have : -q.B+Real.sqrt q.delta = -q.B-Real.sqrt q.delta := by
      have := congrArg (· * (2*q.C)) he
      simpa [m, n, div_mul_cancel₀ _ hn] using this
    linarith

theorem hyperbolic_zero_C (hc : q.C = 0) (x y : ℝ) :
    q.A*x^2+q.B*x*y+q.C*y^2 = x*(q.A*x+q.B*y) := by rw [hc]; ring

/-- After translation to the center, the zero set is exactly the union of two lines. The determinant of the normals is nonzero, so the lines intersect. -/
theorem intersecting_lines (hd : 0 < q.delta) (hf : q.shifted = 0) :
    ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ x y : ℝ,
      q.eval (x+q.centerX) (y+q.centerY) = 0 ↔ a*x+b*y = 0 ∨ c*x+d*y = 0 := by
  by_cases hc : q.C = 0
  · have hb : q.B ≠ 0 := by
      intro hz
      simp [delta, hc, hz] at hd
    refine ⟨1, 0, q.A, q.B, by simpa using hb, ?_⟩
    intro x y
    rw [q.translate hd.ne', hf, add_zero, q.hyperbolic_zero_C hc]
    simp [mul_eq_zero]
  · refine ⟨(q.B+Real.sqrt q.delta)/(2*q.C), 1, (q.B-Real.sqrt q.delta)/(2*q.C), 1,
      ?_, ?_⟩
    · rw [mul_one, one_mul, ← sub_div]
      exact div_ne_zero (by linarith [Real.sqrt_pos.mpr hd]) (mul_ne_zero (by norm_num) hc)
    · intro x y
      rw [q.translate hd.ne', hf, add_zero, q.hyperbolic_factors hd hc]
      simp [hc, mul_eq_zero, add_comm]

/-- δ₁ = D² − 4AF of Case 1 of Appendix A. -/
def deltaX : ℝ := q.D^2 - 4*q.A*q.F
/-- δ₂ = E² − 4CF of Case 1 of Appendix A. -/
def deltaY : ℝ := q.E^2 - 4*q.C*q.F

/-- Equation (A.2). A completed-square identity valid for all coefficients. -/
theorem square_identity (x y : ℝ) :
    4*q.A*q.eval x y =
      (2*q.A*x+q.B*y+q.D)^2 - q.delta*y^2 + 2*(2*q.A*q.E-q.B*q.D)*y - q.deltaX := by
  unfold eval delta deltaX
  ring

/-- The identity 4Aα = −(2AE − BD)² + D²Δ of Case 1 of Appendix A. -/
theorem alpha_identity :
    4*q.A*q.alpha = -(2*q.A*q.E-q.B*q.D)^2 + q.D^2*q.delta := by
  unfold alpha delta
  ring

/-- δ = D² + E² − 4ηF of Section 2 equals δ₁ + δ₂. -/
theorem sum_small : q.smallDelta = q.deltaX + q.deltaY := by
  unfold smallDelta eta deltaX deltaY
  ring

theorem parallel_relation (hd : q.delta = 0) (ha : q.alpha = 0) :
    2*q.A*q.E = q.B*q.D ∧ 2*q.C*q.D = q.B*q.E := by
  unfold delta at hd
  unfold alpha at ha
  have hx : (2*q.A*q.E - q.B*q.D)^2 = 0 := by
    linear_combination q.D^2 * hd - 4*q.A * ha
  have hy : (2*q.C*q.D - q.B*q.E)^2 = 0 := by
    linear_combination q.E^2 * hd - 4*q.C * ha
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hx), sub_eq_zero.mp (sq_eq_zero_iff.mp hy)⟩

/-- Case 1 of Appendix A. If Δ = 0 and α = 0 then Aδ₂ = Cδ₁, so δ₁ and δ₂ never have opposite signs. -/
theorem parallel_same_sign (hd : q.delta = 0) (ha : q.alpha = 0) :
    q.A*q.deltaY = q.C*q.deltaX ∧ 0 ≤ q.deltaX*q.deltaY := by
  obtain ⟨hx,hy⟩ := q.parallel_relation hd ha
  have he : q.A*q.deltaY = q.C*q.deltaX := by
    unfold deltaX deltaY
    linear_combination (q.E/2)*hx - (q.D/2)*hy
  refine ⟨he,?_⟩
  have hac : 0 ≤ q.A*q.C := by
    unfold delta at hd
    nlinarith [sq_nonneg q.B]
  by_cases hA : q.A = 0
  · by_cases hC : q.C = 0
    · have hB : q.B = 0 := by
        unfold delta at hd
        rw [hA,hC] at hd
        simpa using hd
      have hD : q.D*q.D = q.deltaX := by unfold deltaX; rw [hA]; ring
      have hE : q.E*q.E = q.deltaY := by unfold deltaY; rw [hC]; ring
      rw [← hD, ← hE]
      nlinarith [mul_self_nonneg (q.D*q.E)]
    · have hz : q.deltaX = 0 := by
        have := he
        rw [hA, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hC
      rw [hz, zero_mul]
  · have hm : q.A^2*(q.deltaX*q.deltaY) = (q.A*q.C)*q.deltaX^2 := by
      linear_combination q.A*q.deltaX*he
    have hp : 0 ≤ q.A^2*(q.deltaX*q.deltaY) := by
      rw [hm]; exact mul_nonneg hac (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right hp (by positivity)

/-- The squared form for parallel lines, together with the symmetric formula needed when A = 0. -/
theorem parallel_squares (hd : q.delta = 0) (ha : q.alpha = 0) (x y : ℝ) :
    4*q.A*q.eval x y = (2*q.A*x+q.B*y+q.D)^2 - q.deltaX ∧
    4*q.C*q.eval x y = (q.B*x+2*q.C*y+q.E)^2 - q.deltaY := by
  obtain ⟨hx,hy⟩ := q.parallel_relation hd ha
  unfold delta at hd
  unfold eval deltaX deltaY
  constructor
  · linear_combination 2*y*hx - y^2*hd
  · linear_combination 2*x*hy - x^2*hd

end Conic
end GeneralConic
