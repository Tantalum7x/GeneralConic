import GeneralConic.Center
import GeneralConic.CoefficientMatching

/-! After normalizing the coefficients so that the determinant is negative, construct the normal vector and the constant term of the directrix.
This is an equivalent algebraic construction; neither normal component is assumed to be nonzero. -/
noncomputable section
namespace GeneralConic

private theorem split_squares {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : u*v = w^2) :
    ∃ a b : ℝ, a^2 = u ∧ b^2 = v ∧ a*b = w := by
  rcases hu.eq_or_lt with h | h
  · have hw0 : w = 0 := by rw [← h, zero_mul] at hw; nlinarith
    exact ⟨0, Real.sqrt v, by simpa using h, Real.sq_sqrt hv, by simp [hw0]⟩
  · have hn := (Real.sqrt_pos.2 h).ne'
    refine ⟨Real.sqrt u, w / Real.sqrt u, Real.sq_sqrt hu, ?_, ?_⟩
    · rw [div_pow, Real.sq_sqrt hu, div_eq_iff h.ne']
      linarith
    · field_simp [hn]

/-- The three equations (2.4)–(2.6) for normalized coefficients. -/
structure Axes (q : Conic) (a b t : ℝ) : Prop where
  normal : 0 < a^2+b^2
  positive : 0 < t
  first : q.A = (a^2+b^2)-a^2*t
  mixed : q.B = -2*a*b*t
  last : q.C = (a^2+b^2)-b^2*t

namespace Conic
variable (q : Conic)

/-- One construction covers the three branches: no cross term, general cross term, and rectangular hyperbola. -/
theorem axes_exist (hd : q.det < 0) (hp : q.HasPoint ∨ 0 < q.delta) (hn : q.Noncircle) :
    ∃ a b t : ℝ, Axes q a b t := by
  have hs : 0 < q.s := Real.sqrt_pos.2 (q.rad_pos hn)
  have he := q.sum_pos hd hp hn
  let t := 2*q.s/(q.s+q.eta)
  have ht : 0 < t := div_pos (by positivity) he
  have hrad : q.s^2 = (q.A-q.C)^2 + q.B^2 := q.s_sq.trans q.rad_eq
  have hu : 0 ≤ (q.s-q.A+q.C)/(2*t) := by
    refine div_nonneg ?_ (by positivity)
    by_contra! h
    have hm := mul_neg_of_neg_of_pos h (show 0 < q.s+q.A-q.C by linarith)
    nlinarith [sq_nonneg q.B]
  have hv : 0 ≤ (q.s+q.A-q.C)/(2*t) := by
    refine div_nonneg ?_ (by positivity)
    by_contra! h
    have hm := mul_neg_of_neg_of_pos h (show 0 < q.s-q.A+q.C by linarith)
    nlinarith [sq_nonneg q.B]
  have hw : (q.s-q.A+q.C)/(2*t) * ((q.s+q.A-q.C)/(2*t)) =
      (-q.B/(2*t))^2 := by
    field_simp [ht.ne']
    nlinarith
  obtain ⟨a, b, ha, hb, hab⟩ := split_squares hu hv hw
  have ht2 : 2*t ≠ 0 := by positivity
  have ha' := (eq_div_iff ht2).mp ha
  have hb' := (eq_div_iff ht2).mp hb
  have hab' := (eq_div_iff ht2).mp hab
  have ht' : t * (q.s+q.eta) = 2*q.s := (div_mul_cancel₀ _ he.ne')
  have hsum : a^2+b^2 = (q.s+q.eta)/2 := by
    apply mul_right_cancel₀ ht.ne'
    linarith
  have hpos : 0 < a^2+b^2 := by rw [hsum]; positivity
  unfold eta at hsum
  exact ⟨a, b, t, hpos, ht, by linarith, by linarith, by linarith⟩

/-- Equation (4.18) multiplied by 4(a²+b²), so that the parabola is handled uniformly. -/
def quadA (a b t : ℝ) : ℝ := 4*(a^2+b^2)*(t^2-t)
def quadB (a b t : ℝ) : ℝ := 4*t*(a*q.D+b*q.E)
def quadC (a b : ℝ) : ℝ := q.D^2+q.E^2-4*(a^2+b^2)*q.F

def constantEq (a b t c : ℝ) : Prop :=
  quadA a b t * c^2 + q.quadB a b t * c + q.quadC a b = 0

theorem constant_discriminant {a b t : ℝ} (h : Axes q a b t) :
    (q.quadB a b t)^2 - 4*quadA a b t*q.quadC a b = -64*t*q.det := by
  unfold quadB quadA quadC det delta alpha
  rw [h.first, h.mixed, h.last]
  ring

/-- The identity (aD + bE)² = −λα of Section 4.2.
It uses only a² = λC, b² = λA and −2ab = λB, and therefore also holds when B = 0. -/
theorem parabolic_square {a b l : ℝ} (ha : a^2 = l*q.C) (hb : b^2 = l*q.A)
    (hab : -2*a*b = l*q.B) : (a*q.D+b*q.E)^2 = -l*q.alpha := by
  unfold alpha
  linear_combination q.D^2*ha + q.E^2*hb - q.D*q.E*hab

theorem parabolic_identity {a b : ℝ} (h : Axes q a b 1) :
    q.alpha = -(a*q.D+b*q.E)^2 := by
  unfold alpha
  rw [h.first, h.mixed, h.last]
  ring

theorem parabolic_nonzero {a b : ℝ} (h : Axes q a b 1) (hd : q.det < 0) :
    a*q.D+b*q.E ≠ 0 := by
  intro hz
  have he := q.constant_discriminant h
  simp [quadA, quadB, hz] at he
  linarith

/-- Equation (4.3) under the normalization with negative determinant. -/
theorem parabolic_constant {a b : ℝ} (h : Axes q a b 1) (hd : q.det < 0) :
    q.constantEq a b 1
      (q.F*(a^2+b^2)/(a*q.D+b*q.E) - (q.D^2+q.E^2)/(4*(a*q.D+b*q.E))) := by
  have hn := q.parabolic_nonzero h hd
  unfold constantEq quadA quadB quadC
  field_simp [hn]
  ring

end Conic

/-- The quadratic formula for a positive discriminant. When the leading coefficient is zero the equation is linear. -/
def root (H L U : ℝ) : ℝ :=
  if H = 0 then -U/L else (-L + Real.sqrt (L^2 - 4*H*U))/(2*H)

theorem root_spec {H L U : ℝ} (h : 0 < L^2 - 4*H*U) :
    H*(root H L U)^2 + L*root H L U + U = 0 := by
  unfold root
  split_ifs with hH
  · have hL : L ≠ 0 := by
      intro he
      simp [he, hH] at h
    rw [hH]
    field_simp [hL]
    ring
  · let c := (-L + Real.sqrt (L^2 - 4*H*U))/(2*H)
    have hn : 2*H ≠ 0 := mul_ne_zero (by norm_num) hH
    have hc : c*(2*H)+L = Real.sqrt (L^2 - 4*H*U) := by
      unfold c
      rw [div_mul_cancel₀ _ hn]
      ring
    have he : 4*H*(H*c^2 + L*c + U) = 0 := by
      calc
        _ = (c*(2*H)+L)^2 - (L^2-4*H*U) := by ring
        _ = 0 := by rw [hc, Real.sq_sqrt h.le, sub_self]
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hH)

theorem Conic.constant_exists (q : Conic) {a b t : ℝ}
    (h : Axes q a b t) (hd : q.det < 0) : ∃ c, q.constantEq a b t c := by
  refine ⟨root (Conic.quadA a b t) (q.quadB a b t) (q.quadC a b), root_spec ?_⟩
  rw [q.constant_discriminant h]
  exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.positive) hd

end GeneralConic
