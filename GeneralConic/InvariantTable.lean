import GeneralConic.ParallelLines

/-! The last part of Appendix A: equivalence with the invariant criteria of reference [6]. The invariant table follows the paper's account of Table 5.1 of [6]. -/
noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

def I₁ := q.A+q.C
def I₂ := q.A*q.C-q.B^2/4
def I₃ := q.matrix.det
def K₁ := (q.A*q.F-q.D^2/4)+(q.C*q.F-q.E^2/4)

def invariantKind : Kind :=
  if 0 < q.I₂ then
    if q.I₃ = 0 then .point
    else if q.I₁*q.I₃ < 0 then .ellipse else .imaginaryEllipse
  else if q.I₂ = 0 then
    if q.I₃ = 0 then
      if q.K₁ < 0 then .parallel
      else if q.K₁ = 0 then .coincident else .imaginaryParallel
    else .parabola
  else if q.I₃ = 0 then .intersecting else .hyperbola

theorem invariant_conversion :
    q.I₂ = -q.delta/4 ∧ q.K₁ = -q.smallDelta/4 ∧ q.I₃ = (-q.F*q.delta+q.alpha)/4 := by
  simp only [I₂,K₁,I₃,matrix_det,delta,smallDelta,eta,det]
  exact ⟨by ring,by ring,trivial⟩

theorem elliptic_sign (h : q.delta < 0) :
    0 < q.A*q.C ∧ 0 < q.A*q.I₁ ∧
    (q.I₁*q.I₃ < 0 ↔ q.A*q.shifted < 0) ∧ (0 < q.I₁*q.I₃ ↔ 0 < q.A*q.shifted) := by
  have hac : 0 < q.A*q.C := by unfold delta at h; nlinarith [sq_nonneg q.B]
  have hn : 0 < q.A*q.I₁ := by unfold I₁; nlinarith [sq_nonneg q.A]
  have ha : q.A ≠ 0 := left_ne_zero_of_mul hac.ne'
  have he : q.A^2*(q.I₁*q.I₃) = (q.A*q.I₁*(-q.delta)/4)*(q.A*q.shifted) := by
    rw [I₃,matrix_det,det_shifted _ h.ne]
    ring
  have hp := sq_pos_of_ne_zero ha
  have hm : 0 < q.A*q.I₁*(-q.delta)/4 := div_pos (mul_pos hn (neg_pos.mpr h)) (by norm_num)
  refine ⟨hac,hn,?_,?_⟩
  · rw [← neg_pos, ← mul_pos_iff_of_pos_left hp, mul_neg, he,
        ← mul_neg, mul_pos_iff_of_pos_left hm, neg_pos]
  · rw [← mul_pos_iff_of_pos_left hp, he, mul_pos_iff_of_pos_left hm]

/-- A single proof that the two tables agree class by class as nine-valued functions. -/
theorem invariant_classification (hq : q.Quadratic) : q.invariantKind = q.classify hq := by
  obtain ⟨hi,hk,_⟩ := q.invariant_conversion
  have h₁ : 0 < q.I₂ ↔ q.delta < 0 := by rw [hi]; constructor <;> intro h <;> linarith
  have h₂ : q.I₂ = 0 ↔ q.delta = 0 := by rw [hi]; constructor <;> intro h <;> linarith
  have h₃ : q.K₁ < 0 ↔ 0 < q.smallDelta := by rw [hk]; constructor <;> intro h <;> linarith
  have h₄ : q.K₁ = 0 ↔ q.smallDelta = 0 := by rw [hk]; constructor <;> intro h <;> linarith
  unfold invariantKind classify
  simp only [h₁,h₂,h₃,h₄]
  rcases lt_trichotomy q.delta 0 with h | h | h
  · have he : q.I₃ = 0 ↔ q.shifted = 0 := by rw [I₃,matrix_det,q.degenerate_central h.ne]
    simp only [if_pos h,he,(q.elliptic_sign h).2.2.1]
  · have he : q.I₃ = 0 ↔ q.alpha = 0 := by rw [I₃,matrix_det,q.degenerate_parabolic h]
    simp [h,he]
  · have he : q.I₃ = 0 ↔ q.shifted = 0 := by rw [I₃,matrix_det,q.degenerate_central h.ne']
    simp only [if_neg (not_lt.mpr h.le),if_neg h.ne',he]

end GeneralConic.Conic
