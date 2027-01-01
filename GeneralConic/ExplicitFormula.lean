import GeneralConic.MixedFormula
import GeneralConic.DiagonalFormula

/-! The complete piecewise formulas of Theorems 4.1 and 4.2 of the paper. -/
noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- z = 1 and z = −1 select the upper and the lower sign. A parabola returns a single representative. -/
def explicitPair (z : ℝ) : Pair :=
  if q.delta = 0 then q.parabolicPair
  else if q.B = 0 then
    if -q.shifted/q.C < -q.shifted/q.A then q.xPair z else q.yPair z
  else q.mixedPair z

/-- Equations (4.9) and (4.10), with the same denominators as in the paper. -/
theorem formula_center :
    q.centerX = (q.B*q.E-2*q.C*q.D)/(4*q.A*q.C-q.B^2) ∧
    q.centerY = (q.B*q.D-2*q.A*q.E)/(4*q.A*q.C-q.B^2) := by
  simp [centerX,centerY,delta]

theorem central_formula (hd : q.det ≠ 0) (hp : q.HasPoint) (hn : q.Noncircle)
    (h : q.delta ≠ 0) : q.ExactlyTwo (q.explicitPair 1) (q.explicitPair (-1)) := by
  simp only [explicitPair, if_neg h]
  by_cases hb : q.B = 0
  · simp only [if_pos hb]
    obtain ⟨ha,hc,hf,_⟩ := q.diagonal_domain hd hp h hb
    have he : -q.shifted/q.C ≠ -q.shifted/q.A := by
      intro hz
      have hh := (div_eq_div_iff hc ha).mp hz
      exact (hn.resolve_left (not_not.mpr hb)) (mul_left_cancel₀ (neg_ne_zero.mpr hf) hh)
    rcases lt_or_gt_of_ne he with hl | hl
    · simp only [if_pos hl]
      exact q.x_formula hd hp h hb hl
    · simp only [if_neg (not_lt_of_ge hl.le)]
      exact q.y_formula hd hp h hb hl
  · simp only [if_neg hb]
    exact q.mixed_formula hd hp hb h

/-- Every branch satisfies the distance definition. Any valid representation differs from one of the listed representatives only by a nonzero multiple of the directrix. -/
theorem explicit_formula (hd : q.det ≠ 0) (hp : q.HasPoint) (hn : q.Noncircle) :
    (q.delta = 0 → q.UniquePair (q.explicitPair 1) ∧ q.explicitPair (-1) = q.explicitPair 1) ∧
    (q.delta ≠ 0 → q.ExactlyTwo (q.explicitPair 1) (q.explicitPair (-1))) := by
  refine ⟨fun h => ?_,q.central_formula hd hp hn⟩
  simpa [explicitPair,h] using q.parabolic_formula hd h

theorem explicit_represents (hd : q.det ≠ 0) (hp : q.HasPoint) (hn : q.Noncircle)
    {z : ℝ} (hz : z^2 = 1) : q.Represents (q.explicitPair z) ∧
      q.eccentricity = Real.sqrt (q.explicitPair z).t := by
  have hr : q.Represents (q.explicitPair z) := by
    by_cases h : q.delta = 0
    · simpa [explicitPair,h] using (q.parabolic_formula hd h).1
    · have hs := q.central_formula hd hp hn h
      rcases sq_eq_one_iff.mp hz with rfl | rfl
      · exact hs.1
      · exact hs.2.1
  exact ⟨hr,by rw [eccentricity,q.eccSq_of_locus _ hd hp hr.1 hr.2]⟩

end GeneralConic.Conic
