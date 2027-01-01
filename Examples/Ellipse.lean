import GeneralConic

noncomputable section
namespace GeneralConic.Examples.Ellipse

def curve : Conic := ⟨43, 14*Real.sqrt 3, 57, -14*Real.sqrt 3, -114, -519⟩

/-- Both solutions of (5.10) and (5.11), written with r = ∓√7: r = −√7 is the first pair and r = √7 the second. -/
def solution (r : ℝ) : Pair :=
  ⟨Real.sqrt 3, -1, 1+32*r/7, -Real.sqrt 3*r/2, (2+r)/2, 7/16⟩

theorem matching (r : ℝ) (hr : r^2 = 7) :
    curve.scale (1/16) = (solution r).equation := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [curve, solution, Conic.scale, Pair.equation, Pair.normSq, hs, neg_sq,
    mul_pow, div_pow, hr]
  congr 1 <;> ring_nf
  nlinarith

theorem valid (r : ℝ) (hr : r^2 = 7) : (solution r).Valid := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have hdet : curve.det < 0 := by
    simp only [curve, Conic.det, Conic.delta, Conic.alpha, mul_pow, hs]
    nlinarith
  refine ⟨?_, by norm_num [solution], ?_⟩
  · norm_num [solution, Pair.normSq, hs]
  · intro hz
    have hd := (solution r).determinant_eq
    rw [← matching r hr, Conic.scale_det, hz] at hd
    linarith

theorem geometry (r : ℝ) (hr : r^2 = 7) (x y : ℝ) :
    (solution r).Locus x y ↔ curve.eval x y = 0 :=
  (solution r).represents (valid r hr) (by norm_num : (1/16 : ℝ) ≠ 0) (matching r hr) x y

theorem eccentricity_squared : curve.eccSq = 7/16 := by
  have hr : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
  exact curve.eccSq_of_pair _ (valid _ hr) (by norm_num : (1/16 : ℝ) ≠ 0) (matching _ hr)

theorem both_branches (x y : ℝ) :
    ((solution (Real.sqrt 7)).Locus x y ↔ curve.eval x y = 0) ∧
    ((solution (-Real.sqrt 7)).Locus x y ↔ curve.eval x y = 0) := by
  have hr : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
  exact ⟨geometry _ hr x y, geometry _ (by rw [neg_sq, hr]) x y⟩

end GeneralConic.Examples.Ellipse
