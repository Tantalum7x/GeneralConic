import Examples.Parabola
import Examples.Hyperbola
import Examples.Ellipse

/-! Compute the three examples from the piecewise formulas themselves, tracking how the upper and lower signs correspond to the subscripts used in Section 5 of the paper. -/
noncomputable section
namespace GeneralConic.Examples

namespace Parabola
theorem explicit_result : curve.explicitPair 1 = solution := by
  have ha : curve.paraA = 8 := by norm_num [curve,Conic.paraA]
  have hb : curve.paraB = 15 := by norm_num [curve,Conic.paraB,Conic.eta,sgn]
  have hc : curve.paraC = 102 := by
    rw [Conic.paraC,Conic.paraDen,ha,hb]
    norm_num [curve,Conic.eta,sgn]
  rw [Conic.explicitPair,if_pos parameters.1,Conic.parabolicPair,ha,hb,hc]
  norm_num [curve,solution,Conic.paired,Conic.multiplier,Conic.scale,Conic.det,
    Conic.delta,Conic.alpha,sgn]
end Parabola

namespace Hyperbola
/-- In Example 2 the plus root gives the first pair of (5.6), (5.7) and the minus root the second. -/
theorem explicit_order :
    (curve.explicitPair 1).rescale (Real.sqrt 13/2) = first ∧
    (curve.explicitPair (-1)).rescale (Real.sqrt 13/2) = second := by
  have hs : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
  have ht := parameters.2.2.2.2.1
  have hk : curve.multiplier = -1 := by rw [Conic.multiplier, parameters.2.1]; norm_num [sgn]
  have hg : curve.eta ≠ 0 := by norm_num [curve,Conic.eta]
  have ha : curve.mixedA = 6*Real.sqrt 13/13 := by
    rw [Conic.mixedA,if_pos hg,ht]
    apply (Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (by positivity)).mpr
    norm_num [curve,div_pow,mul_pow,hs]
  have hb : curve.mixedB = 4*Real.sqrt 13/13 := by
    rw [Conic.mixedB,if_pos hg,ht,hk,sgn_neg (by norm_num [curve] : -1*curve.B < 0),neg_neg,one_mul]
    apply (Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (by positivity)).mpr
    norm_num [curve,div_pow,mul_pow,hs]
  have hn : curve.mixedN = 4 := by rw [Conic.mixedN,ha,hb]; nlinarith
  have hl : curve.mixedL = 87*Real.sqrt 13/8 := by
    rw [Conic.mixedL,ht,ha,hb,hk,hn]
    simp only [curve]; ring
  have hu : curve.mixedU = 825/16 := by rw [Conic.mixedU,hn,hk]; norm_num [curve]
  have hh : curve.mixedH = 117/16 := by rw [Conic.mixedH,ht]; norm_num
  have hd : Real.sqrt curve.mixedDisc = 3*Real.sqrt 13/2 := by
    rw [Conic.mixedDisc,hh,hl,hu]
    apply (Real.sqrt_eq_iff_eq_sq (by nlinarith) (by positivity)).mpr
    nlinarith
  have hc (z : ℝ) : curve.mixedC z = (-87+12*z)*Real.sqrt 13/117 := by
    rw [Conic.mixedC,hl,hd,hh]; ring
  have he (z : ℝ) : curve.explicitPair z = curve.mixedPair z := by
    simp [Conic.explicitPair,parameters.1,show curve.B ≠ 0 by norm_num [curve]]
  rw [he,he]
  simp only [Conic.mixedPair,ha,hb,hc,ht,hk]
  simp only [Conic.paired,Conic.scale,Pair.rescale,curve,first,second,div_pow,mul_pow,hs]
  constructor <;> congr 1 <;> nlinarith

end Hyperbola

namespace Ellipse
/-- In Example 3 the leading coefficient e⁴−e² is negative, so the plus root has the smaller constant term.
The plus root z = 1 gives the first pair 𝓕₁ of (5.10), (5.11) and the minus root the second pair 𝓕₂. -/
theorem explicit_order (z : ℝ) :
    (curve.explicitPair z).rescale (1/4) = solution (-z*Real.sqrt 7) := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
  have hδ : curve.delta = -9216 := by norm_num [curve,Conic.delta,mul_pow,hs]
  have hdet : curve.det = -1327104 := by
    simp only [curve, Conic.det, Conic.delta, Conic.alpha, mul_pow, hs]
    nlinarith
  have hg : curve.eta ≠ 0 := by norm_num [curve,Conic.eta]
  have hk : curve.multiplier = 1 := by rw [Conic.multiplier,hdet]; norm_num [sgn]
  have hB : 0 < curve.B := by unfold curve; dsimp; positivity
  have ha : curve.mixedA = 4*Real.sqrt 3 := by
    rw [Conic.mixedA,if_pos hg,eccentricity_squared]
    apply (Real.sqrt_eq_iff_eq_sq (abs_nonneg _) (by positivity)).mpr
    norm_num [curve,mul_pow,hs]
  have hb : curve.mixedB = -4 := by
    rw [Conic.mixedB,if_pos hg,eccentricity_squared,hk,one_mul,sgn_pos hB]
    norm_num [curve]
  have hn : curve.mixedN = 64 := by rw [Conic.mixedN,ha,hb]; nlinarith
  have hl : curve.mixedL = 63/32 := by
    rw [Conic.mixedL,eccentricity_squared,ha,hb,hk,hn]
    simp only [curve]; nlinarith
  have hu : curve.mixedU = 9153/16 := by
    rw [Conic.mixedU,hn,hk]
    norm_num [curve,mul_pow,hs]
  have hh : curve.mixedH = -63/256 := by rw [Conic.mixedH,eccentricity_squared]; norm_num
  have hd : Real.sqrt curve.mixedDisc = 9*Real.sqrt 7 := by
    rw [Conic.mixedDisc,hh,hl,hu]
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr
    nlinarith
  have hc : curve.mixedC z = 4-128*z*Real.sqrt 7/7 := by
    rw [Conic.mixedC,hl,hd,hh]; ring
  rw [Conic.explicitPair,if_neg (by rw [hδ]; norm_num),if_neg hB.ne']
  simp only [Conic.mixedPair,ha,hb,hc,eccentricity_squared,hk]
  simp only [Conic.paired,Conic.scale,Pair.rescale,curve,solution,mul_pow,hs]
  congr 1 <;> ring
end Ellipse

end GeneralConic.Examples
