import GeneralConic

noncomputable section
namespace GeneralConic.Examples.Hyperbola

def curve : Conic := ⟨5, 12, 0, -13, -24, 5⟩
/-- The first pair l₁, 𝓕₁ of (5.6), (5.7), from the plus root c₁ of the constant-term equation. -/
def first : Pair := ⟨3, 2, -25/6, 3/2, -11/12, 13/4⟩
/-- The second pair l₂, 𝓕₂ of (5.6), (5.7), from the minus root c₂. -/
def second : Pair := ⟨3, 2, -11/2, 5/2, -1/4, 13/4⟩

/-- Equations (5.6) and (5.7) use normalized directrices, so the proportionality factor changes accordingly. -/
theorem matching : curve.scale (-13/4) = first.equation ∧
    curve.scale (-13/4) = second.equation := by
  norm_num [curve, first, second, Conic.scale, Pair.equation, Pair.normSq]

theorem geometry (x y : ℝ) :
    (first.Locus x y ↔ curve.eval x y = 0) ∧ (second.Locus x y ↔ curve.eval x y = 0) := by
  have h1 : first.Valid := by norm_num [first, Pair.Valid, Pair.normSq, Pair.line]
  have h2 : second.Valid := by norm_num [second, Pair.Valid, Pair.normSq, Pair.line]
  exact ⟨first.represents h1 (by norm_num : (-13/4 : ℝ) ≠ 0) matching.1 x y,
    second.represents h2 (by norm_num : (-13/4 : ℝ) ≠ 0) matching.2 x y⟩

theorem quadratic : curve.Quadratic := by norm_num [curve, Conic.Quadratic]

theorem parameters :
    curve.delta = 144 ∧ curve.det = 36 ∧ curve.mu = 1 ∧ curve.classify quadratic = .hyperbola ∧
    curve.eccSq = 13/4 ∧ curve.conjugate.eccSq = 13/9 := by
  have hs : Real.sqrt 169 = 13 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 169) (by norm_num : (0 : ℝ) ≤ 13)]
    norm_num
  norm_num [curve, Conic.delta, Conic.det, Conic.alpha, Conic.mu, sgn, Conic.eta,
    Conic.classify, Conic.conjugate, Conic.shifted, Conic.eccSq, Conic.s, Conic.rad, hs]

/-- After normalization, c₁ and c₂ of Section 5.2 are the constant terms of the first and the second pair, in agreement with the subscripts of the directrices and foci. -/
theorem constants_order :
    (-25*Real.sqrt 13/39)*(Real.sqrt 13/2) = first.c ∧
    (-11*Real.sqrt 13/13)*(Real.sqrt 13/2) = second.c := by
  have h : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
  simp only [first, second]
  constructor <;> nlinarith

end GeneralConic.Examples.Hyperbola
