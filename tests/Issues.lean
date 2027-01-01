import Examples

/-! Three intermediate steps of an earlier draft of the paper needed correction, and the paper now uses corrected forms.
For each, the counterexample to the old form is kept and the current form is checked. -/
namespace GeneralConic.Tests

/- Section 4.2 with y²+x=0. The earlier squared identity involving σ fails when B=0. -/
example : let q : Conic := ⟨0,0,1,1,0,0⟩
          q.delta = 0 ∧ q.det ≠ 0 ∧
          q.alpha ≠ -sgn q.eta * (Real.sqrt |q.A| * q.E -
            sgn (q.eta*q.B) * Real.sqrt |q.C| * q.D)^2 := by
  norm_num [Conic.delta, Conic.eta, Conic.alpha, Conic.det, sgn]

/- The paper now uses (aD+bE)² = −λα, which holds on the same curve. Here a = 1, b = 0, λ = 1. -/
example : let q : Conic := ⟨0,0,1,1,0,0⟩
          ((1 : ℝ)*q.D+0*q.E)^2 = -1*q.alpha :=
  Conic.parabolic_square _ (by norm_num) (by norm_num) (by norm_num)

/- Case 2 of Appendix A with x y + y² = 0. The two sides of the earlier factorization differ at (1,1). -/
example : (0 : ℝ)*1^2 + 1*1*1 + 1*1^2 ≠ 1*(1-1*1)*(1-0*1) := by norm_num

/- The paper now takes m, n = (−B ± √Δ)/(2C), here 0 and −1, and the two sides agree at (1,1). -/
example : (0 : ℝ)*1^2 + 1*1*1 + 1*1^2 = 1*(1-0*1)*(1-(-1)*1) := by norm_num

/- The two constant terms of Example 2 differ, so the order of the subscripts is meaningful. In the paper c₁, l₁, 𝓕₁ all belong to the plus root. -/
example : Examples.Hyperbola.first.c ≠ Examples.Hyperbola.second.c := by
  norm_num [Examples.Hyperbola.first, Examples.Hyperbola.second]

example : (Examples.Hyperbola.curve.explicitPair 1).rescale (Real.sqrt 13/2) =
    Examples.Hyperbola.first := Examples.Hyperbola.explicit_order.1

end GeneralConic.Tests
