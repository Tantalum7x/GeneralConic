import Examples.Parabola
import Examples.Hyperbola
import Examples.Ellipse

/-! Method 2 of Section 5. An orthogonal substitution verifies the standard form and the foci and directrices after the inverse transformation. -/
noncomputable section
namespace GeneralConic.Examples

theorem rotation (a b : ℝ) (h : a^2+b^2 = 1) (x y : ℝ) :
    a*(a*x+b*y)-b*(-b*x+a*y) = x ∧ b*(a*x+b*y)+a*(-b*x+a*y) = y ∧
      (a*x+b*y)^2+(-b*x+a*y)^2 = x^2+y^2 := by
  refine ⟨?_,?_,?_⟩
  · linear_combination x*h
  · linear_combination y*h
  · linear_combination (x^2+y^2)*h

namespace Parabola
theorem standard (u v : ℝ) :
    (15/17:ℝ)^2+(-8/17:ℝ)^2 = 1 ∧
    curve.eval ((15*u+8*v)/17) ((-8*u+15*v)/17) = 289*((u+3)^2-4*(v+5)) := by
  constructor
  · norm_num
  · simp only [curve,Conic.eval]; ring

theorem transformed (x y : ℝ) :
    solution.u = (15*(-3)+8*(-4))/17 ∧ solution.v = (-8*(-3)+15*(-4))/17 ∧
    solution.line x y = 17*((8*x+15*y)/17+6) ∧ solution.t = 1 := by
  norm_num [solution,Pair.line]
  ring
end Parabola

namespace Hyperbola
-- Write 1/√13 as √13/13, to avoid clearing radical denominators in every equation.
theorem standard (u v : ℝ) :
    let s := Real.sqrt 13
    (3*s/13)^2+(2*s/13)^2 = 1 ∧
    curve.eval ((3*u-2*v)*s/13) ((2*u+3*v)*s/13) =
      9*(u-29*s/78)^2-4*(v+23*s/52)^2-1 := by
  let s := Real.sqrt 13
  have hs : s^2 = 13 := Real.sq_sqrt (by norm_num)
  change (3*s/13)^2+(2*s/13)^2 = 1 ∧
    curve.eval ((3*u-2*v)*s/13) ((2*u+3*v)*s/13) = _
  constructor
  · nlinarith
  · simp only [curve,Conic.eval]
    ring_nf
    rw [hs]
    ring

theorem transformed (x y : ℝ) :
    let s := Real.sqrt 13
    let u := fun z : ℝ => 29*s/78+z*s/6
    let v := -23*s/52
    second.u = (3*u 1-2*v)*s/13 ∧ second.v = (2*u 1+3*v)*s/13 ∧
    first.u = (3*u (-1)-2*v)*s/13 ∧ first.v = (2*u (-1)+3*v)*s/13 ∧
    second.line x y = s*((3*x+2*y)*s/13-(29*s/78+2*s/39)) ∧
    first.line x y = s*((3*x+2*y)*s/13-(29*s/78-2*s/39)) ∧
    second.t = ((s/6)/(1/3))^2 ∧ first.t = second.t := by
  have hs : (Real.sqrt 13)^2 = 13 := Real.sq_sqrt (by norm_num)
  simp only [first,second,Pair.line]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,trivial⟩
  all_goals
    ring_nf
    rw [hs]
    ring
end Hyperbola

namespace Ellipse
theorem standard (u v : ℝ) :
    let s := Real.sqrt 3
    (1/2:ℝ)^2+(s/2)^2 = 1 ∧
    curve.eval ((u-s*v)/2) ((s*u+v)/2) = 576*((u-s/2)^2/9+(v-1/2)^2/16-1) := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 3)^3 = 3*Real.sqrt 3 := by rw [pow_succ,hs]
  constructor
  · nlinarith
  · simp only [curve,Conic.eval]
    ring_nf
    rw [hs,ht]
    ring

theorem transformed (r : ℝ) (hr : r^2 = 7) (x y : ℝ) :
    let s := Real.sqrt 3
    (solution r).u = (s/2-s*(1/2+r))/2 ∧
    (solution r).v = (s*(s/2)+(1/2+r))/2 ∧
    (solution r).line x y = -2*((y-s*x)/2-(1/2+16*r/7)) ∧
    (solution r).t = (r/4)^2 := by
  have hs : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [solution,Pair.line]
  refine ⟨by ring,by nlinarith,by ring,by nlinarith⟩
end Ellipse

end GeneralConic.Examples
