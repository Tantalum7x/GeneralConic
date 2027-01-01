import Examples.Parabola
import Examples.Hyperbola
import Examples.Ellipse

/-! Substitution of the examples into Method 3 of Section 5. Only the numerical identities that are used are checked; no statement of the external reference is assumed.
In reference [13], Δ denotes the 3×3 determinant, and d is what this project calls delta. -/
noncomputable section
namespace GeneralConic.Examples

private theorem sqrt_value {x y : ℝ} (h : 0 ≤ y) (e : x = y^2) : Real.sqrt x = y := by
  rw [e,Real.sqrt_sq h]

namespace Parabola
theorem radical_check (x : ℝ) :
    solution.u = -5+Real.sqrt ((225-64-289)/(2*(-289))) ∧
    solution.v = -3+Real.sqrt ((64-225-289)/(2*(-289))) ∧
    (-240:ℝ)/450*x+((450*(-3)-(-240)*(-5))/450-Real.sqrt (2*(-289)/(-289-225+64))) =
      -(8*x+102)/15 ∧
    8*solution.u+15*solution.v+68 = 0 ∧
    |8*solution.u+15*solution.v+136| / 17 = 4 := by
  have h1 : Real.sqrt ((225-64-289)/(2*(-289))) = 8/17 :=
    sqrt_value (by norm_num) (by norm_num)
  have h2 : Real.sqrt ((64-225-289)/(2*(-289))) = 15/17 :=
    sqrt_value (by norm_num) (by norm_num)
  have h3 : Real.sqrt (2*(-289)/(-289-225+64)) = 17/15 :=
    sqrt_value (by norm_num) (by norm_num)
  rw [h1,h2,h3]
  norm_num [solution]
  ring
end Parabola

namespace Hyperbola
/-- Theorems 5(ii), 24(i) and 25(i) of reference [13], with both signs of the hyperbola example substituted together. -/
theorem radical_check :
    let fx := 2*Real.sqrt (2*(5+13)*36)/144
    let fy := 2*Real.sqrt (2*(-5+13)*36)/144
    let dc := 2/(5+13)*Real.sqrt (2*36/(-5+13))
    second.t = 2*13/(-5+13) ∧
    (second.u,second.v) = (2+fx,-7/12+fy) ∧ (first.u,first.v) = (2-fx,-7/12-fy) ∧
    Real.sqrt ((5+13)/(-5+13)) = 3/2 ∧
    -second.c/2 = -7/12+3+dc ∧ -first.c/2 = -7/12+3-dc := by
  have hx : Real.sqrt (2*(5+13)*36) = 36 := sqrt_value (by norm_num) (by norm_num)
  have hy : Real.sqrt (2*(-5+13)*36) = 24 := sqrt_value (by norm_num) (by norm_num)
  have hs : Real.sqrt ((5+13)/(-5+13)) = 3/2 := sqrt_value (by norm_num) (by norm_num)
  have hd : Real.sqrt (2*36/(-5+13)) = 3 := sqrt_value (by norm_num) (by norm_num)
  simp only [first,second,hx,hy,hs,hd]
  norm_num
end Hyperbola

namespace Ellipse
/-- The squared length of the offset from the center, computed from the radical printed in Theorem 16(i) of the web version of [13]. -/
def printedOffsetSq : ℝ :=
  (Real.sqrt (2*(43-57-28)*(-1327104))/(-9216))^2+
  (Real.sqrt (2*(57-43-28)*(-1327104))/(-9216))^2

theorem offset_check (r : ℝ) (hr : r^2 = 7) :
    printedOffsetSq = 7/4 ∧ (solution r).u^2+((solution r).v-1)^2 = 7 ∧
    printedOffsetSq ≠ (solution r).u^2+((solution r).v-1)^2 := by
  have hp : printedOffsetSq = 7/4 := by
    unfold printedOffsetSq
    rw [div_pow,div_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
    norm_num
  have he : (solution r).u^2+((solution r).v-1)^2 = 7 := by
    have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [solution,div_pow,mul_pow,neg_sq,h3,hr]
    nlinarith
  exact ⟨hp,he,by rw [hp,he]; norm_num⟩

/-- With the factor in front of both radicals taken as 2 and the center (0,1). This identity is the result of an independent recomputation. -/
theorem radical_check (z : ℝ) :
    let s := Real.sqrt 7
    let fx := 2*Real.sqrt (2*(43-57-28)*(-1327104))/(-9216)
    let fy := 2*Real.sqrt (2*(57-43-28)*(-1327104))/(-9216)
    let dc := 2/(100-28)*Real.sqrt (2*(-1327104)/(57-43-28))
    (solution (z*s)).t = 2*28/(100+28) ∧
    (solution (z*s)).u = z*fx ∧ (solution (z*s)).v = 1-z*fy ∧
    Real.sqrt ((57-43+28)/(43-57+28)) = Real.sqrt 3 ∧ (solution (z*s)).c = 1+z*dc := by
  have h3 : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
  have h7 : (Real.sqrt 7)^2 = 7 := Real.sq_sqrt (by norm_num)
  have hx : Real.sqrt (2*(43-57-28)*(-1327104)) = 2304*Real.sqrt 3*Real.sqrt 7 :=
    sqrt_value (by positivity) (by rw [mul_pow,mul_pow,h3,h7]; norm_num)
  have hy : Real.sqrt (2*(57-43-28)*(-1327104)) = 2304*Real.sqrt 7 :=
    sqrt_value (by positivity) (by rw [mul_pow,h7]; norm_num)
  have hc : Real.sqrt (2*(-1327104)/(57-43-28)) = 1152*Real.sqrt 7/7 :=
    sqrt_value (by positivity) (by rw [div_pow,mul_pow,h7]; norm_num)
  simp only [solution,hx,hy,hc]
  refine ⟨by norm_num,by ring,by ring,?_,by ring⟩
  congr 1
  norm_num
end Ellipse

end GeneralConic.Examples
