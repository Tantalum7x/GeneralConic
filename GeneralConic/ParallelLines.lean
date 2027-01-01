import GeneralConic.Classification

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- A single real linear form for the parallel type, with nonzero normal vector. -/
theorem parallel_identity (hq : q.Quadratic) (hd : q.delta = 0) (ha : q.alpha = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      q.eta ≠ 0 ∧ ∀ x y : ℝ, (a*x+b*y+c)^2 - q.smallDelta = 4*q.eta*q.eval x y := by
  have hb : q.B^2 = 4*q.A*q.C := sub_eq_zero.mp hd
  have hη : q.eta ≠ 0 := by
    intro hz
    have hr := q.rad_eq
    rw [rad, hd, hz] at hr
    have hB : q.B = 0 := by nlinarith [sq_nonneg (q.A-q.C)]
    have he : q.A = q.C := by nlinarith [sq_nonneg (q.A-q.C)]
    unfold eta at hz
    have hA : q.A = 0 := by linarith
    have hC : q.C = 0 := by linarith
    simp [Quadratic, hA, hB, hC] at hq
  have hid (x y : ℝ) :
      (q.dx x y)^2 + (q.dy x y)^2 - q.smallDelta = 4*q.eta*q.eval x y := by
    obtain ⟨h1,h2⟩ := q.parallel_squares hd ha x y
    rw [q.sum_small]
    unfold dx dy eta
    linear_combination -h1 - h2
  by_cases hA : q.A = 0
  · have hB : q.B = 0 := by rw [hA] at hb; nlinarith
    have hC : q.C ≠ 0 := by simpa [Quadratic, hA, hB] using hq
    have hD : q.D = 0 := by simpa [alpha, hA, hB, hC] using ha
    refine ⟨0, 2*q.C, q.E, Or.inr (mul_ne_zero (by norm_num) hC), hη, ?_⟩
    intro x y
    rw [← hid]
    simp [dx, dy, hA, hB, hD]
  · let r := q.B/(2*q.A)
    let m := Real.sqrt (1+r^2)
    have hm : 0 < m := Real.sqrt_pos.2 (by positivity)
    have hm2 : m^2 = 1+r^2 := Real.sq_sqrt (by positivity)
    have he := (q.parallel_relation hd ha).1
    have hprop (x y : ℝ) : q.dy x y = r*q.dx x y := by
      unfold dx dy r
      rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hA)]
      linear_combination he - y*hb
    refine ⟨m*(2*q.A),m*q.B,m*q.D,Or.inl
      (mul_ne_zero hm.ne' (mul_ne_zero (by norm_num) hA)), hη, ?_⟩
    intro x y
    have hlin : m*(2*q.A)*x+m*q.B*y+m*q.D = m*q.dx x y := by unfold dx; ring
    have hm3 : (m*q.dx x y)^2 = (q.dx x y)^2 + (r*q.dx x y)^2 := by
      rw [mul_pow, hm2]
      ring
    rw [← hid, hprop, hlin, hm3]

theorem parallel_form (hq : q.Quadratic) (hd : q.delta = 0) (ha : q.alpha = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x y : ℝ, q.eval x y = 0 ↔ (a*x+b*y+c)^2 = q.smallDelta := by
  obtain ⟨a,b,c,hn,he,h⟩ := q.parallel_identity hq hd ha
  refine ⟨a,b,c,hn,fun x y => ?_⟩
  rw [← sub_eq_zero (a := (a*x+b*y+c)^2), h]
  simp [he]

/-- Two parallel lines when the discriminant quantity is positive and a double line when it is zero.
When it is negative, nonnegativity of real squares rules out every real point. -/
theorem parallel_cases (hq : q.Quadratic) (hd : q.delta = 0) (ha : q.alpha = 0) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      (0 < q.smallDelta → ∃ r : ℝ, 0 < r ∧ ∀ x y,
        q.eval x y = 0 ↔ a*x+b*y+c = r ∨ a*x+b*y+c = -r) ∧
      (q.smallDelta = 0 → ∀ x y, q.eval x y = 0 ↔ a*x+b*y+c = 0) ∧
      (q.smallDelta < 0 → ¬ q.HasPoint) := by
  obtain ⟨a,b,c,hn,hf⟩ := q.parallel_form hq hd ha
  refine ⟨a,b,c,hn,?_,?_,?_⟩
  · intro hp
    refine ⟨Real.sqrt q.smallDelta, Real.sqrt_pos.2 hp, ?_⟩
    intro x y
    rw [hf]
    have he := Real.sq_sqrt hp.le
    constructor
    · intro hz
      have hmul : (a*x+b*y+c-Real.sqrt q.smallDelta) *
          (a*x+b*y+c+Real.sqrt q.smallDelta) = 0 := by
        linear_combination hz - he
      rcases mul_eq_zero.mp hmul with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> nlinarith
  · intro hz x y
    rw [hf, hz, sq_eq_zero_iff]
  · rintro hneg ⟨x,y,h⟩
    have h0 := (hf x y).mp h
    linarith [sq_nonneg (a*x+b*y+c)]

end GeneralConic.Conic
