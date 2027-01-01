import GeneralConic.Invariants

noncomputable section
namespace GeneralConic.Pair
variable (p : Pair)

/-- Equation (2.3): the six coefficients collected by powers of x and y. -/
theorem expand (x y : ℝ) :
    p.equation.eval x y =
      p.normSq*((x-p.u)^2 + (y-p.v)^2) - p.t*(p.line x y)^2 := by
  simp only [equation, Conic.eval, line]
  ring

/-- Distances are nonnegative, so passing from the squared equation back to the distance equation adds no points. -/
theorem locus_iff (hp : p.Valid) (x y : ℝ) :
    p.Locus x y ↔ p.equation.eval x y = 0 := by
  have hn := hp.1
  have ht := hp.2.1
  have hs : 0 ≤ (x-p.u)^2 + (y-p.v)^2 := by positivity
  have hr : 0 ≤ |p.line x y| / Real.sqrt p.normSq * Real.sqrt p.t := by positivity
  unfold Locus
  rw [expand, ← sq_eq_sq₀ (Real.sqrt_nonneg _) hr,
      Real.sq_sqrt hs, mul_pow, div_pow, sq_abs, Real.sq_sqrt hn.le, Real.sq_sqrt ht.le]
  rw [div_mul_eq_mul_div, eq_div_iff hn.ne', sub_eq_zero]
  constructor <;> intro h <;> linarith

/-- The coefficient system (2.4)–(2.9) yields a focus and a directrix of the original curve. -/
theorem represents {q : Conic} {k : ℝ} (hp : p.Valid) (hk : k ≠ 0)
    (hm : q.scale k = p.equation) (x y : ℝ) :
    p.Locus x y ↔ q.eval x y = 0 := by
  rw [locus_iff p hp, ← hm, Conic.scale_eval]
  simp [hk]

theorem trace_eq : p.equation.eta = p.normSq * (2-p.t) := by
  simp only [equation, Conic.eta, normSq]
  ring

theorem discriminant_eq : p.equation.delta = 4*p.normSq^2*(p.t-1) := by
  simp only [equation, Conic.delta, normSq]
  ring

theorem rad_eq : p.equation.rad = (p.normSq*p.t)^2 := by
  rw [Conic.rad, discriminant_eq, trace_eq]
  ring

/-- The determinant detects exactly the case in which the focus lies on the directrix. -/
theorem determinant_eq :
    p.equation.det = -(p.normSq^2 * p.t * (p.line p.u p.v)^2) := by
  simp only [Conic.det, Conic.delta, Conic.alpha, equation, line, normSq]
  ring

theorem det_negative (h : p.Valid) : p.equation.det < 0 := by
  rw [determinant_eq]
  exact neg_neg_of_pos (mul_pos (mul_pos (pow_pos h.1 2) h.2.1)
    (sq_pos_of_ne_zero h.2.2))

/-- Equation (4.7). The proportionality factor is normalized to ±1. -/
theorem multiplier_eq {q : Conic} {k : ℝ} (hp : p.Valid)
    (hk : k^2 = 1) (hm : q.scale k = p.equation) :
    k = q.multiplier := by
  have h := p.det_negative hp
  rw [← hm, Conic.scale_det, show k^3 = k by rw [pow_succ, hk, one_mul]] at h
  unfold Conic.multiplier
  rcases sq_eq_one_iff.mp hk with he | he
  · subst k
    rw [one_mul] at h
    rw [sgn_neg h]
    norm_num
  · subst k
    have hd : 0 < q.det := by linarith
    rw [sgn_pos hd]

end GeneralConic.Pair
