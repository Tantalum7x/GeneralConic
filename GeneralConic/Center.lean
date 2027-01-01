import GeneralConic.Invariants

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

def dx (x y : ℝ) : ℝ := 2*q.A*x + q.B*y + q.D
def dy (x y : ℝ) : ℝ := 2*q.C*y + q.B*x + q.E

/-- Solve a linear equation along a null direction of the quadratic form. The construction also works when A or C is zero. -/
theorem parabola_hasPoint (hd : q.det ≠ 0) (h : q.delta = 0) : q.HasPoint := by
  have ha : q.alpha ≠ 0 := mt (q.degenerate_parabolic h).mpr hd
  let r := q.F / (2*q.alpha)
  have he (s : ℝ) :
      q.eval ((2*q.C*q.D-q.B*q.E)*s) ((2*q.A*q.E-q.B*q.D)*s) =
        q.delta*q.alpha*s^2 - s*(2*q.alpha) + q.F := by
    unfold eval delta alpha
    ring
  refine ⟨(2*q.C*q.D-q.B*q.E)*r, (2*q.A*q.E-q.B*q.D)*r, ?_⟩
  rw [he, h, zero_mul, zero_mul, show r*(2*q.alpha) = q.F from
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ha)]
  ring

theorem center_eq (hd : q.delta ≠ 0) :
    q.dx q.centerX q.centerY = 0 ∧ q.dy q.centerX q.centerY = 0 := by
  unfold dx dy centerX centerY
  constructor <;> field_simp [hd] <;> unfold delta <;> ring

/-- The reflection identity of Appendix B. The curve need not have real points. -/
theorem reflection (h k x y : ℝ) :
    q.eval (2*h-x) (2*k-y) - q.eval x y =
      q.dx h k * (2*h-2*x) + q.dy h k * (2*k-2*y) := by
  unfold eval dx dy
  ring

theorem symmetry_iff (h k : ℝ) :
    (∀ x y, q.eval (2*h-x) (2*k-y) = q.eval x y) ↔
      q.dx h k = 0 ∧ q.dy h k = 0 := by
  constructor
  · intro hs
    have hx := q.reflection h k (h-1) k
    have hy := q.reflection h k h (k-1)
    rw [hs] at hx hy
    constructor <;> linarith
  · rintro ⟨hx, hy⟩ x y
    have he := q.reflection h k x y
    rw [hx, hy] at he
    linarith

/-- Equation (3.11). It also holds in the degenerate and the non-real cases. -/
theorem translate (hd : q.delta ≠ 0) (x y : ℝ) :
    q.eval (x+q.centerX) (y+q.centerY) =
      q.A*x^2 + q.B*x*y + q.C*y^2 + q.shifted := by
  unfold eval centerX centerY shifted
  field_simp [hd]
  unfold delta alpha
  ring

/-- Eliminate the constant term at a real point, without eigenvalues. -/
theorem gradient_det {x y : ℝ} (h : q.eval x y = 0) :
    -4*q.det = q.A*(q.dy x y)^2 - q.B*q.dx x y*q.dy x y + q.C*(q.dx x y)^2 := by
  unfold eval at h
  unfold det alpha dx dy delta
  linear_combination (q.B^2 - 4*q.A*q.C) * h

theorem trace_pos (hd : q.det < 0) (hΔ : q.delta ≤ 0) (hp : q.HasPoint) :
    0 < q.eta := by
  obtain ⟨x, y, h⟩ := hp
  have hi : -4*q.det*q.eta =
      (q.C*q.dx x y - q.B/2*q.dy x y)^2 +
      (q.A*q.dy x y - q.B/2*q.dx x y)^2 -
      q.delta/4*((q.dx x y)^2+(q.dy x y)^2) := by
    rw [q.gradient_det h]
    unfold eta delta
    ring
  have ht : 0 ≤ q.eta := by
    have hn : q.delta/4*((q.dx x y)^2+(q.dy x y)^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    by_contra! hh
    have hm := mul_neg_of_pos_of_neg (show 0 < -4*q.det by linarith) hh
    linarith [sq_nonneg (q.C*q.dx x y - q.B/2*q.dy x y),
      sq_nonneg (q.A*q.dy x y - q.B/2*q.dx x y)]
  rcases ht.eq_or_lt with he | he
  · have hr := q.rad_eq
    rw [rad, ← he] at hr
    have hb : q.B = 0 := by nlinarith [sq_nonneg (q.A-q.C)]
    have hac : q.A = q.C := by nlinarith [sq_nonneg (q.A-q.C)]
    unfold eta at he
    have ha : q.A = 0 := by linarith
    have hc : q.C = 0 := by linarith
    simp [det, delta, alpha, ha, hb, hc] at hd
  · exact he

theorem sum_pos (hd : q.det < 0) (hp : q.HasPoint ∨ 0 < q.delta) (hn : q.Noncircle) :
    0 < q.s + q.eta := by
  have hs : 0 < q.s := Real.sqrt_pos.2 (q.rad_pos hn)
  rcases le_or_gt q.delta 0 with he | he
  · exact add_pos hs (q.trace_pos hd he (hp.resolve_right (not_lt.mpr he)))
  · have hh := q.s_sq
    unfold rad at hh
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -q.eta-q.s by linarith)
      (show 0 ≤ -q.eta+q.s by linarith)]

end GeneralConic.Conic
