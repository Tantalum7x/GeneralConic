import GeneralConic.InvariantTable
import GeneralConic.ExplicitFormula

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- In centered coordinates, a product of two independent real linear forms. C = 0 is allowed. -/
theorem hyperbolic_product (h : 0 < q.delta) :
    ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ x y : ℝ,
      q.eval (x+q.centerX) (y+q.centerY) = (a*x+b*y)*(c*x+d*y)+q.shifted := by
  by_cases hc : q.C = 0
  · have hb : q.B ≠ 0 := by intro hz; simp [delta,hc,hz] at h
    refine ⟨1,0,q.A,q.B,by simpa using hb,fun x y => ?_⟩
    rw [translate _ h.ne',hyperbolic_zero_C _ hc]
    simp
  · let m := (q.B+Real.sqrt q.delta)/(2*q.C)
    let n := (q.B-Real.sqrt q.delta)/(2*q.C)
    have he : m-n ≠ 0 := by
      unfold m n
      rw [← sub_div]
      exact div_ne_zero (by linarith [Real.sqrt_pos.mpr h]) (mul_ne_zero (by norm_num) hc)
    refine ⟨q.C*m,q.C,n,1,?_,fun x y => ?_⟩
    · rw [mul_one,← mul_sub]; exact mul_ne_zero hc he
    · rw [translate _ h.ne',hyperbolic_factors _ h hc]
      unfold m n
      ring

theorem hyperbola_hasPoint (h : 0 < q.delta) : q.HasPoint := by
  obtain ⟨a,b,c,d,hn,he⟩ := q.hyperbolic_product h
  let x := (d+b*q.shifted)/(a*d-b*c)
  let y := (-a*q.shifted-c)/(a*d-b*c)
  have h1 : a*x+b*y = 1 := by unfold x y; field_simp [hn]; ring
  have h2 : c*x+d*y = -q.shifted := by unfold x y; field_simp [hn]; ring
  exact ⟨x+q.centerX,y+q.centerY,by rw [he,h1,h2,one_mul,neg_add_cancel]⟩

theorem hyperbola_two (hd : q.det ≠ 0) (h : 0 < q.delta) :
    q.ExactlyTwo (q.explicitPair 1) (q.explicitPair (-1)) :=
  q.central_formula hd (q.hyperbola_hasPoint h) (q.noncircle_of_delta_nonneg hd h.le) h.ne'

theorem ellipse_two (h : q.delta < 0) (hf : q.A*q.shifted < 0) (hn : q.Noncircle) :
    q.ExactlyTwo (q.explicitPair 1) (q.explicitPair (-1)) := by
  have hd := mt (q.degenerate_central h.ne).mp (right_ne_zero_of_mul hf.ne)
  exact q.central_formula hd (q.elliptic_real h hf) hn h.ne

theorem ellipse_form (h : q.delta < 0) (x y : ℝ) :
    q.eval (x+q.centerX) (y+q.centerY) = 0 ↔
    (2*q.A*x+q.B*y)^2+(Real.sqrt (-q.delta)*y)^2 = -4*q.A*q.shifted := by
  have ha := left_ne_zero_of_mul (q.elliptic_sign h).1.ne'
  rw [translate _ h.ne, mul_pow (Real.sqrt _), Real.sq_sqrt (neg_pos.mpr h).le,
    ← (q.elliptic_definite h x y).1]
  rw [← mul_eq_zero_iff_left (mul_ne_zero (by norm_num : (4:ℝ) ≠ 0) ha)]
  constructor <;> intro e <;> linarith

def complexEval (x y : ℂ) : ℂ :=
  q.A*x^2 + q.B*x*y + q.C*y^2 + q.D*x + q.E*y + q.F

/-- The two imaginary parallel factors are complex conjugates with nonzero imaginary part. -/
def ImaginaryFactors : Prop :=
  ∃ a b c r : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 < r ∧ q.eta ≠ 0 ∧
    ∀ x y : ℂ, 4*(q.eta : ℂ)*q.complexEval x y =
      (a*x+b*y+c+r*Complex.I)*(a*x+b*y+c-r*Complex.I)

theorem imaginary_factors (hq : q.Quadratic) (h : q.delta = 0) (ha : q.alpha = 0)
    (hs : q.smallDelta < 0) : q.ImaginaryFactors := by
  obtain ⟨a,b,c,hn,he,hl⟩ := q.parallel_identity hq h ha
  let r := Real.sqrt (-q.smallDelta)
  have hr : r^2 = -q.smallDelta := Real.sq_sqrt (neg_pos.mpr hs).le
  let g : Conic := ⟨a^2,2*a*b,b^2,2*a*c,2*b*c,c^2+r^2⟩
  have hm : q.scale (4*q.eta) = g := by
    apply eval_ext
    intro x y
    rw [scale_eval,← hl]
    simp only [g,eval,hr]
    ring
  refine ⟨a,b,c,r,hn,Real.sqrt_pos.mpr (neg_pos.mpr hs),he,fun x y => ?_⟩
  calc
    _ = (q.scale (4*q.eta)).complexEval x y := by
      simp only [complexEval,scale,Complex.ofReal_mul,Complex.ofReal_ofNat]
      ring
    _ = _ := by
      rw [hm]
      simp only [g,complexEval,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_ofNat,
        Complex.ofReal_add]
      linear_combination (r:ℂ)^2*Complex.I_sq

/-- The geometric conclusion for each class. In the central branches x and y are measured from the center. -/
def Geometry : Kind → Prop
  | .ellipse => q.HasPoint ∧ 0 < -4*q.A*q.shifted ∧ 2*q.A*Real.sqrt (-q.delta) ≠ 0 ∧
      ∀ x y, q.eval (x+q.centerX) (y+q.centerY) = 0 ↔
        (2*q.A*x+q.B*y)^2+(Real.sqrt (-q.delta)*y)^2 = -4*q.A*q.shifted
  | .imaginaryEllipse => ¬ q.HasPoint
  | .point => ∀ x y, q.eval (x+q.centerX) (y+q.centerY) = 0 ↔ x = 0 ∧ y = 0
  | .parabola => q.UniquePair q.parabolicPair ∧ q.parabolicPair.t = 1
  | .parallel => ∃ a b c r : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ 0 < r ∧ ∀ x y,
      q.eval x y = 0 ↔ a*x+b*y+c = r ∨ a*x+b*y+c = -r
  | .coincident => ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
      ∀ x y, q.eval x y = 0 ↔ a*x+b*y+c = 0
  | .imaginaryParallel => ¬ q.HasPoint ∧ q.ImaginaryFactors
  | .hyperbola => q.shifted ≠ 0 ∧ ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ x y,
      q.eval (x+q.centerX) (y+q.centerY) = 0 ↔ (a*x+b*y)*(c*x+d*y) = -q.shifted
  | .intersecting => ∃ a b c d : ℝ, a*d-b*c ≠ 0 ∧ ∀ x y,
      q.eval (x+q.centerX) (y+q.centerY) = 0 ↔ a*x+b*y = 0 ∨ c*x+d*y = 0

theorem classification_geometry (hq : q.Quadratic) : q.Geometry (q.classify hq) := by
  unfold classify
  rcases lt_trichotomy q.delta 0 with h | h | h
  · rw [if_pos h]
    have ha := left_ne_zero_of_mul (q.elliptic_sign h).1.ne'
    split_ifs with hf hs
    · exact q.elliptic_point h hf
    · exact ⟨q.elliptic_real h hs,by linarith,
        mul_ne_zero (mul_ne_zero (by norm_num) ha) (Real.sqrt_pos.mpr (neg_pos.mpr h)).ne',
        q.ellipse_form h⟩
    · exact q.elliptic_no_points h (lt_of_le_of_ne (not_lt.mp hs) (mul_ne_zero ha hf).symm)
  · rw [if_neg (not_lt.mpr h.ge),if_pos h]
    by_cases ha : q.alpha = 0
    · rw [if_pos ha]
      obtain ⟨a,b,c,hn,h1,h2,h3⟩ := q.parallel_cases hq h ha
      split_ifs with hs hz
      · obtain ⟨r,hr,he⟩ := h1 hs
        exact ⟨a,b,c,r,hn,hr,he⟩
      · exact ⟨a,b,c,hn,h2 hz⟩
      · have ht := lt_of_le_of_ne (not_lt.mp hs) hz
        exact ⟨h3 ht,q.imaginary_factors hq h ha ht⟩
    · rw [if_neg ha]
      exact ⟨q.parabolic_formula (mt (q.degenerate_parabolic h).mp ha) h,rfl⟩
  · rw [if_neg (not_lt.mpr h.le),if_neg h.ne']
    split_ifs with hf
    · exact q.intersecting_lines h hf
    · obtain ⟨a,b,c,d,hn,he⟩ := q.hyperbolic_product h
      refine ⟨hf,a,b,c,d,hn,fun x y => ?_⟩
      rw [he,add_eq_zero_iff_eq_neg]

end GeneralConic.Conic
