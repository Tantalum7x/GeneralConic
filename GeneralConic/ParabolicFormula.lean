import GeneralConic.Completeness

noncomputable section
namespace GeneralConic

theorem sign_mul_positive {x y : ℝ} (h : 0 < x) : sgn (x*y) = sgn y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · rw [sgn_neg hy,sgn_neg (mul_neg_of_pos_of_neg h hy)]
  · simp [hy]
  · rw [sgn_pos hy,sgn_pos (mul_pos h hy)]

/-- Once the squares of the normal components are known, the cross term determines the sign of their product. -/
theorem Axes.orient {q : Conic} {x y t u v : ℝ} (h : Axes q x y t)
    (hu : u = x^2) (hv : v = y^2) :
    Axes q (Real.sqrt u) (if q.B = 0 then Real.sqrt v
      else -sgn q.B * Real.sqrt v) t := by
  subst u v
  rw [Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  let b := if q.B = 0 then |y| else -sgn q.B * |y|
  have hb : b^2 = y^2 := by
    unfold b
    rcases lt_trichotomy q.B 0 with hl | hl | hl
    · rw [if_neg hl.ne, sgn_neg hl]; simp
    · rw [if_pos hl,sq_abs]
    · rw [if_neg hl.ne', sgn_pos hl]; simp
  have ht := h.positive
  have hab : |x| * b = x*y := by
    unfold b
    split_ifs with hz
    · have he : x*y = 0 := by
        apply mul_right_cancel₀ ht.ne'
        linarith [h.mixed]
      rw [← abs_mul, he, abs_zero]
    · rcases lt_or_gt_of_ne hz with hn | hn
      · have he : 0 < x*y := by
          by_contra! he
          linarith [mul_nonpos_of_nonpos_of_nonneg he ht.le,h.mixed]
        rw [sgn_neg hn,neg_neg,one_mul,← abs_mul,abs_of_pos he]
      · have he : x*y < 0 := by
          by_contra! he
          linarith [mul_nonneg he ht.le,h.mixed]
        rw [sgn_pos hn,neg_one_mul,mul_neg,← abs_mul,abs_of_neg he,neg_neg]
  change Axes q |x| b t
  refine ⟨by rw [sq_abs,hb]; exact h.normal,ht,?_,?_,?_⟩
  · rw [sq_abs,hb,h.first]
  · rw [h.mixed]
    linear_combination 2*t*hab
  · rw [sq_abs,hb,h.last]

namespace Conic
variable (q : Conic)

def paraA := Real.sqrt |q.C|
def paraB := if q.B = 0 then Real.sqrt |q.A| else -sgn (q.eta*q.B)*Real.sqrt |q.A|
def paraDen := q.paraA*q.D+q.paraB*q.E
def paraC := q.F*(q.paraA^2+q.paraB^2)/q.paraDen -
    (q.D^2+q.E^2)/(4*sgn q.eta*q.paraDen)

/-- Equations (4.1)–(4.3), (4.11) and (4.12). -/
def parabolicPair := (q.scale q.multiplier).paired q.paraA q.paraB 1 q.paraC

theorem parabolic_axes (hd : q.det ≠ 0) (h : q.delta = 0) :
    q.multiplier = sgn q.eta ∧ Axes (q.scale q.multiplier) q.paraA q.paraB 1 := by
  obtain ⟨x,y,ha⟩ := q.normalized_axes hd (q.parabola_hasPoint hd h)
    (q.noncircle_of_delta_nonneg hd h.ge)
  rw [show q.eccSq = 1 by simp [eccSq,h]] at ha
  have hA : q.multiplier*q.A = y^2 := by
    change (q.scale q.multiplier).A = _
    rw [ha.first]; ring
  have hC : q.multiplier*q.C = x^2 := by
    change (q.scale q.multiplier).C = _
    rw [ha.last]; ring
  have ht : 0 < q.multiplier*q.eta := by
    rw [eta,mul_add,hA,hC,add_comm]
    exact ha.normal
  have hu := q.multiplier_unit hd
  have hs : q.multiplier = sgn q.eta := by
    rcases sq_eq_one_iff.mp hu with e | e
    · rw [e,one_mul] at ht
      rw [e,sgn_pos ht]
    · rw [e,neg_one_mul] at ht
      rw [e,sgn_neg (by linarith : q.eta < 0)]
  have hm : |q.multiplier| = 1 := by
    rcases sq_eq_one_iff.mp hu with e | e <;> simp [e]
  have hx : |q.C| = x^2 := by simpa [abs_mul,hm] using congrArg abs hC
  have hy : |q.A| = y^2 := by simpa [abs_mul,hm] using congrArg abs hA
  have he : sgn (q.eta*q.B) = sgn (q.multiplier*q.B) := by
    rw [← sign_mul_positive ht (y := q.multiplier*q.B)]
    congr 1
    linear_combination -q.eta*q.B*hu
  refine ⟨hs,?_⟩
  have hg := ha.orient hx hy
  have hz : (q.scale q.multiplier).B = 0 ↔ q.B = 0 := by
    simp [scale, q.multiplier_ne_zero hd]
  simpa only [paraA,paraB,he,hz, show (q.scale q.multiplier).B = q.multiplier*q.B from rfl,
    mul_eq_zero, q.multiplier_ne_zero hd, false_or] using hg

/-- The denominator is nonzero, and the squared identity holds uniformly, including for B = 0. -/
theorem parabolic_domain (hd : q.det ≠ 0) (h : q.delta = 0) :
    0 < q.paraA^2+q.paraB^2 ∧ sgn q.eta ≠ 0 ∧ q.paraDen ≠ 0 ∧
    q.alpha = -sgn q.eta*q.paraDen^2 := by
  obtain ⟨hs,ha⟩ := q.parabolic_axes hd h
  have hn := (q.scale q.multiplier).parabolic_nonzero ha (q.normalized_det hd)
  have he : q.paraA*(q.scale q.multiplier).D+q.paraB*(q.scale q.multiplier).E =
      q.multiplier*q.paraDen := by simp only [scale,paraDen]; ring
  rw [he] at hn
  refine ⟨ha.normal,hs ▸ q.multiplier_ne_zero hd,right_ne_zero_of_mul hn,?_⟩
  have hi := (q.scale q.multiplier).parabolic_identity ha
  rw [he, mul_pow,q.multiplier_unit hd,one_mul] at hi
  have hα : (q.scale q.multiplier).alpha = q.multiplier*q.alpha := by
    calc
      _ = q.multiplier^3*q.alpha := by simp only [scale,alpha]; ring
      _ = _ := by rw [pow_succ,q.multiplier_unit hd,one_mul]
  rw [hα] at hi
  rw [← hs]
  apply mul_left_cancel₀ (q.multiplier_ne_zero hd)
  rw [hi,← mul_assoc,mul_neg,← sq,q.multiplier_unit hd,neg_one_mul]

theorem parabolic_formula (hd : q.det ≠ 0) (h : q.delta = 0) :
    q.UniquePair q.parabolicPair := by
  obtain ⟨hs,ha⟩ := q.parabolic_axes hd h
  have hn := (q.parabolic_domain hd h).2.2.1
  have hk := q.multiplier_ne_zero hd
  have hc : (q.scale q.multiplier).constantEq q.paraA q.paraB 1 q.paraC := by
    have he := (q.scale q.multiplier).parabolic_constant ha (q.normalized_det hd)
    have hd' : q.paraA*(q.scale q.multiplier).D+q.paraB*(q.scale q.multiplier).E =
        q.multiplier*q.paraDen := by simp only [scale,paraDen]; ring
    rw [hd'] at he
    convert he using 1
    simp only [paraC,scale,← hs,mul_pow,q.multiplier_unit hd,one_mul]
    field_simp [hk,hn]
    ring
  exact q.unique_of_match hd (q.parabola_hasPoint hd h)
    (q.represents_of_match ((q.scale q.multiplier).paired_valid ha hc (q.normalized_det hd))
      hk ((q.scale q.multiplier).paired_equation ha hc).symm) rfl

end Conic
end GeneralConic
