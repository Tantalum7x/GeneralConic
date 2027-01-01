import GeneralConic.Branches
import GeneralConic.Proportionality

/-! Directrix equations that differ by a nonzero multiple are regarded as the same directrix. -/
noncomputable section
namespace GeneralConic
namespace Pair
variable (p r : Pair)

def rescale (w : ℝ) : Pair :=
  { p with a := w*p.a, b := w*p.b, c := w*p.c }

def Same : Prop := ∃ w : ℝ, w ≠ 0 ∧ p.rescale w = r

theorem same_refl : p.Same p := ⟨1, one_ne_zero, by simp [rescale]⟩

theorem rescale_twice (w z : ℝ) : (p.rescale w).rescale z = p.rescale (z*w) := by
  simp [rescale, mul_assoc]

theorem same_symm (h : p.Same r) : r.Same p := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w⁻¹,inv_ne_zero hw,by rw [rescale_twice, inv_mul_cancel₀ hw]; simp [rescale]⟩

theorem same_trans {s : Pair} (h : p.Same r) (g : r.Same s) : p.Same s := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨z,hz,rfl⟩ := g
  exact ⟨z*w,mul_ne_zero hz hw,(p.rescale_twice w z).symm⟩

theorem same_geometry (h : p.Same r) :
    p.u = r.u ∧ p.v = r.v ∧ p.t = r.t ∧ ∀ x y, p.line x y = 0 ↔ r.line x y = 0 := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨rfl,rfl,rfl,fun x y => ?_⟩
  have he : (p.rescale w).line x y = w*p.line x y := by simp only [line,rescale]; ring
  rw [he, mul_eq_zero]
  simp [hw]

theorem rescale_equation (w : ℝ) :
    (p.rescale w).equation = p.equation.scale (w^2) := by
  apply Conic.eval_ext
  intro x y
  rw [expand, Conic.scale_eval, expand]
  simp only [rescale, normSq, line]
  ring

theorem rescale_valid {w : ℝ} (hw : w ≠ 0) (hp : p.Valid) : (p.rescale w).Valid := by
  have hn : (p.rescale w).normSq = w^2*p.normSq := by simp only [normSq,rescale]; ring
  refine ⟨by rw [hn]; exact mul_pos (sq_pos_of_ne_zero hw) hp.1, hp.2.1, ?_⟩
  change (p.rescale w).line p.u p.v ≠ 0
  exact mt ((p.same_geometry _ ⟨w,hw,rfl⟩).2.2.2 _ _).mpr hp.2.2

theorem axes (hp : p.Valid) : Axes p.equation p.a p.b p.t :=
  ⟨hp.1,hp.2.1,rfl,rfl,rfl⟩

theorem constant_spec : p.equation.constantEq p.a p.b p.t p.c := by
  simp only [Conic.constantEq, Conic.quadA, Conic.quadB, Conic.quadC, equation, normSq]
  ring

theorem recover (hp : p.Valid) : p.equation.paired p.a p.b p.t p.c = p := by
  have hn : p.a^2+p.b^2 ≠ 0 := hp.1.ne'
  simp only [Conic.paired, equation, normSq]
  congr 1 <;> apply (div_eq_iff hn).mpr <;> ring

private theorem equal_normals (hp : p.Valid) (hr : r.Valid) (he : p.equation = r.equation)
    (ht : p.t = r.t) : p.a = r.a ∧ p.b = r.b ∨ p.a = -r.a ∧ p.b = -r.b := by
  have hs := congrArg Conic.s he
  rw [Conic.s, Conic.s, p.rad_eq, r.rad_eq, Real.sqrt_sq (mul_pos hp.1 hp.2.1).le,
    Real.sqrt_sq (mul_pos hr.1 hr.2.1).le, ht] at hs
  have hn := mul_right_cancel₀ hr.2.1.ne' hs
  have hA := congrArg Conic.A he
  have hB := congrArg Conic.B he
  have hC := congrArg Conic.C he
  simp only [equation, ht, hn] at hA hB hC
  have ha : p.a^2 = r.a^2 := mul_right_cancel₀ hr.2.1.ne' (by linarith)
  have hb : p.b^2 = r.b^2 := mul_right_cancel₀ hr.2.1.ne' (by linarith)
  have hab : p.a*p.b = r.a*r.b := mul_right_cancel₀ hr.2.1.ne' (by linarith)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h | h <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with g | g
  · exact Or.inl ⟨h,g⟩
  · rw [h,g] at hab
    rcases mul_eq_zero.mp (show r.a*r.b = 0 by linarith) with z | z
    · right; simp [h,g,z]
    · left; simp [h,g,z]
  · rw [h,g] at hab
    rcases mul_eq_zero.mp (show r.a*r.b = 0 by linarith) with z | z
    · left; simp [h,g,z]
    · right; simp [h,g,z]
  · exact Or.inr ⟨h,g⟩

end Pair

namespace Conic
variable (q : Conic)

/-- Keep both validity and the unsquared distance definition. -/
def Represents (p : Pair) : Prop := p.Valid ∧ ∀ x y, p.Locus x y ↔ q.eval x y = 0

theorem represents_of_match {p : Pair} {k : ℝ} (hp : p.Valid)
    (hk : k ≠ 0) (he : q.scale k = p.equation) : q.Represents p :=
  ⟨hp,p.represents hp hk he⟩

/-- First bring the coefficient-matching factor of an arbitrary solution to the same value, then remove the overall sign of the normal vector. -/
theorem align {p r : Pair} (hd : q.det ≠ 0) (hx : q.HasPoint)
    (hp : q.Represents p) (hr : q.Represents r) :
    ∃ c : ℝ, p.equation.constantEq p.a p.b p.t c ∧
      r.Same (p.equation.paired p.a p.b p.t c) := by
  have hzero (s : Pair) (h : q.Represents s) (x y : ℝ) :
      s.equation.eval x y = 0 ↔ q.eval x y = 0 :=
    (s.locus_iff h.1 x y).symm.trans (h.2 x y)
  have hrx : r.equation.HasPoint := by
    obtain ⟨x,y,h⟩ := hx
    exact ⟨x,y,(hzero r hr x y).mpr h⟩
  obtain ⟨k,_,he⟩ := r.equation.proportional_of_same_zeros p.equation
    (r.det_negative hr.1).ne hrx (fun x y => (hzero r hr x y).trans (hzero p hp x y).symm)
  have hk : 0 < k := by
    have hh := p.det_negative hp.1
    rw [← he, scale_det] at hh
    by_contra! hz
    have hn : k^3 ≤ 0 := by rw [pow_succ]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hz
    exact (not_le_of_gt hh) (mul_nonneg_of_nonpos_of_nonpos hn (r.det_negative hr.1).le)
  have ht : p.t = r.t :=
    (q.eccSq_of_locus p hd hx hp.1 hp.2).symm.trans (q.eccSq_of_locus r hd hx hr.1 hr.2)
  have hw : ∃ w : ℝ, w ≠ 0 ∧ w^2 = k ∧ p.a = w*r.a ∧ p.b = w*r.b := by
    have hn := (Real.sqrt_pos.mpr hk).ne'
    have hs := Real.sq_sqrt hk.le
    have hm : p.equation = (r.rescale (Real.sqrt k)).equation := by
      rw [Pair.rescale_equation, hs, he]
    rcases p.equal_normals _ hp.1 (r.rescale_valid hn hr.1) hm ht with h | h
    · exact ⟨_,hn,hs,h⟩
    · refine ⟨-Real.sqrt k,neg_ne_zero.mpr hn,by rw [neg_sq,hs],?_⟩
      simpa only [Pair.rescale, neg_mul] using h
  obtain ⟨w,hw,hs,ha,hb⟩ := hw
  let s := r.rescale w
  have hm : p.equation = s.equation := by rw [show s = r.rescale w from rfl, Pair.rescale_equation, hs, he]
  have ha' : p.a = s.a := ha
  have hb' : p.b = s.b := hb
  have ht' : p.t = s.t := ht
  refine ⟨s.c,?_⟩
  rw [hm,ha',hb',ht',s.recover (r.rescale_valid hw hr.1)]
  exact ⟨s.constant_spec,w,hw,rfl⟩

end Conic
end GeneralConic
