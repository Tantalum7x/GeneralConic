import GeneralConic.Completeness

/-! The case without a cross term. First prove the one-dimensional identity along the major or transverse axis, then interchange the two axes.
The directrix uses a unit normal vector; the ratio of the six coefficients is 1/C or 1/A. -/
noncomputable section
namespace GeneralConic

namespace Axis
variable (a b f : ℝ)

def rad := (a-b)*f/(a*b)
def offset := f/a*Real.sqrt (a*b/((a-b)*f))
def t := (b-a)/b

theorem domain (ha : a ≠ 0) (hb : b ≠ 0) (_hf : f ≠ 0)
    (hle : -f/b < -f/a) (hp : 0 < -f/a ∨ 0 < -f/b) :
    0 < rad a b f ∧ (a-b)*f ≠ 0 ∧ 0 < a*b/((a-b)*f) ∧ 0 < t a b := by
  have hj : 0 < -f/a := hp.elim id (fun h => h.trans hle)
  have hr : 0 < rad a b f := by
    have e : rad a b f = -f/a-(-f/b) := by
      unfold rad
      field_simp [ha,hb]
      ring
    rw [e]
    exact sub_pos.mpr hle
  have hn : (a-b)*f ≠ 0 := by
    intro hz
    simp [rad,hz] at hr
  have hi : a*b/((a-b)*f) = (rad a b f)⁻¹ := by rw [rad,inv_div]
  have he : t a b * (-f/a) = rad a b f := by
    unfold t rad
    field_simp [ha,hb]
    ring
  refine ⟨hr,hn,by rw [hi]; exact inv_pos.mpr hr,?_⟩
  exact pos_of_mul_pos_left (he.symm ▸ hr) hj.le

theorem identity (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < rad a b f)
    {z : ℝ} (hz : z^2 = 1) (x y : ℝ) :
    (x-z*Real.sqrt (rad a b f))^2+y^2-(x+z*offset a b f)^2*t a b =
      1/b*(a*x^2+b*y^2+f) := by
  let r := Real.sqrt (rad a b f)
  have hs : r^2 = rad a b f := Real.sq_sqrt hr.le
  have hn : r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have he : offset a b f = f/a/r := by
    rw [offset,show a*b/((a-b)*f) = (rad a b f)⁻¹ by rw [rad,inv_div],
      Real.sqrt_inv,← div_eq_mul_inv]
  have ht : t a b * offset a b f = -r := by
    rw [he,← mul_div_assoc,div_eq_iff hn,neg_mul,← sq,hs]
    unfold rad t
    field_simp [ha,hb]
    ring
  have hc : r^2 - t a b*(offset a b f)^2 = f/b := by
    rw [sq (offset a b f),← mul_assoc,ht,he,neg_mul,mul_div_cancel₀ _ hn,hs]
    unfold rad
    field_simp [ha,hb]
    ring
  change (x-z*r)^2+y^2-(x+z*offset a b f)^2*t a b = _
  calc
    _ = (1-t a b)*x^2+y^2+z^2*(r^2-t a b*(offset a b f)^2) -
        2*x*z*(r+t a b*offset a b f) := by ring
    _ = _ := by
      rw [ht,hc,hz,add_neg_cancel]
      unfold t
      field_simp [hb]
      ring

end Axis

namespace Conic
variable (q : Conic)

def xPair (z : ℝ) : Pair :=
  ⟨1,0,-q.centerX+z*Axis.offset q.A q.C q.shifted,
    q.centerX+z*Real.sqrt (Axis.rad q.A q.C q.shifted),q.centerY,Axis.t q.A q.C⟩
def yPair (z : ℝ) : Pair :=
  ⟨0,1,-q.centerY+z*Axis.offset q.C q.A q.shifted,
    q.centerX,q.centerY+z*Real.sqrt (Axis.rad q.C q.A q.shifted),Axis.t q.C q.A⟩

theorem diagonal_domain (hd : q.det ≠ 0) (hp : q.HasPoint) (h : q.delta ≠ 0)
    (hb : q.B = 0) : q.A ≠ 0 ∧ q.C ≠ 0 ∧ q.shifted ≠ 0 ∧
      (0 < -q.shifted/q.A ∨ 0 < -q.shifted/q.C) := by
  have ha : q.A ≠ 0 := by intro hz; simp [delta,hb,hz] at h
  have hc : q.C ≠ 0 := by intro hz; simp [delta,hb,hz] at h
  have hf := mt (q.degenerate_central h).mpr hd
  refine ⟨ha,hc,hf,?_⟩
  obtain ⟨x,y,hxy⟩ := hp
  have he := q.translate h (x-q.centerX) (y-q.centerY)
  rw [sub_add_cancel,sub_add_cancel,hxy,hb] at he
  have sum : (x-q.centerX)^2/(-q.shifted/q.A)+(y-q.centerY)^2/(-q.shifted/q.C) = 1 := by
    field_simp [ha,hc,hf]
    linarith
  by_contra! hz
  have h1 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (x-q.centerX)) hz.1
  have h2 := div_nonpos_of_nonneg_of_nonpos (sq_nonneg (y-q.centerY)) hz.2
  linarith

theorem centered_diagonal (h : q.delta ≠ 0) (hb : q.B = 0) (x y : ℝ) :
    q.eval x y = q.A*(x-q.centerX)^2+q.C*(y-q.centerY)^2+q.shifted := by
  simpa [hb] using q.translate h (x-q.centerX) (y-q.centerY)

private theorem valid_diagonal {p : Pair} {k : ℝ} (hd : q.det ≠ 0) (hk : k ≠ 0)
    (he : q.scale k = p.equation) (hn : 0 < p.normSq) (ht : 0 < p.t) : q.Represents p := by
  apply q.represents_of_match _ hk he
  refine ⟨hn,ht,fun hz => ?_⟩
  have hg := p.determinant_eq
  rw [← he,scale_det,hz] at hg
  simp [hk,hd] at hg

theorem x_formula (hd : q.det ≠ 0) (hp : q.HasPoint) (h : q.delta ≠ 0)
    (hb : q.B = 0) (hl : -q.shifted/q.C < -q.shifted/q.A) :
    q.ExactlyTwo (q.xPair 1) (q.xPair (-1)) := by
  obtain ⟨ha,hc,hf,hp'⟩ := q.diagonal_domain hd hp h hb
  obtain ⟨hr,_,hs,ht⟩ := Axis.domain _ _ _ ha hc hf hl hp'
  have hm (z : ℝ) (hz : z^2 = 1) : q.scale (1/q.C) = (q.xPair z).equation := by
    apply eval_ext
    intro x y
    rw [scale_eval,centered_diagonal _ h hb,Pair.expand]
    simp only [xPair,Pair.normSq,Pair.line]
    linear_combination -Axis.identity _ _ _ ha hc hr hz (x-q.centerX) (y-q.centerY)
  have h1 := hm 1 (by norm_num)
  have h2 := hm (-1) (by norm_num)
  have hk := div_ne_zero one_ne_zero hc
  apply q.two_of_match hd hp h
    (q.valid_diagonal hd hk h1 (by norm_num [xPair,Pair.normSq]) ht)
    (q.valid_diagonal hd hk h2 (by norm_num [xPair,Pair.normSq]) ht)
    (h1.symm.trans h2) rfl rfl
  have hn : Axis.offset q.A q.C q.shifted ≠ 0 :=
    mul_ne_zero (div_ne_zero hf ha) (Real.sqrt_pos.mpr hs).ne'
  simp only [xPair]
  intro e
  exact hn (by linarith)

theorem y_formula (hd : q.det ≠ 0) (hp : q.HasPoint) (h : q.delta ≠ 0)
    (hb : q.B = 0) (hl : -q.shifted/q.A < -q.shifted/q.C) :
    q.ExactlyTwo (q.yPair 1) (q.yPair (-1)) := by
  obtain ⟨ha,hc,hf,hp'⟩ := q.diagonal_domain hd hp h hb
  obtain ⟨hr,_,hs,ht⟩ := Axis.domain _ _ _ hc ha hf hl hp'.symm
  have hm (z : ℝ) (hz : z^2 = 1) : q.scale (1/q.A) = (q.yPair z).equation := by
    apply eval_ext
    intro x y
    rw [scale_eval,centered_diagonal _ h hb,Pair.expand]
    simp only [yPair,Pair.normSq,Pair.line]
    linear_combination -Axis.identity _ _ _ hc ha hr hz (y-q.centerY) (x-q.centerX)
  have h1 := hm 1 (by norm_num)
  have h2 := hm (-1) (by norm_num)
  have hk := div_ne_zero one_ne_zero ha
  apply q.two_of_match hd hp h
    (q.valid_diagonal hd hk h1 (by norm_num [yPair,Pair.normSq]) ht)
    (q.valid_diagonal hd hk h2 (by norm_num [yPair,Pair.normSq]) ht)
    (h1.symm.trans h2) rfl rfl
  have hn : Axis.offset q.C q.A q.shifted ≠ 0 :=
    mul_ne_zero (div_ne_zero hf hc) (Real.sqrt_pos.mpr hs).ne'
  simp only [yPair]
  intro e
  exact hn (by linarith)

end Conic
end GeneralConic
