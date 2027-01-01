import GeneralConic.MixedAxes

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- The three coefficients of (4.6) when there is a cross term. -/
def mixedN := q.mixedA^2+q.mixedB^2
def mixedH := q.eccSq^2-q.eccSq
def mixedL := q.multiplier*q.eccSq*(q.mixedA*q.D+q.mixedB*q.E)/q.mixedN
def mixedU := (q.D^2+q.E^2)/(4*q.mixedN)-q.multiplier*q.F
def mixedDisc := q.mixedL^2-4*q.mixedH*q.mixedU
def mixedC (z : ℝ) := (-q.mixedL+z*Real.sqrt q.mixedDisc)/(2*q.mixedH)

/-- z = 1 and z = −1 stand for the upper and the lower sign. The focus and the directrix share the same constant term. -/
def mixedPair (z : ℝ) :=
  (q.scale q.multiplier).paired q.mixedA q.mixedB q.eccSq (q.mixedC z)

private theorem mixed_coefficients (hd : q.det ≠ 0) (hn : q.mixedN ≠ 0) :
    quadA q.mixedA q.mixedB q.eccSq = 4*q.mixedN*q.mixedH ∧
    (q.scale q.multiplier).quadB q.mixedA q.mixedB q.eccSq = 4*q.mixedN*q.mixedL ∧
    (q.scale q.multiplier).quadC q.mixedA q.mixedB = 4*q.mixedN*q.mixedU := by
  refine ⟨rfl,?_,?_⟩
  · simp only [quadB,scale,mixedL]
    field_simp [hn]
    ring
  · simp only [quadC,scale,mul_pow,q.multiplier_unit hd,one_mul,mixedU]
    rw [mul_sub,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hn)]
    unfold mixedN
    ring

theorem mixed_root_domain (hd : q.det ≠ 0) (hp : q.HasPoint) (hb : q.B ≠ 0)
    (hΔ : q.delta ≠ 0) : 0 < q.mixedN ∧ q.mixedH ≠ 0 ∧ 0 < q.mixedDisc := by
  have h := q.mixed_axes hd hp hb
  have hn : 0 < q.mixedN := h.normal
  have ht : q.eccSq ≠ 1 := by
    intro hz
    have he := (q.scale q.multiplier).axis_delta h
    rw [scale_delta,q.multiplier_unit hd,one_mul,hz,sub_self,mul_zero] at he
    exact hΔ he
  have hg : q.mixedH ≠ 0 := by
    rw [mixedH, sq, ← mul_sub_one]
    exact mul_ne_zero h.positive.ne' (sub_ne_zero.mpr ht)
  obtain ⟨ha,hl,hu⟩ := q.mixed_coefficients hd hn.ne'
  have he := (q.scale q.multiplier).constant_discriminant h
  rw [ha,hl,hu] at he
  have hpos : 0 < (4*q.mixedN)^2*q.mixedDisc := by
    have he' : (4*q.mixedN)^2*q.mixedDisc = -64*q.eccSq*(q.scale q.multiplier).det := by
      unfold mixedDisc
      linear_combination he
    rw [he']
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.positive) (q.normalized_det hd)
  exact ⟨hn,hg,pos_of_mul_pos_right hpos (sq_nonneg _)⟩

theorem mixed_match (hd : q.det ≠ 0) (hp : q.HasPoint) (hb : q.B ≠ 0)
    (hΔ : q.delta ≠ 0) {z : ℝ} (hz : z^2 = 1) :
    (q.mixedPair z).Valid ∧ q.scale q.multiplier = (q.mixedPair z).equation := by
  obtain ⟨hn,hh,hp'⟩ := q.mixed_root_domain hd hp hb hΔ
  obtain ⟨ha,hl,hu⟩ := q.mixed_coefficients hd hn.ne'
  have he : 2*q.mixedH*q.mixedC z+q.mixedL = z*Real.sqrt q.mixedDisc := by
    rw [mixedC,mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hh)]
    ring
  have hs : (2*q.mixedH*q.mixedC z+q.mixedL)^2 = q.mixedL^2-4*q.mixedH*q.mixedU := by
    rw [he,mul_pow,hz,one_mul,Real.sq_sqrt hp'.le]
    rfl
  have hc : (q.scale q.multiplier).constantEq q.mixedA q.mixedB q.eccSq (q.mixedC z) := by
    rw [constantEq,ha,hl,hu]
    apply mul_left_cancel₀ hh
    linear_combination q.mixedN*hs
  have h := q.mixed_axes hd hp hb
  exact ⟨(q.scale q.multiplier).paired_valid h hc (q.normalized_det hd),
    ((q.scale q.multiplier).paired_equation h hc).symm⟩

theorem mixed_formula (hd : q.det ≠ 0) (hp : q.HasPoint) (hb : q.B ≠ 0)
    (hΔ : q.delta ≠ 0) : q.ExactlyTwo (q.mixedPair 1) (q.mixedPair (-1)) := by
  obtain ⟨h1,e1⟩ := q.mixed_match hd hp hb hΔ (by norm_num : (1:ℝ)^2 = 1)
  obtain ⟨h2,e2⟩ := q.mixed_match hd hp hb hΔ (by norm_num : (-1:ℝ)^2 = 1)
  have hk := q.multiplier_ne_zero hd
  apply q.two_of_match hd hp hΔ (q.represents_of_match h1 hk e1)
    (q.represents_of_match h2 hk e2) (e1.symm.trans e2) rfl rfl
  obtain ⟨_,hh,hs⟩ := q.mixed_root_domain hd hp hb hΔ
  change q.mixedC 1 ≠ q.mixedC (-1)
  unfold mixedC
  intro hz
  have he := (div_left_inj' (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hh)).mp hz
  linarith [Real.sqrt_pos.mpr hs]

end GeneralConic.Conic
