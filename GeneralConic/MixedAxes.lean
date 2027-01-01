import GeneralConic.ParabolicFormula

/-! When the cross term is nonzero, recover the normal vector in the three branches of (4.4) and (4.5). -/
noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

def ratio := (2*q.A-q.multiplier*Real.sqrt q.delta)/q.B
def ratioRad := q.multiplier*q.A/(1-q.ratio^2)

def mixedA : ℝ :=
  if q.eta ≠ 0 then Real.sqrt |((q.eccSq-1)*q.A+q.C)/(q.eccSq*(2-q.eccSq))|
  else if q.A = 0 then Real.sqrt |q.B| / 2
  else q.ratio * Real.sqrt q.ratioRad

def mixedB : ℝ :=
  if q.eta ≠ 0 then -sgn (q.multiplier*q.B) *
    Real.sqrt |((q.eccSq-1)*q.C+q.A)/(q.eccSq*(2-q.eccSq))|
  else if q.A = 0 then -q.multiplier*q.B/(2*Real.sqrt |q.B|)
  else Real.sqrt q.ratioRad

private theorem regular_normals {x y t : ℝ} (h : Axes (q.scale q.multiplier) x y t)
    (hd : q.det ≠ 0) (he : q.eta ≠ 0) :
    t*(2-t) ≠ 0 ∧ |((t-1)*q.A+q.C)/(t*(2-t))| = x^2 ∧
      |((t-1)*q.C+q.A)/(t*(2-t))| = y^2 := by
  have hk := q.multiplier_ne_zero hd
  have hA : q.multiplier*q.A = (x^2+y^2)-x^2*t := h.first
  have hC : q.multiplier*q.C = (x^2+y^2)-y^2*t := h.last
  have ht : 2-t ≠ 0 := by
    intro hz
    apply mul_ne_zero hk he
    unfold eta
    linear_combination hA + hC + (x^2+y^2)*hz
  have hn := mul_ne_zero h.positive.ne' ht
  have hm : |q.multiplier| = 1 := by
    rcases sq_eq_one_iff.mp (q.multiplier_unit hd) with e | e <;> simp [e]
  have hx : q.multiplier*(((t-1)*q.A+q.C)/(t*(2-t))) = x^2 := by
    rw [← mul_div_assoc, div_eq_iff hn]
    linear_combination (t-1)*hA + hC
  have hy : q.multiplier*(((t-1)*q.C+q.A)/(t*(2-t))) = y^2 := by
    rw [← mul_div_assoc, div_eq_iff hn]
    linear_combination (t-1)*hC + hA
  exact ⟨hn,by simpa [abs_mul,hm] using congrArg abs hx,
    by simpa [abs_mul,hm] using congrArg abs hy⟩

private theorem rect_data {x y t : ℝ} (h : Axes (q.scale q.multiplier) x y t)
    (he : q.eta = 0) : t = 2 ∧ q.multiplier*q.A = y^2-x^2 ∧ q.multiplier*q.B = -4*x*y := by
  have hz : (x^2+y^2)*(2-t) = 0 := by
    have hη := q.scale_eta q.multiplier
    rw [he,mul_zero,eta,h.first,h.last] at hη
    linarith
  have ht : t = 2 := by linarith [(mul_eq_zero.mp hz).resolve_left h.normal.ne']
  subst t
  change _ ∧ (q.scale q.multiplier).A = _ ∧ (q.scale q.multiplier).B = _
  rw [h.first,h.mixed]
  exact ⟨rfl,by ring,by ring⟩

theorem ratio_domain {x y t : ℝ} (h : Axes (q.scale q.multiplier) x y t)
    (hd : q.det ≠ 0) (he : q.eta = 0) (hb : q.B ≠ 0) (ha : q.A ≠ 0) :
    0 < q.delta ∧ 1-q.ratio^2 ≠ 0 ∧ q.ratioRad = y^2 ∧ 0 < q.ratioRad := by
  obtain ⟨hy,hr⟩ := q.rectangular_ratio hd he hb h
  have hx : x = q.ratio*y := (div_eq_iff hy).mp hr
  have ha' := (q.rect_data h he).2.1
  rw [hx] at ha'
  have hn : 1-q.ratio^2 ≠ 0 := by
    intro hz
    apply mul_ne_zero (q.multiplier_ne_zero hd) ha
    linear_combination ha' + y^2*hz
  have hs : q.ratioRad = y^2 := by
    rw [ratioRad,div_eq_iff hn,ha']
    ring
  have hC : q.C = -q.A := by unfold eta at he; linarith
  refine ⟨?_,hn,hs,hs.symm ▸ sq_pos_of_ne_zero hy⟩
  rw [delta,hC]
  nlinarith [sq_pos_of_ne_zero hb,sq_nonneg q.A]

theorem mixed_axes (hd : q.det ≠ 0) (hp : q.HasPoint) (hb : q.B ≠ 0) :
    Axes (q.scale q.multiplier) q.mixedA q.mixedB q.eccSq := by
  obtain ⟨x,y,h⟩ := q.normalized_axes hd hp (Or.inl hb)
  have hk := q.multiplier_ne_zero hd
  have hn := mul_ne_zero hk hb
  by_cases he : q.eta ≠ 0
  · obtain ⟨_,hx,hy⟩ := q.regular_normals h hd he
    simpa only [mixedA,mixedB,if_pos he,show (q.scale q.multiplier).B = q.multiplier*q.B from rfl,
      if_neg hn] using h.orient hx hy
  · push_neg at he
    obtain ⟨ht,hA,hB⟩ := q.rect_data h he
    by_cases ha : q.A = 0
    · have heq : x^2 = y^2 := by rw [ha,mul_zero] at hA; linarith
      let a := Real.sqrt |q.B| / 2
      have hpos : 0 < a := half_pos (Real.sqrt_pos.mpr (abs_pos.mpr hb))
      have hu := q.multiplier_unit hd
      have hm : |q.B| = 4*x^2 := by
        apply (sq_eq_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 4*x^2)).mp
        rw [sq_abs]
        calc
          _ = (q.multiplier*q.B)^2 := by rw [mul_pow,hu,one_mul]
          _ = _ := by rw [hB,mul_pow,mul_pow,← heq]; ring
      have hx : a^2 = x^2 := by
        unfold a
        rw [div_pow,Real.sq_sqrt (abs_nonneg _),hm]
        ring
      have hy : q.mixedB^2 = y^2 := by
        have hi : q.mixedB = (-q.multiplier*q.B)/(4*a) := by
          simp only [mixedB,ne_eq,he,not_true_eq_false,if_false,if_pos ha,a]
          ring
        rw [hi,div_pow,mul_pow (4:ℝ),hx,show (-q.multiplier*q.B)^2 = (q.multiplier*q.B)^2 by ring]
        rw [hB,div_eq_iff (by rw [← hx]; positivity)]
        ring
      have hm' : q.mixedA*q.mixedB = x*y := by
        simp only [mixedA,mixedB,ne_eq,he,not_true_eq_false,if_false,if_pos ha,neg_mul,hB]
        have hs := (Real.sqrt_pos.mpr (abs_pos.mpr hb)).ne'
        field_simp [hs]
        ring
      have hx' : q.mixedA^2 = x^2 := by simpa [mixedA,he,ha,a] using hx
      refine ⟨by rw [hx',hy]; exact h.normal,h.positive,?_,?_,?_⟩
      · rw [hx',hy,h.first]
      · rw [h.mixed]; linear_combination 2*q.eccSq*hm'
      · rw [hx',hy,h.last]
    · obtain ⟨hy,hr⟩ := q.rectangular_ratio hd he hb h
      have hx : x = q.ratio*y := (div_eq_iff hy).mp hr
      have hs := (q.ratio_domain h hd he hb ha).2.2.1
      have hm : q.mixedB^2 = y^2 := by
        simp [mixedB,he,ha,hs,Real.sqrt_sq_eq_abs]
      have hg : q.mixedA = q.ratio*q.mixedB := by simp [mixedA,mixedB,he,ha]
      have hu : q.mixedA^2 = x^2 := by rw [hg,mul_pow,hm,hx,mul_pow]
      have hv : q.mixedA*q.mixedB = x*y := by rw [hg,hx]; linear_combination q.ratio*hm
      refine ⟨by rw [hu,hm]; exact h.normal,h.positive,?_,?_,?_⟩
      · rw [hu,hm,h.first]
      · rw [h.mixed]; linear_combination 2*q.eccSq*hv
      · rw [hu,hm,h.last]

theorem mixed_domain (hd : q.det ≠ 0) (hp : q.HasPoint) (hb : q.B ≠ 0) :
    (q.eta ≠ 0 → q.eccSq*(2-q.eccSq) ≠ 0) ∧ 0 < Real.sqrt |q.B| ∧
    (q.eta = 0 → q.A ≠ 0 → 0 < q.delta ∧ 1-q.ratio^2 ≠ 0 ∧ 0 < q.ratioRad) := by
  have h := q.mixed_axes hd hp hb
  refine ⟨fun he => (q.regular_normals h hd he).1,Real.sqrt_pos.mpr (abs_pos.mpr hb),?_⟩
  intro he ha
  obtain ⟨h1,h2,_,h3⟩ := q.ratio_domain h hd he hb ha
  exact ⟨h1,h2,h3⟩

end GeneralConic.Conic
