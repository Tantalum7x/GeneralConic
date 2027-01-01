import GeneralConic.Directrix
import GeneralConic.Eccentricity
import GeneralConic.Classification

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

private theorem divided_sum (x y S : ℝ) (hn : S ≠ 0) :
    S*((x/S)^2+(y/S)^2) = (x^2+y^2)/S := by
  field_simp [hn]
  ring

/-- Equations (4.16) and (4.17). The focus and the directrix share the same constant term c. -/
def paired (a b t c : ℝ) : Pair :=
  ⟨a, b, c, -(q.D/2+a*c*t)/(a^2+b^2), -(q.E/2+b*c*t)/(a^2+b^2), t⟩

theorem paired_equation {a b t c : ℝ} (h : Axes q a b t)
    (hc : q.constantEq a b t c) : (q.paired a b t c).equation = q := by
  have hn := h.normal.ne'
  have hD : -2*((a^2+b^2)*(-(q.D/2+a*c*t)/(a^2+b^2))+a*c*t) = q.D := by
    field_simp [hn]
    ring
  have hE : -2*((a^2+b^2)*(-(q.E/2+b*c*t)/(a^2+b^2))+b*c*t) = q.E := by
    field_simp [hn]
    ring
  have hF : (a^2+b^2)*((-(q.D/2+a*c*t)/(a^2+b^2))^2 +
      (-(q.E/2+b*c*t)/(a^2+b^2))^2) - c^2*t = q.F := by
    unfold constantEq quadA quadB quadC at hc
    rw [divided_sum _ _ _ hn, sub_eq_iff_eq_add, div_eq_iff hn]
    linarith
  simp only [paired, Pair.equation, Pair.normSq]
  rw [h.first.symm, h.mixed.symm, h.last.symm, hD, hE, hF]

theorem paired_valid {a b t c : ℝ} (h : Axes q a b t)
    (hc : q.constantEq a b t c) (hd : q.det < 0) : (q.paired a b t c).Valid := by
  refine ⟨h.normal, h.positive, ?_⟩
  intro hz
  have he := (q.paired a b t c).determinant_eq
  rw [q.paired_equation h hc, hz] at he
  simp at he
  exact hd.ne he

theorem exists_normalized_pair (hd : q.det < 0) (hp : q.HasPoint ∨ 0 < q.delta) (hn : q.Noncircle) :
    ∃ p : Pair, p.Valid ∧ p.equation = q := by
  obtain ⟨a,b,t,h⟩ := q.axes_exist hd hp hn
  obtain ⟨c,hc⟩ := q.constant_exists h hd
  exact ⟨q.paired a b t c, q.paired_valid h hc hd, q.paired_equation h hc⟩

theorem normalized_noncircle {k : ℝ} (hk : k ≠ 0) (hn : q.Noncircle) :
    (q.scale k).Noncircle := by
  rcases hn with h | h
  · exact Or.inl (mul_ne_zero hk h)
  · exact Or.inr (fun he => h (mul_left_cancel₀ hk he))

theorem exists_pair (hd : q.det ≠ 0) (hp : q.HasPoint) (hn : q.Noncircle) :
    ∃ p : Pair, p.Valid ∧ q.scale q.multiplier = p.equation := by
  have hk := q.multiplier_ne_zero hd
  have hr : (q.scale q.multiplier).HasPoint := by
    obtain ⟨x,y,h⟩ := hp
    exact ⟨x,y, by rw [scale_eval, h, mul_zero]⟩
  obtain ⟨p,hv,he⟩ := (q.scale q.multiplier).exists_normalized_pair
    (q.normalized_det hd) (Or.inl hr) (q.normalized_noncircle hk hn)
  exact ⟨p,hv,he.symm⟩

/-- The existence part of Theorem 3.1. The only hypotheses are nondegeneracy, a real point, and not being a circle.
The result is a set of parameters satisfying the distance definition of the original curve, with eccentricity given by (3.1). -/
theorem focus_directrix (hd : q.det ≠ 0) (hp : q.HasPoint) (hn : q.Noncircle) :
    ∃ p : Pair, p.Valid ∧ q.scale q.multiplier = p.equation ∧
      q.eccentricity = Real.sqrt p.t ∧ (∀ x y, p.Locus x y ↔ q.eval x y = 0) := by
  obtain ⟨p,hv,he⟩ := q.exists_pair hd hp hn
  have hk := q.multiplier_ne_zero hd
  exact ⟨p,hv,he,q.eccentricity_of_pair p hv hk he,p.represents hv hk he⟩

/-- A nondegenerate parabola always has a real point; its focus and directrix satisfy the distance definition, with eccentricity 1. -/
theorem parabola_pair (hd : q.det ≠ 0) (h : q.delta = 0) :
    ∃ p : Pair, p.Valid ∧ q.scale q.multiplier = p.equation ∧ p.t = 1 ∧
      q.eccentricity = 1 ∧ (∀ x y, p.Locus x y ↔ q.eval x y = 0) := by
  obtain ⟨p,hv,he,_,hl⟩ := q.focus_directrix hd (q.parabola_hasPoint hd h)
    (q.noncircle_of_delta_nonneg hd h.ge)
  have ht := q.eccSq_of_pair p hv (q.multiplier_ne_zero hd) he
  exact ⟨p,hv,he,by simpa [eccSq, h] using ht.symm,by simp [eccentricity, eccSq, h],hl⟩

/-- The squared eccentricity of a real noncircular ellipse lies strictly between 0 and 1. -/
theorem ellipse_eccSq (h : q.delta < 0) (hf : q.A*q.shifted < 0)
    (hn : q.Noncircle) : 0 < q.eccSq ∧ q.eccSq < 1 := by
  have hd : q.det ≠ 0 := by
    intro hz
    rw [(q.degenerate_central h.ne).mp hz, mul_zero] at hf
    exact lt_irrefl _ hf
  obtain ⟨p,hp,he⟩ := q.exists_pair hd (q.elliptic_real h hf) hn
  rw [q.eccSq_of_pair p hp (q.multiplier_ne_zero hd) he]
  refine ⟨hp.2.1, ?_⟩
  have heq := p.discriminant_eq
  rw [← he, scale_delta, q.multiplier_unit hd, one_mul] at heq
  by_contra! ht
  rw [heq] at h
  exact (not_le_of_gt h) (mul_nonneg (by positivity) (sub_nonneg.mpr ht))

end GeneralConic.Conic
