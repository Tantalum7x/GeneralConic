import GeneralConic.Focus

noncomputable section
namespace GeneralConic

private theorem second_root {H L U c : ℝ} (ha : H ≠ 0)
    (hp : 0 < L^2 - 4*H*U) (hc : H*c^2 + L*c + U = 0) :
    ∃ d : ℝ, d ≠ c ∧ H*d^2 + L*d + U = 0 ∧
      ∀ z : ℝ, H*z^2 + L*z + U = 0 → z = c ∨ z = d := by
  let d := -L/H-c
  have hs : H*(c+d) = -L := by
    unfold d
    field_simp [ha]
    ring
  have hd : d ≠ c := by
    intro he
    rw [he] at hs
    have hz : L^2 - 4*H*U = 0 := by
      calc
        _ = (2*H*c+L)^2 - 4*H*(H*c^2 + L*c + U) := by ring
        _ = 0 := by rw [hc, show 2*H*c+L = 0 by linarith]; ring
    exact hp.ne' hz
  have hf (z : ℝ) : H*z^2 + L*z + U = H*(z-c)*(z-d) := by
    linear_combination (z-c)*hs + hc
  refine ⟨d, hd, ?_, ?_⟩
  · rw [hf, sub_self, mul_zero]
  · intro z hz
    rw [hf] at hz
    rcases mul_eq_zero.mp hz with h | h
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha))
    · exact Or.inr (sub_eq_zero.mp h)

namespace Conic
variable (q : Conic)

/-- For a parabola with a fixed normal vector there is only one constant term. -/
theorem unique_constant {a b c d : ℝ} (h : Axes q a b 1) (hd : q.det < 0)
    (hc : q.constantEq a b 1 c) (he : q.constantEq a b 1 d) : c = d := by
  have hn := q.parabolic_nonzero h hd
  unfold constantEq quadA quadB at hc he
  apply mul_left_cancel₀ hn
  linarith

theorem axis_delta {a b t : ℝ} (h : Axes q a b t) :
    q.delta = 4*(a^2+b^2)^2*(t-1) := by
  unfold delta
  rw [h.first, h.mixed, h.last]
  ring

/-- Equation (4.8). The ratio a/b of the normal components of a rectangular hyperbola; not to be confused with t, the squared eccentricity. -/
theorem rectangular_ratio {a b t : ℝ} (hd : q.det ≠ 0) (he : q.eta = 0)
    (hB : q.B ≠ 0) (h : Axes (q.scale q.multiplier) a b t) :
    b ≠ 0 ∧ a/b = (2*q.A-q.multiplier*Real.sqrt q.delta)/q.B := by
  have hu := q.multiplier_unit hd
  have ht : t = 2 := by
    have hz : (a^2+b^2)*(2-t) = 0 := by
      have hη := q.scale_eta q.multiplier
      rw [he, mul_zero, eta, h.first, h.last] at hη
      linarith
    linarith [(mul_eq_zero.mp hz).resolve_left h.normal.ne']
  subst t
  have hA : q.multiplier*q.A = b^2-a^2 := by
    change (q.scale q.multiplier).A = _
    rw [h.first]
    ring
  have hm : q.multiplier*q.B = -4*a*b := by
    change (q.scale q.multiplier).B = _
    rw [h.mixed]
    ring
  have hb : b ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    exact mul_ne_zero (q.multiplier_ne_zero hd) hB hm
  have hs : Real.sqrt q.delta = 2*(a^2+b^2) := by
    have hh := (q.scale q.multiplier).axis_delta h
    rw [scale_delta, hu, one_mul] at hh
    exact (Real.sqrt_eq_iff_eq_sq (by rw [hh]; norm_num; positivity)
      (by positivity)).mpr (by rw [hh]; ring)
  refine ⟨hb,(div_eq_div_iff hb hB).mpr ?_⟩
  rw [hs]
  apply mul_left_cancel₀ (q.multiplier_ne_zero hd)
  linear_combination a*hm - 2*b*hA + 2*b*(a^2+b^2)*hu

/-- With a fixed normal vector, a central conic has exactly two distinct constant terms. -/
theorem two_constants {a b t : ℝ} (h : Axes q a b t) (hd : q.det < 0)
    (hΔ : q.delta ≠ 0) :
    ∃ c d : ℝ, d ≠ c ∧ q.constantEq a b t c ∧ q.constantEq a b t d ∧
      ∀ z, q.constantEq a b t z → z = c ∨ z = d := by
  have ht : t ≠ 1 := by
    intro he
    apply hΔ
    rw [q.axis_delta h, he]
    ring
  have ha : quadA a b t ≠ 0 := by
    unfold quadA
    rw [show t^2-t = t*(t-1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) h.normal.ne')
      (mul_ne_zero h.positive.ne' (sub_ne_zero.mpr ht))
  have hp : 0 < q.quadB a b t ^ 2 - 4*quadA a b t*q.quadC a b := by
    rw [q.constant_discriminant h]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) h.positive) hd
  obtain ⟨c,hc⟩ := q.constant_exists h hd
  obtain ⟨d,hne,he,hall⟩ := second_root ha hp hc
  exact ⟨c,d,hne,hc,he,hall⟩

/-- The same normal vector with different constant terms gives different foci. -/
theorem different_foci {a b t c d : ℝ} (h : Axes q a b t) (hne : c ≠ d) :
    ((q.paired a b t c).u, (q.paired a b t c).v) ≠
    ((q.paired a b t d).u, (q.paired a b t d).v) := by
  intro he
  have hu := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  simp only [paired] at hu hv
  have hu' := (div_left_inj' h.normal.ne').mp hu
  have hv' := (div_left_inj' h.normal.ne').mp hv
  have hm : (a^2+b^2)*t*(c-d) = 0 := by
    linear_combination -a*hu' - b*hv'
  exact mul_ne_zero (mul_ne_zero h.normal.ne' h.positive.ne') (sub_ne_zero.mpr hne) hm

end Conic
end GeneralConic
