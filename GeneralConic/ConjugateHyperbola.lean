import GeneralConic.Focus

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- Keep the quadratic terms, the linear terms and the center; reverse the sign of the constant term after translation. -/
def conjugate : Conic := { q with F := q.F - 2*q.shifted }

theorem conjugate_shifted : q.conjugate.shifted = -q.shifted := by
  simp only [conjugate, shifted, alpha, delta]
  ring

theorem conjugate_det (h : q.delta ≠ 0) : q.conjugate.det = -q.det := by
  have hd : q.conjugate.delta ≠ 0 := h
  rw [q.conjugate.det_shifted hd, q.det_shifted h, q.conjugate_shifted]
  change -q.delta * -q.shifted / 4 = _
  ring

theorem hyperbola_pair (hd : q.det ≠ 0) (h : 0 < q.delta) :
    ∃ p : Pair, p.Valid ∧ q.scale q.multiplier = p.equation ∧
      q.eccSq = p.t ∧ (∀ x y, p.Locus x y ↔ q.eval x y = 0) := by
  have hn := q.noncircle_of_delta_nonneg hd h.le
  have hk := q.multiplier_ne_zero hd
  have hr : 0 < (q.scale q.multiplier).delta := by
    rw [scale_delta, q.multiplier_unit hd, one_mul]
    exact h
  obtain ⟨p,hv,he⟩ := (q.scale q.multiplier).exists_normalized_pair
    (q.normalized_det hd) (Or.inr hr) (q.normalized_noncircle hk hn)
  exact ⟨p,hv,he.symm,q.eccSq_of_pair p hv hk he.symm,p.represents hv hk he.symm⟩

theorem hyperbola_gt_one (hd : q.det ≠ 0) (h : 0 < q.delta) : 1 < q.eccSq := by
  obtain ⟨p,hp,he,ht,_⟩ := q.hyperbola_pair hd h
  have heq := p.discriminant_eq
  rw [← he, scale_delta, q.multiplier_unit hd, one_mul] at heq
  rw [ht]
  by_contra! hh
  have hm := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 4*p.normSq^2 by positivity) (sub_nonpos.mpr hh)
  linarith

private theorem neg_sign (x : ℝ) : sgn (-x) = -sgn x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sgn_pos (neg_pos.mpr h), sgn_neg h]
    norm_num
  · subst x
    simp [sgn]
  · rw [sgn_neg (neg_neg_of_pos h), sgn_pos h]

theorem conjugate_mu (h : q.delta ≠ 0) : q.conjugate.mu = -q.mu := by
  unfold mu
  rw [q.conjugate_det h, mul_neg, neg_sign]
  rfl

theorem hyperbola_roots (h : 0 < q.delta) (hd : q.det ≠ 0) :
    q.eccSq + q.conjugate.eccSq = 4*q.rad/q.delta ∧
    q.eccSq * q.conjugate.eccSq = 4*q.rad/q.delta := by
  have hv : q.conjugate.delta ≠ 0 := h.ne'
  have hz : (sgn q.det)^2 = 1 := by simpa [multiplier] using q.multiplier_unit hd
  have hm : (q.mu*|q.eta|)^2 = q.eta^2 := by
    rw [q.mu_abs, mul_pow, hz, one_mul]
  have hr : q.rad - q.eta^2 = q.delta := by unfold rad; ring
  simp only [eccSq, if_neg h.ne', if_neg hv, q.conjugate_mu h.ne']
  change (2*q.rad + 2*q.mu*|q.eta| *q.s)/q.delta +
      (2*q.rad + 2*(-q.mu)*|q.eta| *q.s)/q.delta = _ ∧
    (2*q.rad + 2*q.mu*|q.eta| *q.s)/q.delta *
      ((2*q.rad + 2*(-q.mu)*|q.eta| *q.s)/q.delta) = _
  constructor
  · ring
  · rw [div_mul_div_comm]
    have he :
        (2*q.rad + 2*q.mu*|q.eta| *q.s)*(2*q.rad + 2*(-q.mu)*|q.eta| *q.s) =
        4*q.rad*q.delta := by
      calc
        _ = 4*q.rad^2 - 4*(q.mu*|q.eta|)^2*q.s^2 := by ring
        _ = 4*q.rad*q.delta := by rw [hm, q.s_sq, ← hr]; ring
    rw [he]
    field_simp [h.ne']
    ring

/-- Full factorization of (3.7) in t = e², including the double root. -/
theorem conjugate_factorization (h : 0 < q.delta) (hd : q.det ≠ 0) (t : ℝ) :
    q.eccPoly t = q.delta*(t-q.eccSq)*(t-q.conjugate.eccSq) := by
  obtain ⟨hs,hp⟩ := q.hyperbola_roots h hd
  have hs' := (eq_div_iff h.ne').mp hs
  have hp' := (eq_div_iff h.ne').mp hp
  unfold eccPoly
  linear_combination t * hs' - hp'

theorem conjugate_reciprocal (h : 0 < q.delta) (hd : q.det ≠ 0) :
    1/q.eccSq + 1/q.conjugate.eccSq = 1 := by
  have ha := q.hyperbola_gt_one hd h
  have hb := q.conjugate.hyperbola_gt_one
    (by rw [q.conjugate_det h.ne']; exact neg_ne_zero.mpr hd) h
  have h1 : q.eccSq ≠ 0 := by linarith
  have h2 : q.conjugate.eccSq ≠ 0 := by linarith
  obtain ⟨hs,hp⟩ := q.hyperbola_roots h hd
  field_simp [h1,h2]
  linarith

/-- In the rectangular case the two roots coincide, so distinct roots cannot be assumed. -/
theorem rectangular (h : 0 < q.delta) (hz : q.eta = 0) :
    q.eccSq = 2 ∧ q.conjugate.eccSq = 2 := by
  have hc : q.conjugate.eta = 0 := hz
  have hd : q.conjugate.delta ≠ 0 := h.ne'
  constructor
  · simp [eccSq, h.ne', hz, rad]
  · simp [eccSq, hd, hc, rad]

/-- The difference of the two branches. It gives both the direction of root selection and the double-root criterion. -/
theorem branch_difference (h : 0 < q.delta) :
    q.eccSq - q.conjugate.eccSq = 4*q.mu*|q.eta| *q.s/q.delta := by
  have hv : q.conjugate.delta ≠ 0 := h.ne'
  simp only [eccSq, if_neg h.ne', if_neg hv, q.conjugate_mu h.ne']
  change (2*q.rad + 2*q.mu*|q.eta| *q.s)/q.delta -
    (2*q.rad + 2*(-q.mu)*|q.eta| *q.s)/q.delta = _
  ring

theorem root_selection (h : 0 < q.delta) (hd : q.det ≠ 0) :
    (0 < q.eta*q.det → q.conjugate.eccSq < q.eccSq) ∧
    (q.eta*q.det < 0 → q.eccSq < q.conjugate.eccSq) ∧
    (q.eta*q.det = 0 → q.eccSq = 2 ∧ q.conjugate.eccSq = 2) := by
  have hs : 0 < q.s := by
    apply Real.sqrt_pos.2
    unfold rad
    positivity
  have he := q.branch_difference h
  unfold mu at he
  refine ⟨?_, ?_, ?_⟩
  · intro hp
    have hn : q.eta ≠ 0 := fun hz => hp.ne' (by rw [hz, zero_mul])
    rw [sgn_pos hp] at he
    apply sub_pos.mp
    rw [he]
    positivity
  · intro hp
    have hn : q.eta ≠ 0 := fun hz => hp.ne (by rw [hz, zero_mul])
    rw [sgn_neg hp] at he
    apply sub_neg.mp
    rw [he]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (abs_pos.mpr hn)) hs) h
  · intro hp
    exact q.rectangular h ((mul_eq_zero.mp hp).resolve_right hd)

end GeneralConic.Conic
