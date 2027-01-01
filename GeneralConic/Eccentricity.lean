import GeneralConic.CoefficientMatching

noncomputable section
namespace GeneralConic

/-- Equation (3.7). Only the three quadratic-coefficient equations are used, and the derivation never divides by 2−e². -/
theorem eccentricity_equation (q : Conic) (a b e k : ℝ)
    (hk : k ≠ 0)
    (hA : k*q.A = (a^2+b^2)-a^2*e^2)
    (hB : k*q.B = -2*a*b*e^2)
    (hC : k*q.C = (a^2+b^2)-b^2*e^2) :
    q.eccPoly (e^2) = 0 := by
  have h : k^2 * q.eccPoly (e^2) = 0 := by
    calc
      _ = (q.scale k).eccPoly (e^2) := by
        rw [Conic.eccPoly, Conic.eccPoly, Conic.scale_rad, Conic.scale_delta]
        ring
      _ = 0 := by
        simp only [Conic.eccPoly, Conic.rad, Conic.eta, Conic.delta, Conic.scale, hA, hB, hC]
        ring
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hk)

namespace Conic
variable (q : Conic)

/-- Simplification of the root-selection function. η = 0 is allowed for rectangular hyperbolas. -/
theorem mu_abs : q.mu * |q.eta| = sgn q.det * q.eta :=
  sign_product_abs q.eta q.det

/-- The two branches of (3.1), obtained from the cross-multiplied form of (3.14). -/
theorem eccSq_of_relation {t : ℝ} (hd : q.det ≠ 0) (hs : 0 < q.s)
    (hr : t * (q.s - sgn q.det * q.eta) = 2*q.s) :
    q.eccSq = t := by
  have hz : (sgn q.det)^2 = 1 := by
    simpa [multiplier] using q.multiplier_unit hd
  have hdiff : (q.s - sgn q.det*q.eta)*(q.s + sgn q.det*q.eta) = q.delta := by
    calc
      _ = q.s^2 - (sgn q.det*q.eta)^2 := by ring
      _ = q.delta := by rw [mul_pow, hz, q.s_sq, rad]; ring
  unfold eccSq
  split_ifs with h
  · have hn : q.s - sgn q.det*q.eta ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hr
      linarith
    have hsum := (mul_eq_zero.mp (hdiff.trans h)).resolve_left hn
    apply mul_right_cancel₀ hn
    rw [hr]
    linarith
  · apply (div_eq_iff h).mpr
    rw [show 2*q.mu*|q.eta| = 2*(q.mu*|q.eta|) by ring, mu_abs]
    calc
      _ = 2*q.s*(q.s + sgn q.det*q.eta) := by rw [← q.s_sq]; ring
      _ = t*q.delta := by rw [← hr, mul_assoc, hdiff]

/-- All valid representations give the same eccentricity, for any nonzero proportionality factor. -/
theorem eccSq_of_pair (p : Pair) {k : ℝ} (hp : p.Valid)
    (hk : k ≠ 0) (hm : q.scale k = p.equation) : q.eccSq = p.t := by
  have hs : |k| * q.s = p.normSq * p.t := by
    rw [← scale_s, hm, s, Pair.rad_eq, Real.sqrt_sq (mul_pos hp.1 hp.2.1).le]
  have ht : k*q.eta = p.normSq*(2-p.t) := by
    rw [← scale_eta, hm, Pair.trace_eq]
  have hd := p.det_negative hp
  rw [← hm, scale_det] at hd
  have hdn : q.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hd
    exact (lt_irrefl _ hd)
  have hpos : 0 < q.s := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos (abs_nonneg k) h
    rw [hs] at hn
    exact (not_lt_of_ge hn) (mul_pos hp.1 hp.2.1)
  have hsign : |k| * sgn q.det = -k := by
    rcases lt_or_gt_of_ne hk with hn | hkp
    · have hneg : k^3 < 0 := by
        rw [pow_succ]
        exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hk) hn
      have hdpos : 0 < q.det := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le h)) hd
      rw [abs_of_neg hn, sgn_pos hdpos, mul_one]
    · have hdneg : q.det < 0 := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonneg (pow_pos hkp 3).le h)) hd
      rw [abs_of_pos hkp, sgn_neg hdneg, mul_neg_one]
  apply q.eccSq_of_relation hdn hpos
  apply mul_left_cancel₀ (abs_pos.mpr hk).ne'
  calc
    _ = p.t * (|k| * q.s - (|k| * sgn q.det)*q.eta) := by ring
    _ = 2 * (|k| * q.s) := by rw [hsign, neg_mul, ht, hs]; ring
    _ = _ := by ring

theorem eccentricity_of_pair (p : Pair) {k : ℝ} (hp : p.Valid)
    (hk : k ≠ 0) (hm : q.scale k = p.equation) :
    q.eccentricity = Real.sqrt p.t := by
  rw [eccentricity, q.eccSq_of_pair p hp hk hm]

/-- The algebraic part of Remark 3.4. The two distinct roots are squared eccentricities. -/
theorem reciprocal_roots {u v : ℝ} (hd : q.delta ≠ 0)
    (hu : q.eccPoly u = 0) (hv : q.eccPoly v = 0)
    (hne : u ≠ v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) : 1/u + 1/v = 1 := by
  unfold eccPoly at hu hv
  have h : (u-v) * (q.delta * (u+v) - 4*q.rad) = 0 := by
    linear_combination hu - hv
  have hsum := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have hp : q.delta * (u*v - u - v) = 0 := by
    linear_combination (u-1) * hsum - hu
  have he := (mul_eq_zero.mp hp).resolve_left hd
  field_simp [hu0, hv0]
  linarith

end Conic
end GeneralConic
