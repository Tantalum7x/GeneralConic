import GeneralConic.Definitions

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- Equation (A.1). Checks the three factors of one half in the coefficient matrix. -/
theorem matrix_det : q.matrix.det = q.det := by
  rw [Matrix.det_fin_three]
  simp [matrix, det, delta, alpha]
  ring

theorem rad_eq : q.rad = (q.A-q.C)^2 + q.B^2 := by
  unfold rad delta eta
  ring

theorem s_sq : q.s^2 = q.rad := by
  apply Real.sq_sqrt
  rw [rad_eq]
  positivity

theorem rad_pos (h : q.Noncircle) : 0 < q.rad := by
  rw [rad_eq]
  rcases h with h | h
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)

theorem scale_eval (k x y : ℝ) : (q.scale k).eval x y = k * q.eval x y := by
  simp only [eval, scale]
  ring

theorem scale_delta (k : ℝ) : (q.scale k).delta = k^2 * q.delta := by
  simp only [delta, scale]
  ring

theorem scale_eta (k : ℝ) : (q.scale k).eta = k * q.eta := by
  simp only [eta, scale]
  ring

theorem scale_det (k : ℝ) : (q.scale k).det = k^3 * q.det := by
  simp only [det, alpha, delta, scale]
  ring

theorem scale_rad (k : ℝ) : (q.scale k).rad = k^2 * q.rad := by
  unfold rad
  rw [scale_delta, scale_eta]
  ring

theorem scale_s (k : ℝ) : (q.scale k).s = |k| * q.s := by
  unfold s
  rw [scale_rad, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]

/-- The degree-four homogeneity used in Remark 3.5. -/
theorem scale_selection (k : ℝ) :
    (q.scale k).eta * (q.scale k).det = k^4 * (q.eta*q.det) := by
  rw [scale_eta, scale_det]
  ring

theorem det_shifted (h : q.delta ≠ 0) : q.det = -q.delta * q.shifted / 4 := by
  unfold det shifted
  field_simp [h]
  ring

theorem degenerate_central (h : q.delta ≠ 0) : q.det = 0 ↔ q.shifted = 0 := by
  rw [det_shifted q h]
  simp [h]

theorem degenerate_parabolic (h : q.delta = 0) : q.det = 0 ↔ q.alpha = 0 := by
  simp [det, h]

/-- Normalize the coefficients to the side on which the determinant is strictly negative. -/
theorem normalized_det (h : q.det ≠ 0) : (q.scale q.multiplier).det < 0 := by
  rw [scale_det, multiplier]
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [sgn_neg hn]
    simpa using hn
  · rw [sgn_pos hp]
    nlinarith

theorem multiplier_unit (h : q.det ≠ 0) : q.multiplier^2 = 1 := by
  unfold multiplier
  rcases lt_or_gt_of_ne h with hn | hp
  · rw [sgn_neg hn]
    norm_num
  · rw [sgn_pos hp]
    norm_num

theorem multiplier_ne_zero (hd : q.det ≠ 0) : q.multiplier ≠ 0 := by
  intro hz
  have hu := q.multiplier_unit hd
  simp [hz] at hu

theorem noncircle_of_delta_nonneg (hd : q.det ≠ 0) (h : 0 ≤ q.delta) : q.Noncircle := by
  unfold Noncircle
  by_contra! hh
  have hc : q.C = 0 := by
    unfold delta at h
    rw [hh.1, hh.2] at h
    nlinarith [sq_nonneg q.C]
  simp [det, delta, alpha, hh.1, hh.2, hc] at hd

end GeneralConic.Conic
