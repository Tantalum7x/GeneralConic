import GeneralConic.ConjugateHyperbola

/-! An alternative proof of Lemma 3.3. The directions of the two asymptotes are built from the normal
and tangential directions of the directrix. The opening angle containing the branches is computed from dot products and norms, with no angle formula assumed. -/
noncomputable section
namespace GeneralConic

def Conic.form (q : Conic) (x y : ℝ) : ℝ := q.A*x^2 + q.B*x*y + q.C*y^2

namespace Pair
variable (p : Pair)

def along (x y : ℝ) : ℝ := p.a*x+p.b*y
def across (x y : ℝ) : ℝ := p.a*y-p.b*x

theorem form_in_axes (x y : ℝ) :
    p.equation.form x y = (p.across x y)^2 - (p.t-1)*(p.along x y)^2 := by
  simp only [Conic.form, equation, normSq, across, along]
  ring

/-- r is the ratio of the tangential component to the normal component. -/
def vx (r : ℝ) : ℝ := p.a - p.b*r
def vy (r : ℝ) : ℝ := p.b + p.a*r

theorem asymptote_direction {r : ℝ} (hr : r^2 = p.t-1) :
    p.equation.form (p.vx r) (p.vy r) = 0 ∧
    p.along (p.vx r) (p.vy r) = p.normSq ∧
    (p.vx r)^2 + (p.vy r)^2 = p.normSq*p.t := by
  rw [form_in_axes]
  have ht : p.t = r^2+1 := by linarith
  rw [ht]
  simp only [across, along, normSq, vx, vy]
  constructor
  · ring
  · constructor <;> ring

theorem sector (hp : p.Valid) (ht : 1 < p.t) (x y : ℝ)
    (h : p.equation.eval (x+p.equation.centerX) (y+p.equation.centerY) = 0) :
    (p.across x y)^2 < (p.t-1)*(p.along x y)^2 := by
  have hn := hp.1
  have hd : 0 < p.equation.delta := by
    rw [p.discriminant_eq]
    exact mul_pos (by positivity) (sub_pos.mpr ht)
  have hneg := p.det_negative hp
  rw [p.equation.det_shifted hd.ne'] at hneg
  have hf : 0 < p.equation.shifted := by
    by_contra! he
    have h0 := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hd.le) he
    linarith
  rw [p.equation.translate hd.ne'] at h
  change p.equation.form x y + p.equation.shifted = 0 at h
  rw [p.form_in_axes] at h
  linarith

/-- The cosine between the two boundary vectors whose normal components are positive. -/
def rayCos : ℝ :=
  let r := Real.sqrt (p.t-1)
  (p.vx r * p.vx (-r) + p.vy r * p.vy (-r)) /
    (Real.sqrt ((p.vx r)^2+(p.vy r)^2) * Real.sqrt ((p.vx (-r))^2+(p.vy (-r))^2))

def angle : ℝ := Real.arccos p.rayCos

theorem ray_cos (hp : p.Valid) (ht : 1 < p.t) :
    p.rayCos = (2-p.t)/p.t := by
  let r := Real.sqrt (p.t-1)
  have hr : r^2 = p.t-1 := Real.sq_sqrt (sub_nonneg.mpr ht.le)
  have hm : (-r)^2 = p.t-1 := by rw [neg_sq, hr]
  have hd : p.vx r * p.vx (-r) + p.vy r * p.vy (-r) = p.normSq*(2-p.t) := by
    rw [show p.t = r^2+1 by linarith]
    unfold vx vy normSq
    ring
  change (p.vx r * p.vx (-r) + p.vy r * p.vy (-r)) /
    (Real.sqrt ((p.vx r)^2+(p.vy r)^2) * Real.sqrt ((p.vx (-r))^2+(p.vy (-r))^2)) = _
  rw [hd, (p.asymptote_direction hr).2.2, (p.asymptote_direction hm).2.2,
      Real.mul_self_sqrt (mul_pos hp.1 hp.2.1).le, mul_div_mul_left _ _ hp.1.ne']

theorem cos_angle (hp : p.Valid) (ht : 1 < p.t) :
    Real.cos p.angle = (2-p.t)/p.t := by
  rw [angle, p.ray_cos hp ht]
  apply Real.cos_arccos
  · rw [le_div_iff₀ hp.2.1]
    linarith
  · rw [div_le_iff₀ hp.2.1]
    linarith

/-- The secant relation in (3.12). -/
theorem sec_half (hp : p.Valid) (ht : 1 < p.t) :
    Real.sqrt p.t = 1/Real.cos (p.angle/2) := by
  have hl : -Real.pi ≤ p.angle :=
    le_trans (neg_nonpos.mpr Real.pi_pos.le) (Real.arccos_nonneg _)
  have hu : p.angle ≤ Real.pi := Real.arccos_le_pi _
  rw [Real.cos_half hl hu, p.cos_angle hp ht,
      show (1+(2-p.t)/p.t)/2 = 1/p.t by field_simp [hp.2.1.ne']; ring,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, one_div, one_div, inv_inv]

/-- The sign relation in (3.12). The original equation may be multiplied by any nonzero constant. -/
theorem cos_from_coefficients {q : Conic} {k : ℝ} (hp : p.Valid) (ht : 1 < p.t)
    (hk : k ≠ 0) (hm : q.scale k = p.equation) (hΔ : 0 < q.delta) :
    Real.cos p.angle = sgn q.shifted * q.eta / q.s := by
  have hs : |k| *q.s = p.normSq*p.t := by
    rw [← Conic.scale_s, hm, Conic.s, p.rad_eq, Real.sqrt_sq (mul_pos hp.1 hp.2.1).le]
  have he : k*q.eta = p.normSq*(2-p.t) := by rw [← Conic.scale_eta, hm, p.trace_eq]
  have hd := p.det_negative hp
  rw [← hm, Conic.scale_det, q.det_shifted hΔ.ne'] at hd
  have hpos : 0 < k*q.shifted := by
    by_contra! h
    have hnp := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg k) hΔ.le) h
    linarith
  have hsign : |k| * sgn q.shifted = k := by
    rcases mul_pos_iff.mp hpos with h | h
    · rw [abs_of_pos h.1, sgn_pos h.2, mul_one]
    · rw [abs_of_neg h.1, sgn_neg h.2, mul_neg_one, neg_neg]
  have hsn : q.s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (mul_pos hp.1 hp.2.1).ne hs
  rw [p.cos_angle hp ht, div_eq_div_iff hp.2.1.ne' hsn]
  apply mul_left_cancel₀ (abs_pos.mpr hk).ne'
  calc
    _ = (2-p.t) * (|k| *q.s) := by ring
    _ = (k*q.eta)*p.t := by rw [hs, he]; ring
    _ = ((|k| * sgn q.shifted)*q.eta)*p.t := by rw [hsign]
    _ = _ := by ring

/-- Equation (3.13). Solve for the squared eccentricity from the two cosine expressions, then rationalize the denominator. -/
theorem eccSq_from_angle {q : Conic} {k : ℝ} (hp : p.Valid)
    (hk : k ≠ 0) (hm : q.scale k = p.equation) (hΔ : 0 < q.delta) :
    p.t = 2*q.s/(q.s + sgn q.shifted*q.eta) ∧
    p.t = (2*(q.delta+q.eta^2) - 2*sgn q.shifted*q.eta*q.s)/q.delta := by
  have ht : 1 < p.t := by
    have hd : 0 < (q.scale k).delta := by
      rw [Conic.scale_delta]
      exact mul_pos (sq_pos_of_ne_zero hk) hΔ
    rw [hm, p.discriminant_eq] at hd
    by_contra! hz
    exact (not_le_of_gt hd) (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz))
  have hs : 0 < q.s := Real.sqrt_pos.mpr (by unfold Conic.rad; positivity)
  have hc := (p.cos_angle hp ht).symm.trans (p.cos_from_coefficients hp ht hk hm hΔ)
  rw [div_eq_div_iff hp.2.1.ne' hs.ne'] at hc
  have hr : p.t*(q.s + sgn q.shifted*q.eta) = 2*q.s := by linarith
  have hf : q.shifted ≠ 0 := by
    intro hz
    have hd := p.det_negative hp
    rw [← hm, Conic.scale_det, (q.degenerate_central hΔ.ne').mpr hz, mul_zero] at hd
    exact lt_irrefl _ hd
  have hz : (sgn q.shifted)^2 = 1 := by
    rcases lt_or_gt_of_ne hf with h | h
    · rw [sgn_neg h]; norm_num
    · rw [sgn_pos h]; norm_num
  have he : (q.s + sgn q.shifted*q.eta)*(q.s - sgn q.shifted*q.eta) = q.delta := by
    rw [← sq_sub_sq, mul_pow, hz, q.s_sq, Conic.rad]
    ring
  refine ⟨(eq_div_iff (left_ne_zero_of_mul (he.trans_ne hΔ.ne'))).mpr hr, ?_⟩
  apply (eq_div_iff hΔ.ne').mpr
  calc
    _ = 2*q.s*(q.s - sgn q.shifted*q.eta) := by rw [← he, ← mul_assoc, hr]
    _ = _ := by rw [← show q.s^2 = q.delta+q.eta^2 from q.s_sq]; ring

end Pair
end GeneralConic
