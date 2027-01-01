import GeneralConic.Asymptotes

/-! Relates the two boundary directions of Lemma 3.3 to the limit of the distance from each end of the curve to the corresponding line. -/
noncomputable section
open Filter Topology
namespace GeneralConic.Pair
variable (p : Pair)

/-- The linear form of the line through the center with direction vector (vx r, vy r). -/
def boundary (r x y : ℝ) := p.vx r*y-p.vy r*x

def boundaryDistance (r x y : ℝ) :=
  |p.boundary r x y| / Real.sqrt ((p.vx r)^2+(p.vy r)^2)

theorem boundary_product (hp : p.Valid) (ht : 1 < p.t) {r : ℝ} (hr : r^2 = p.t-1)
    (x y : ℝ) :
    p.equation.eval (x+p.equation.centerX) (y+p.equation.centerY) = 0 ↔
      p.boundary r x y*p.boundary (-r) x y = -p.equation.shifted := by
  have hd : 0 < p.equation.delta := by
    rw [p.discriminant_eq]
    have hn := hp.1
    exact mul_pos (by positivity) (sub_pos.mpr ht)
  rw [p.equation.translate hd.ne',add_eq_zero_iff_eq_neg]
  change p.equation.form x y = _ ↔ _
  rw [form_in_axes,← hr]
  have he : p.boundary r x y*p.boundary (-r) x y =
      p.across x y ^ 2 - r^2*p.along x y ^ 2 := by
    unfold boundary vx vy across along
    ring
  rw [he]

/-- Two independent linear forms take arbitrary values. On the curve, let the second take any nonzero value s
and the first −F′/s; letting s tend to +∞ and −∞ gives the two ends along this asymptote. -/
theorem boundary_points (hp : p.Valid) (ht : 1 < p.t) {r : ℝ} (hr : r^2 = p.t-1)
    {s : ℝ} (hs : s ≠ 0) : ∃ x y,
    p.equation.eval (x+p.equation.centerX) (y+p.equation.centerY) = 0 ∧
    p.boundary (-r) x y = s := by
  let d := p.vx r*p.vy (-r)-p.vy r*p.vx (-r)
  have hd : d ≠ 0 := by
    have hn : r ≠ 0 := by intro h; rw [h] at hr; nlinarith
    have he : d = -2*r*p.normSq := by unfold d vx vy normSq; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hp.1.ne'
  let u := -p.equation.shifted/s
  let x := (u*p.vx (-r)-s*p.vx r)/d
  let y := (u*p.vy (-r)-s*p.vy r)/d
  have e1 : p.boundary r x y = u := by
    unfold boundary x y
    field_simp [hd]
    unfold d
    ring
  have e2 : p.boundary (-r) x y = s := by
    unfold boundary x y
    field_simp [hd]
    unfold d
    ring
  refine ⟨x,y,?_,e2⟩
  rw [p.boundary_product hp ht hr,e1,e2]
  exact div_mul_cancel₀ _ hs

/-- For curve points that tend to infinity and are eventually on the side nearer to the given boundary, the Euclidean point–line distance tends to zero.
The hypothesis only compares the sizes of the two linear forms; no limit of either distance is assumed. -/
theorem asymptote_limit (hp : p.Valid) (ht : 1 < p.t) {r : ℝ} (hr : r^2 = p.t-1)
    {ι : Type*} {l : Filter ι} (x y : ι → ℝ)
    (hon : ∀ᶠ i in l, p.equation.eval (x i+p.equation.centerX) (y i+p.equation.centerY) = 0)
    (hinf : Tendsto (fun i => (x i)^2+(y i)^2) l atTop)
    (hend : ∀ᶠ i in l, |p.boundary r (x i) (y i)| ≤ |p.boundary (-r) (x i) (y i)|) :
    Tendsto (fun i => p.boundaryDistance r (x i) (y i)) l (𝓝 0) := by
  have hn := hp.1
  let k := min 1 (r^2)
  have hk : 0 < k := lt_min one_pos (hr.symm ▸ sub_pos.mpr ht)
  have hlarge : Tendsto (fun i => |p.boundary (-r) (x i) (y i)|) l atTop := by
    apply tendsto_atTop.mpr
    intro b
    have hl := hinf.const_mul_atTop (mul_pos hk hn)
    filter_upwards [hl.eventually (eventually_ge_atTop (b^2)),hend] with i hi hi'
    have h1 := mul_le_mul_of_nonneg_right (show k ≤ 1 from min_le_left _ _)
      (sq_nonneg (p.across (x i) (y i)))
    have h2 := mul_le_mul_of_nonneg_right (show k ≤ r^2 from min_le_right _ _)
      (sq_nonneg (p.along (x i) (y i)))
    have h3 := sq_le_sq.mpr hi'
    have he : p.normSq*((x i)^2+(y i)^2) =
        p.across (x i) (y i)^2+p.along (x i) (y i)^2 := by unfold normSq across along; ring
    have hf : p.boundary r (x i) (y i)^2 + p.boundary (-r) (x i) (y i)^2 =
        2*(p.across (x i) (y i)^2+r^2*p.along (x i) (y i)^2) := by
      unfold boundary vx vy across along; ring
    rw [mul_assoc,he] at hi
    apply le_trans (le_abs_self b)
    apply sq_le_sq.mp
    linarith
  have hlim : Tendsto (fun i => |p.equation.shifted| / |p.boundary (-r) (x i) (y i)|)
      l (𝓝 0) := tendsto_const_nhds.div_atTop hlarge
  have he : Tendsto (fun i => |p.boundary r (x i) (y i)|) l (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [hon,hlarge.eventually (eventually_gt_atTop 0)] with i hi hpos
    have hh := (p.boundary_product hp ht hr _ _).mp hi
    rw [div_eq_iff hpos.ne',← abs_mul,hh,abs_neg]
  simpa only [boundaryDistance,zero_div] using
    he.div_const (Real.sqrt ((p.vx r)^2+(p.vy r)^2))

end GeneralConic.Pair

namespace GeneralConic.Conic
open Filter Topology

/-- Transfer the distance-limit theorem back to the original, unnormalized equation. No focus, directrix or real point need be supplied. -/
theorem hyperbola_asymptotes (q : Conic) (hd : q.det ≠ 0) (h : 0 < q.delta) :
    ∃ p : Pair, p.Valid ∧ 1 < p.t ∧ q.scale q.multiplier = p.equation ∧
    ∀ r : ℝ, r^2 = p.t-1 → ∀ (x y : ℕ → ℝ),
      (∀ᶠ i in atTop, q.eval (x i+q.centerX) (y i+q.centerY) = 0) →
      Tendsto (fun i => (x i)^2+(y i)^2) atTop atTop →
      (∀ᶠ i in atTop, |p.boundary r (x i) (y i)| ≤ |p.boundary (-r) (x i) (y i)|) →
      Tendsto (fun i => p.boundaryDistance r (x i) (y i)) atTop (𝓝 0) := by
  obtain ⟨p,hp,he,ht,_⟩ := q.hyperbola_pair hd h
  have ht' : 1 < p.t := ht ▸ q.hyperbola_gt_one hd h
  have hk := q.multiplier_ne_zero hd
  have hx : p.equation.centerX = q.centerX := by
    rw [← he,centerX,scale_delta,centerX]
    simp only [scale]
    field_simp [hk,h.ne']
    ring
  have hy : p.equation.centerY = q.centerY := by
    rw [← he,centerY,scale_delta,centerY]
    simp only [scale]
    field_simp [hk,h.ne']
    ring
  refine ⟨p,hp,ht',he,?_⟩
  intro r hr x y hon hinf hend
  apply p.asymptote_limit hp ht' hr x y _ hinf hend
  filter_upwards [hon] with i hi
  rw [hx,hy,← he,scale_eval,hi,mul_zero]

end GeneralConic.Conic
