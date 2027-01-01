import GeneralConic.Center
import GeneralConic.Eccentricity

/-! Take a real point of a nondegenerate curve as origin and compare two curves along the gradient and tangent directions.
The second intersection point is eliminated using the pencil of lines through the origin, and the resulting one-variable polynomial identity is turned back into relations between coefficients. -/
noncomputable section
namespace GeneralConic

private theorem other_root {q r d m : ℝ} (hd : d ≠ 0)
    (h : ∀ u : ℝ, u*(q*u+d) = 0 → u*(r*u+m) = 0) :
    q * ((m*q) - d*r) = 0 := by
  by_cases hq : q = 0
  · rw [hq, zero_mul]
  have hu := h (-d/q) (by rw [mul_div_cancel₀ _ hq]; ring)
  have hn : -d/q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hd) hq
  have hr := (mul_eq_zero.mp hu).resolve_left hn
  field_simp [hq] at hr
  exact mul_eq_zero_of_right _ (by linarith)

open Polynomial in
private theorem compare_forms (a b c d A B K D E : ℝ) (ha : a ≠ 0) (hd : d ≠ 0)
    (h : ∀ u v : ℝ, a*v^2+b*u*v+c*u^2+d*u = 0 →
      A*v^2+B*u*v+K*u^2+D*u+E*v = 0) (u v : ℝ) :
    A*v^2+B*u*v+K*u^2+D*u+E*v = (D/d)*(a*v^2+b*u*v+c*u^2+d*u) := by
  let f : ℝ[X] := C a*X^2+C b*X+C c
  let g : ℝ[X] := (C D+C E*X)*f-C d*(C A*X^2+C B*X+C K)
  -- Keep the factor f, to avoid dividing by zero in directions parallel to an asymptote.
  have hfg : f*g = 0 := by
    apply Polynomial.funext
    intro s
    simp only [g, f, eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X, eval_zero]
    apply other_root hd
    intro z hz
    have hh := h z (s*z) (by linear_combination hz)
    linear_combination hh
  have hf : f ≠ 0 := by
    intro hz
    have he (s : ℝ) : a*s^2+b*s+c = 0 := by
      simpa [f] using congrArg (Polynomial.eval s) hz
    apply ha
    linarith [he 0, he 1, he (-1)]
  have hg := (mul_eq_zero.mp hfg).resolve_left hf
  have he (s : ℝ) : (D+E*s)*(a*s^2+b*s+c)-d*(A*s^2+B*s+K) = 0 := by
    simpa only [g, f, eval_mul, eval_sub, eval_add, eval_C, eval_pow, eval_X, eval_zero]
      using congrArg (Polynomial.eval s) hg
  have hE : E = 0 := by
    apply mul_left_cancel₀ ha
    linear_combination (he 2 - 3*he 1 + 3*he 0 - he (-1))/6
  subst E
  rw [div_mul_eq_mul_div, eq_div_iff hd]
  linear_combination -(v^2+u*v)/2 * he 1 - (v^2-u*v)/2 * he (-1) + (v^2-u^2)*he 0

namespace Conic
variable (q r : Conic)

/-- Six values determine all coefficients of two polynomials of degree at most two. -/
theorem eval_ext (h : ∀ x y, q.eval x y = r.eval x y) : q = r := by
  have h0 := h 0 0
  have h1 := h 1 0
  have h2 := h (-1) 0
  have h3 := h 0 1
  have h4 := h 0 (-1)
  have h5 := h 1 1
  cases q
  cases r
  simp only [eval] at h0 h1 h2 h3 h4 h5
  congr 1 <;> linarith

-- With (x,y) as origin, take coordinates u, v along (l,m) and (m,-l).
private def frame (x y l m : ℝ) : Conic :=
  ⟨q.A*l^2+q.B*l*m+q.C*m^2, 2*(q.A-q.C)*l*m+q.B*(m^2-l^2),
    q.A*m^2-q.B*l*m+q.C*l^2, l*q.dx x y+m*q.dy x y,
    m*q.dx x y-l*q.dy x y, q.eval x y⟩

private theorem frame_eval (x y l m u v : ℝ) :
    (q.frame x y l m).eval u v = q.eval (x+l*u+m*v) (y+m*u-l*v) := by
  simp only [frame, eval, dx, dy]
  ring

private theorem frame_surjective (x y l m : ℝ) (hd : l^2+m^2 ≠ 0) (X Y : ℝ) :
    ∃ u v : ℝ, x+l*u+m*v = X ∧ y+m*u-l*v = Y := by
  refine ⟨(l*(X-x)+m*(Y-y))/(l^2+m^2), (m*(X-x)-l*(Y-y))/(l^2+m^2), ?_, ?_⟩
  · field_simp [hd]
    ring
  · field_simp [hd]
    ring

/-- Take a real point of the curve as origin. The tangential quadratic coefficient is −4 det M and the normal linear coefficient is the squared norm of the gradient. -/
private theorem scale_of_inclusion (hd : q.det ≠ 0) (hp : q.HasPoint)
    (h : ∀ x y, q.eval x y = 0 → r.eval x y = 0) : ∃ k, q.scale k = r := by
  obtain ⟨x,y,hxy⟩ := hp
  let l := q.dx x y
  let m := q.dy x y
  let f := q.frame x y l m
  let g := r.frame x y l m
  have ha : f.C ≠ 0 := by
    change q.A*(q.dy x y)^2-q.B*q.dx x y*q.dy x y+q.C*(q.dx x y)^2 ≠ 0
    rw [← q.gradient_det hxy]
    exact mul_ne_zero (by norm_num) hd
  have hn : l^2+m^2 ≠ 0 := by
    intro hz
    have hl : l = 0 := by nlinarith [sq_nonneg m]
    have hm : m = 0 := by nlinarith [sq_nonneg l]
    simp [f, frame, hl, hm] at ha
  have hd' : f.D ≠ 0 := by
    change l*l+m*m ≠ 0
    simpa only [sq] using hn
  have he : f.E = 0 := sub_eq_zero.mpr (mul_comm m l)
  have hf : f.F = 0 := hxy
  have hg : g.F = 0 := h x y hxy
  have h1 (u v : ℝ) : f.eval u v = f.C*v^2+f.B*u*v+f.A*u^2+f.D*u := by
    rw [eval, he, hf]
    ring
  have h2 (u v : ℝ) : g.eval u v = g.C*v^2+g.B*u*v+g.A*u^2+g.D*u+g.E*v := by
    rw [eval, hg]
    ring
  have hs := compare_forms f.C f.B f.A f.D g.C g.B g.A g.D g.E ha hd' (by
    intro u v hv
    rw [← h1, show f = q.frame x y l m from rfl, frame_eval] at hv
    rw [← h2, show g = r.frame x y l m from rfl, frame_eval]
    exact h _ _ hv)
  refine ⟨g.D/f.D, eval_ext _ _ ?_⟩
  intro X Y
  obtain ⟨u,v,rfl,rfl⟩ := frame_surjective x y l m hn X Y
  rw [scale_eval, ← q.frame_eval, ← r.frame_eval]
  exact ((h2 u v).trans ((hs u v).trans (congrArg (fun z => g.D/f.D*z) (h1 u v).symm))).symm

/-- Two equations of the same nondegenerate real conic are proportional with a nonzero factor. The second equation is not assumed to be nondegenerate. -/
theorem proportional_of_same_zeros (hd : q.det ≠ 0) (hp : q.HasPoint)
    (h : ∀ x y, q.eval x y = 0 ↔ r.eval x y = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ q.scale k = r := by
  obtain ⟨k,hk⟩ := q.scale_of_inclusion r hd hp (fun x y => (h x y).mp)
  refine ⟨k,?_,hk⟩
  intro hz
  have he := q.eval_ext (q.scale k) (by
    intro x y
    have hr : (q.scale k).eval x y = 0 := by rw [scale_eval, hz, zero_mul]
    rw [hr]
    exact (h x y).mpr (hk ▸ hr))
  have ht := congrArg det he
  rw [scale_det, hz] at ht
  exact hd (by simpa using ht)

/-- Uniqueness of the eccentricity needs only that the distance definition gives the same real point set. -/
theorem eccSq_of_locus (p : Pair) (hd : q.det ≠ 0) (hp : q.HasPoint) (hv : p.Valid)
    (hl : ∀ x y, p.Locus x y ↔ q.eval x y = 0) : q.eccSq = p.t := by
  obtain ⟨k,hk,he⟩ := q.proportional_of_same_zeros p.equation hd hp
    (fun x y => (hl x y).symm.trans (p.locus_iff hv x y))
  exact q.eccSq_of_pair p hv hk he

/-- Lemma 3.2. For a nondegenerate curve with real points, the center of symmetry is characterized by invariance of the real point set under reflection in it. -/
theorem center_of_symmetry_iff (hd : q.det ≠ 0) (hp : q.HasPoint) (h k : ℝ) :
    (∀ x y, q.eval (2*h-x) (2*k-y) = 0 ↔ q.eval x y = 0) ↔
      q.dx h k = 0 ∧ q.dy h k = 0 := by
  rw [← q.symmetry_iff h k]
  constructor
  · intro hs
    let s : Conic := ⟨q.A,q.B,q.C,q.D-2*q.dx h k,q.E-2*q.dy h k,
      q.F+2*h*q.dx h k+2*k*q.dy h k⟩
    have he (x y : ℝ) : q.eval (2*h-x) (2*k-y) = s.eval x y := by
      have hr := q.reflection h k x y
      simp only [s, eval] at hr ⊢
      linear_combination hr
    obtain ⟨w,_,hw⟩ := q.proportional_of_same_zeros s hd hp (by
      intro x y
      rw [← he]
      exact (hs x y).symm)
    -- Reflection preserves the quadratic terms. The three quadratic coefficients are not all zero, so the factor must be 1.
    have hw1 : w = 1 := by
      by_contra hw0
      have hz (z : ℝ) (e : w*z = z) : z = 0 :=
        (mul_eq_zero.mp (show (w-1)*z = 0 by linarith)).resolve_left (sub_ne_zero.mpr hw0)
      have hA := hz q.A (congrArg A hw)
      have hB := hz q.B (congrArg B hw)
      have hC := hz q.C (congrArg C hw)
      simp [det, delta, alpha, hA, hB, hC] at hd
    intro x y
    rw [he, ← hw, scale_eval, hw1, one_mul]
  · intro hs x y
    rw [hs x y]

end Conic
end GeneralConic
