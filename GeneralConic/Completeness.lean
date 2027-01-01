import GeneralConic.Representations

noncomputable section
namespace GeneralConic.Conic
variable (q : Conic)

/-- Different ways of writing the same line are not counted twice. -/
def UniquePair (p : Pair) : Prop :=
  q.Represents p ∧ p.t = q.eccSq ∧ ∀ r, q.Represents r → r.Same p

/-- Both representatives are solutions, their foci and directrices differ, and they exhaust all valid representations. -/
def ExactlyTwo (p r : Pair) : Prop :=
  q.Represents p ∧ q.Represents r ∧ p.t = q.eccSq ∧ r.t = q.eccSq ∧
  (p.u,p.v) ≠ (r.u,r.v) ∧ (∃ x y, p.line x y = 0 ∧ r.line x y ≠ 0) ∧
  ∀ s, q.Represents s → s.Same p ∨ s.Same r

theorem unique_of_match {p : Pair} (hd : q.det ≠ 0) (hx : q.HasPoint)
    (hp : q.Represents p) (ht : p.t = 1) : q.UniquePair p := by
  refine ⟨hp,(q.eccSq_of_locus p hd hx hp.1 hp.2).symm,?_⟩
  intro r hr
  obtain ⟨c,hc,hs⟩ := q.align hd hx hp hr
  have ha := p.axes hp.1
  have hp' := p.constant_spec
  rw [ht] at ha hc hp'
  have h := p.equation.unique_constant ha (p.det_negative hp.1) hc hp'
  rwa [h,p.recover hp.1] at hs

private theorem distinct_lines {p r : Pair} (hp : p.Valid) (ha : p.a = r.a)
    (hb : p.b = r.b) (hc : p.c ≠ r.c) : ∃ x y, p.line x y = 0 ∧ r.line x y ≠ 0 := by
  have hn : p.a^2+p.b^2 ≠ 0 := hp.1.ne'
  let x := -p.c*p.a/(p.a^2+p.b^2)
  let y := -p.c*p.b/(p.a^2+p.b^2)
  have he : p.line x y = 0 := by
    unfold Pair.line x y
    field_simp [hn]
    ring
  refine ⟨x,y,he,fun hz => hc ?_⟩
  unfold Pair.line at he hz
  rw [ha,hb] at he
  linarith

/-- The input is two explicit solutions that can be checked directly, with the same coefficient ratio. -/
theorem two_of_match {p r : Pair} (hd : q.det ≠ 0) (hx : q.HasPoint)
    (hΔ : q.delta ≠ 0) (hp : q.Represents p) (hr : q.Represents r)
    (hm : p.equation = r.equation) (ha : p.a = r.a) (hb : p.b = r.b) (hc : p.c ≠ r.c) :
    q.ExactlyTwo p r := by
  have ht := (q.eccSq_of_locus p hd hx hp.1 hp.2).symm
  have hu := (q.eccSq_of_locus r hd hx hr.1 hr.2).symm
  have he := ht.trans hu.symm
  have hr' : p.equation.paired p.a p.b p.t r.c = r := by
    rw [hm,ha,hb,he,r.recover hr.1]
  have hd' : p.equation.delta ≠ 0 := by
    obtain ⟨k,hk,hk'⟩ := q.proportional_of_same_zeros p.equation hd hx
      (fun x y => (hp.2 x y).symm.trans (p.locus_iff hp.1 x y))
    rw [← hk',scale_delta]
    exact mul_ne_zero (pow_ne_zero 2 hk) hΔ
  have hn := p.equation.different_foci (p.axes hp.1) hc
  rw [p.recover hp.1,hr'] at hn
  refine ⟨hp,hr,ht,hu,hn,distinct_lines hp.1 ha hb hc,?_⟩
  intro s hs
  obtain ⟨z,hz,hsg⟩ := q.align hd hx hp hs
  obtain ⟨c,d,_,_,_,hall⟩ :=
    p.equation.two_constants (p.axes hp.1) (p.det_negative hp.1) hd'
  have hrc : p.equation.constantEq p.a p.b p.t r.c := by
    rw [hm,ha,hb,he]
    exact r.constant_spec
  have hz' : z = p.c ∨ z = r.c := by
    have h1 := hall _ p.constant_spec
    have h2 := hall _ hrc
    have h3 := hall _ hz
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hc (h1.trans h2.symm)).elim
    · rw [h1,h2]; exact h3
    · rw [h1,h2]; exact h3.symm
    · exact (hc (h1.trans h2.symm)).elim
  rcases hz' with h | h
  · left; rwa [h,p.recover hp.1] at hsg
  · right; rwa [h,hr'] at hsg

/-- Extract the quadratic-coefficient equations from one known normalized solution, for use by the piecewise formulas. -/
theorem normalized_axes (hd : q.det ≠ 0) (hx : q.HasPoint) (hn : q.Noncircle) :
    ∃ a b, Axes (q.scale q.multiplier) a b q.eccSq := by
  obtain ⟨p,hp,he⟩ := q.exists_pair hd hx hn
  refine ⟨p.a,p.b,?_⟩
  rw [q.eccSq_of_pair p hp (q.multiplier_ne_zero hd) he,he]
  exact p.axes hp

end GeneralConic.Conic
