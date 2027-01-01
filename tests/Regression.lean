import Examples

/-! Checks the input boundary of the classification table and the construction for parabolas without a given real point. -/
namespace GeneralConic.Tests

-- Linear equations, nonzero constant equations and the zero polynomial must not enter the table.
example (d e f : ℝ) : (Conic.mk 0 0 0 d e f).classify? = none := by
  rw [Conic.classify?_eq_none]
  simp [Conic.Quadratic]

-- Covers the three cases in which exactly one quadratic coefficient is nonzero.
example : (Conic.mk 1 0 0 0 0 (-1)).classify? = some .parallel := by
  rw [Conic.classify?_of_quadratic _ (by norm_num [Conic.Quadratic])]
  norm_num [Conic.classify, Conic.delta, Conic.alpha, Conic.smallDelta, Conic.eta]

example : (Conic.mk 0 1 0 0 0 0).classify? = some .intersecting := by
  rw [Conic.classify?_of_quadratic _ (by norm_num [Conic.Quadratic])]
  norm_num [Conic.classify, Conic.delta, Conic.alpha, Conic.shifted]

example : (Conic.mk 0 0 1 1 0 0).classify? = some .parabola := by
  rw [Conic.classify?_of_quadratic _ (by norm_num [Conic.Quadratic])]
  norm_num [Conic.classify, Conic.delta, Conic.alpha]

-- The quadratic part is y², the constant term is nonzero, and the origin is not on the curve.
example : let q := Conic.mk 0 0 1 1 0 3
    ∃ p : Pair, p.Valid ∧ p.t = 1 ∧ ∀ x y, p.Locus x y ↔ q.eval x y = 0 := by
  intro q
  obtain ⟨p,hv,_,ht,_,hl⟩ := q.parabola_pair
    (by norm_num [q, Conic.det, Conic.delta, Conic.alpha]) (by norm_num [q, Conic.delta])
  exact ⟨p,hv,ht,hl⟩

-- The other direction of the B = 0 case in (4.2), with normal vector (0,1).
example : let q : Conic := ⟨1,0,0,0,1,0⟩
    q.parabolicPair.a = 0 ∧ q.parabolicPair.b = 1 ∧ q.UniquePair q.parabolicPair := by
  intro q
  refine ⟨?_,?_,q.parabolic_formula (by norm_num [q,Conic.det,Conic.delta,Conic.alpha])
    (by norm_num [q,Conic.delta])⟩ <;>
    norm_num [q,Conic.parabolicPair,Conic.paired,Conic.paraA,Conic.paraB]

-- Changing the overall sign or scale of the directrix equation must not count as a new solution.
example : (Examples.Hyperbola.first.rescale (-3)).Same Examples.Hyperbola.first := by
  exact Pair.same_symm _ _ ⟨-3,by norm_num,rfl⟩

-- The main theorem takes only conditions on the original equation; no normal vector or focus is supplied.
example : let q := Examples.Hyperbola.curve
    q.ExactlyTwo (q.explicitPair 1) (q.explicitPair (-1)) := by
  intro q
  apply q.hyperbola_two
  · norm_num [q,Examples.Hyperbola.curve,Conic.det,Conic.delta,Conic.alpha]
  · norm_num [q,Examples.Hyperbola.curve,Conic.delta]

end GeneralConic.Tests
