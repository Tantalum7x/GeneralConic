import GeneralConic

noncomputable section
namespace GeneralConic.Examples.Parabola

def curve : Conic := ⟨225, -240, 64, 986, -1836, -3179⟩
def solution : Pair := ⟨8, 15, 102, -77/17, -36/17, 1⟩

theorem quadratic : curve.Quadratic := by norm_num [curve, Conic.Quadratic]

theorem parameters :
    curve.delta = 0 ∧ curve.alpha = -386201104 ∧ curve.classify quadratic = .parabola ∧
    curve.eccentricity = 1 := by
  norm_num [curve, Conic.classify, Conic.eccentricity, Conic.eccSq, Conic.delta, Conic.alpha]

theorem matching : curve.scale 1 = solution.equation := by
  norm_num [curve, solution, Conic.scale, Pair.equation, Pair.normSq]

theorem geometry (x y : ℝ) : solution.Locus x y ↔ curve.eval x y = 0 := by
  have hv : solution.Valid := by norm_num [solution, Pair.Valid, Pair.normSq, Pair.line]
  exact solution.represents hv one_ne_zero matching x y

end GeneralConic.Examples.Parabola
