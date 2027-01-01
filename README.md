# A Lean 4 formalization of general conics

English | [简体中文](README.zh-CN.md)

This project formalizes the results of the paper *Unified Expressions for the Eccentricity, Foci, and Directrices of General Conics and Criteria for Degeneracy*. For a conic given by its general equation

$$Ax^2+Bxy+Cy^2+Dx+Ey+F=0,$$

the paper expresses the eccentricity, the foci and the directrices directly in the six real coefficients, and classifies all degenerate and non-real cases. Theorem, lemma and equation numbers below are those of the paper: Theorem 2.4 (classification), Theorem 3.1 (eccentricity), Theorems 4.1 and 4.2 (directrices and foci).

**Status.** With Lean 4.19.0 and Mathlib v4.19.0, the 23 proof modules and 6 example modules build without warnings. The counterexample and regression files and 19 groups of SymPy tests pass. A full audit of the project finds only the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

**Scope.** All six branches of Theorems 4.1 and 4.2 are verified in Lean. A nondegenerate parabola has exactly one focus–directrix pair; a real noncircular ellipse and a nondegenerate hyperbola each have exactly two. Different multiples of the same directrix equation are not counted twice. The geometric conclusions of the nine-class table, the equivalence with the classical invariant criteria, and the distance limit for asymptotes are also checked.

**Limits.** The project verifies the mathematical statements listed below. It does not reproduce every intermediate step of the paper, and it does not verify the general theorems of external references. The companion program [`conic_analysis.m`](matlab/conic_analysis.m) is tested numerically with GNU Octave; it has not been run in MATLAB here, and no general floating-point error bound is proved.

## Where to start

| Paper | Source | Main declarations |
|---|---|---|
| Definitions 2.1–2.3, (2.1)–(2.9) | [Definitions](GeneralConic/Definitions.lean), [CoefficientMatching](GeneralConic/CoefficientMatching.lean), [Proportionality](GeneralConic/Proportionality.lean) | `Conic`, `Pair`, `Pair.Locus`, `Pair.represents`, `proportional_of_same_zeros` |
| Theorem 2.4, Appendix A | [Classification](GeneralConic/Classification.lean), [ParallelLines](GeneralConic/ParallelLines.lean), [Geometry](GeneralConic/Geometry.lean), [InvariantTable](GeneralConic/InvariantTable.lean) | `classify`, `classify?`, `classify_degenerate`, `classification_geometry`, `invariant_classification`, `square_identity` (A.2), `hyperbolic_factors_paper` |
| Theorem 3.1, (3.1)–(3.8), (3.14) | [Eccentricity](GeneralConic/Eccentricity.lean), [Focus](GeneralConic/Focus.lean) | `eccentricity_equation`, `eccSq_of_pair`, `eccSq_of_locus`, `focus_directrix` |
| Lemma 3.2, (3.9)–(3.11), Appendix B | [Center](GeneralConic/Center.lean), [Proportionality](GeneralConic/Proportionality.lean) | `reflection`, `translate`, `center_of_symmetry_iff` |
| Lemma 3.3, (3.12), (3.13) | [Asymptotes](GeneralConic/Asymptotes.lean), [AsymptoteLimit](GeneralConic/AsymptoteLimit.lean) | `sec_half`, `eccSq_from_angle`, `hyperbola_asymptotes` |
| Remarks 3.4 and 3.5 | [ConjugateHyperbola](GeneralConic/ConjugateHyperbola.lean), [Invariants](GeneralConic/Invariants.lean) | `conjugate_factorization`, `root_selection`, `scale_selection` |
| Theorems 4.1 and 4.2, (4.1)–(4.21) | [ExplicitFormula](GeneralConic/ExplicitFormula.lean) and the modules it imports | `explicit_formula`, `explicit_represents`, `parabolic_formula`, `ellipse_two`, `hyperbola_two` |
| Section 5, (5.1)–(5.11) | [Examples](Examples.lean) | three examples, each checked by the piecewise formulas, by coordinate transformation, and against the formulas of reference [13] |

## Building and checking

The project is pinned to Lean 4.19.0 and Mathlib v4.19.0 (see the [Mathlib toolchain file](https://github.com/leanprover-community/mathlib4/blob/v4.19.0/lean-toolchain)). You need Git and [elan](https://github.com/leanprover/elan). The first build needs network access for the compiler, the dependencies and the Mathlib cache. In this directory run

```bash
bash scripts/check.sh
```

The script builds `GeneralConic` and `Examples`, then runs the [counterexamples](tests/Issues.lean), the [regression tests](tests/Regression.lean) and the [axiom audit](tests/Audit.lean). The audit traverses every project module imported by the two entry points and fails on any project-defined axiom, placeholder proof, or dependency outside the three standard axioms.

Keep `lake-manifest.json` with the project. The script runs `lake update` only when there is no manifest, and `lake exe cache get` when the Mathlib build cache is missing. To work around a linker problem on recent macOS, the script sets `MACOSX_DEPLOYMENT_TARGET=13.0` by default; set it yourself before running Lake commands by hand.

The independent algebra checks use SymPy:

```bash
python3 -m venv .venv
.venv/bin/python3 -m pip install -r requirements.txt
.venv/bin/python3 tests/check_algebra.py
```

They use rational numbers and symbolic radicals and do not need MATLAB. If `octave-cli` is installed, the companion program can be tested as well:

```bash
.venv/bin/python3 tests/check_octave.py
```

This compares the three examples of the paper pair by pair, in the order of the subscripts used in the paper, and checks the printed type for 13 classification inputs, including inputs whose discriminant quantities are not exactly zero in floating point.

## Conventions

- The cross term is $Bxy$, so the off-diagonal entries of the coefficient matrix are $B/2$. `delta` is Δ and `smallDelta` is δ.
- `Pair.t` is the square of the eccentricity, and the distance definition uses the positive square root. The variable t that the paper uses in Section 4 for the ratio of the normal components is a different quantity.
- `Pair.Valid` requires a nonzero normal vector, a positive squared eccentricity, and a focus not on the directrix. Following the paper, the circle is treated separately and is not given a finite directrix.
- `Conic.scale k = p.equation` expresses the matching of all six coefficients. Writing the same directrix with a different multiple changes the proportionality factor; it equals −sgn(det M) only after the normalization used in the paper.
- `Conic.shifted` and the center formulas are meaningful only when Δ ≠ 0. Given `hq : q.Quadratic`, use `q.classify hq` and `q.classify_degenerate hq`. For arbitrary coefficients use `q.classify?`, which returns `none` when A, B, C are all zero. The functions are over the real numbers; no floating-point solver is provided.

## How to read the main theorem

- Given `hd : q.det ≠ 0`, `hp : q.HasPoint` and `hn : q.Noncircle`, call `q.explicit_formula hd hp hn`.
- `q.explicitPair 1` takes the upper sign and `q.explicitPair (-1)` the lower sign, corresponding to subscripts 1 and 2 in the paper. For a parabola the two values coincide. `UniquePair` and `ExactlyTwo` are statements about all valid representations satisfying the original distance definition.
- For a specific type use `parabolic_formula`, `ellipse_two` or `hyperbola_two`. The last two also state that the two foci differ, the two directrices differ, and there are no other solutions.

## Companion MATLAB program

[`matlab/conic_analysis.m`](matlab/conic_analysis.m) implements the formulas numerically. `conic_analysis(A, B, C, D, E, F)` prints the type of the conic and, for a real nondegenerate conic, its eccentricity, foci and directrices, and plots the curve. It runs in MATLAB and in GNU Octave. Tests for zero use a relative tolerance (default 1e-9), which can be changed with a seventh argument.

## License

Released under the [MIT License](LICENSE). The license covers the source code in this repository (the Lean project, its tests and the companion MATLAB program); it does not cover the text of the paper.

## Citation

If you use this code, please cite the paper; see [`CITATION.cff`](CITATION.cff).
