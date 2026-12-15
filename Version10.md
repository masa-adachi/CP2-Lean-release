# LeanLevi 0.10 release notes

[Project README](README.md) · [Previous release](Version09.md)

**LeanLevi 0.10.0 · December 13, 2026** · Lean 4.19.0 and Mathlib v4.19.0

**Cone-metric proof · December 14, 2026.** [PencilTheorem.lean](Levi/PencilTheorem.lean) proves that no reduced projective foliation on the complex projective plane admits a nonempty compact nonsingular real analytic invariant hypersurface. The inputs are a homogeneous form, its compatible regular atlas, real analytic defining functions and saturation. The proof derives avoidance of singularities, separation, existence and variation of the cone metrics, and the contradiction between the residue and the flux. [The proof guide](ConePencil.md) explains these steps and the precise connection with the manuscript.

For a real analytic Levi-flat without a specified ambient foliation, the corollaries first obtain an ambient form by the collar and rational extension arguments. The cone-metric proof has its own nonexistence argument. Its scope is real analytic hypersurfaces. The statements about arbitrary smooth Levi-flats and exceptional minimal sets use the earlier proof.

```lean
import Levi.PencilTheorem
open Levi.ConePencil

#check no_invariant_hypersurface
#check no_real_analytic_levi_flat
#check no_real_analytic_plaques
#print axioms no_invariant_hypersurface
```

Version 0.10 reorganizes the proofs from 0.9. It preserves the statements, hypotheses, and names of the main theorems and factors out shared proof steps into lemmas. All 4,432 public declarations from the previous release retain their types. Use `import Levi` to load the complete library.

## Changes in 0.10

### Projective coordinates and flow boxes

- [ProjectiveTools.lean](Levi/ProjectiveTools.lean) collects the choice of representatives, scaling invariance (`point_smul`), and holomorphy of affine coordinates pulled back to the cone. Existing names, including `ConeMetric.chart_point`, remain available.
- In [LocalCovector.lean](Levi/LocalCovector.lean), `LiftedBoxes.sectionThrough` constructs a local section through a specified homogeneous representative. `ConeAtlas.coeff_ne` then evaluates the transverse differential on that section.
- In [LocalDirects.lean](Levi/LocalDirects.lean), `LiftedBoxes.plaqueDisc` constructs a disc from a plaque. In the other direction, `ConeAtlas.plaque_germ` in [LocalSaturated.lean](Levi/LocalSaturated.lean) shows that the disc image contains a neighborhood in the plaque. The conversion previously present in an example is available to the library as `Presents.holomorphicBoxes`.

### Shared steps in Theorems A and B

In [ExtensionCriteria.lean](Levi/ExtensionCriteria.lean), `ConnectedLineField U L` records the connected open domain and the holomorphic line field. The lemma `near` chooses a connected neighborhood. The lemma `form_of_germs` constructs a reduced global homogeneous form from a slope on one open set and propagates the agreement throughout the neighborhood. Both [LocalObstruction.lean](Levi/LocalObstruction.lean) for Theorem A and [ManuscriptCollar.lean](Levi/ManuscriptCollar.lean) for Theorem B use this argument.

### Manuscript §§7–8

- [NineSystem.lean](Levi/NineSystem.lean) groups the bounds in (7.5) into `AxisBounds` and `SlopeChangeBounds`. The construction of `FormalCharts` names its fields explicitly so that each constant can be traced to its use. [NineSeries.lean](Levi/NineSeries.lean) separates the coefficient estimate (7.8) from holomorphic extension.
- [TenMaximum.lean](Levi/TenMaximum.lean) separates vanishing by the maximum principle from the choice of coefficients by finite-dimensional linear algebra. [TenIndependent.lean](Levi/TenIndependent.lean) treats the choice of a nonzero dilation parameter and the reindexing separately. [TenGlobal.lean](Levi/TenGlobal.lean) separates the construction of linear dependencies from the contradiction that yields rationality.

### Module dependencies

The counts below are the numbers of distinct transitive project modules imported, excluding the module itself and external Lean and Mathlib dependencies.

| Module | 0.9 | 0.10 |
|---|---:|---:|
| `LocalCovector` | 392 | 8 |
| `LocalField` | 393 | 29 |
| `LocalSaturated` | 392 | 101 |
| `NineSystem` | 188 | 117 |
| `TenGlobal` | 439 | 115 |
| `RealPlaque` | 418 | 30 |
| `ManuscriptLocal` | 449 | 428 |
| `ManuscriptConclusion` | 454 | 459 |

In the 0.10 release, the number of direct imports in [Levi.lean](Levi.lean) fell from 478 to 14, covering all 483 library modules at the time. With the pencil extension, the root has 19 direct imports and covers 629 library modules. In files that use a focused import, explicitly import any additional lemmas required. For example, `Levi.RealPlaque` converts real coordinates to holomorphic plaque coordinates, and the nonexistence conclusion is in `Levi.ManuscriptSmooth`.

## Verification records

The following checks cover the project with the cone-metric extension.

- The [axiom audit](reports/Verification.txt) checked 7,372 theorem declarations, including generated lemmas. It also printed the dependencies of 122 selected declarations. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`.
- The [signature report](reports/Signatures.txt) lists the main statements. Search for `Levi.ConePencil.AnalyticHypersurface` and `Levi.ConePencil.no_invariant_hypersurface` to see the geometric hypotheses.
- The [proof route checks](reports/ProofRoute.txt) examine 17 proofs. The invariant theorem reaches the real analytic reduction, the construction of the ordinary metrics, the variation formula, the critical limits, the residue computation and the flux contradiction. Its dependencies exclude the previous nonexistence theorems, the global extension argument and the conditional pencil criteria.
- The [kernel replay](reports/Replay.txt) checked 11,262 declarations across 630 modules including the root. This count includes 78 repeated theorem proofs. Replay used prebuilt Lean and Mathlib dependencies and excluded 2,433 compiler-generated `unsafe` helpers and six `partial` declarations.
- The [public API comparison](reports/API.txt) checks names, declaration kinds, universe parameters and types against the 4,432 public declarations from 0.9. All 4,432 retain their types. The current total is 6,349, including 1,901 new declarations in the pencil extension since 0.10. A separate comparison with the preceding pencil snapshot also preserved all 5,908 signatures. Proof terms and definition bodies may differ.
- The [examples](reports/Examples.txt) include a pencil of projective lines and [a local consequence of the cone proof](CP2Examples.lean). At some regular point of the hypersurface the plaque contains exterior points arbitrarily close to that point. The [real-coordinate example](reports/RealPlaqueExample.txt) uses the noncompact hypersurface $\mathbb C\times\mathbb R$.

The [incremental rebuild](reports/Rebuild.txt) and the [six focused import tests](reports/EntryPoints.txt) record the original 0.10 release. The separate patch `CP2-Lean-0.9-to-0.10.patch` covered 47 Lean source files in that release.
