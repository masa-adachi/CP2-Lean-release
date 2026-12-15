# LeanLevi 0.5 — Gluing the initial metric

**December 13, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. At this release both general theorems still had unresolved steps. See the [current README](README.md).

Version 0.5 connects the gluing of the initial metric in §3 with the transverse area divergence of Lemma 4.1 and the barriers in Proposition 4.2. It also adds a difference-quotient test starting from a local weak equation and constructs local graphs with compatible projective conormals from smooth Levi-flat coordinates.

## 1. A global comparison weight from a leaf closure

In [GlobalWeight.lean](Levi/GlobalWeight.lean), `Presents.weight_of_leaf` starts with a homogeneous form, compatible holomorphic flow boxes, and a regular leaf closure avoiding singularities. It extracts a nonempty compact saturated set $K$ with empty interior and a transverse accumulation point. On $Y=\mathbb{CP}^2\setminus K$, it constructs the continuous weight
$$
 W=1+\sum_l\chi_l(\lambda_{j(l)}\circ t_{j(l)})^2\ge1 .
$$
Here $\lambda_i=2/R_i$ and $R_i$ is the supremum of the absolute derivative at the origin among discs centered at the given point in the transverse complement. The weight diverges toward $K$ and $\int_Y W\,dV_{\rm FS}=\infty$. In a flow box $i$ about $x\in K$,
$$
\lim_{Y\ni y\to x}\frac{W(y)}{\lambda_i(t_i(y))^2}=c_i(x)\in(0,\infty).
$$
The lemma `Transition.density_ratio` gives the overlap limit and `BoxPartition.envelope_mass` uses lower bounds and the coordinate formula for projective volume. This step uses no uniformization, bundle metric, Poisson solver, or measure-zero assumption on $K$.

For the distinct metric quantity $E_0$, [WeightComparison.lean](Levi/WeightComparison.lean) proves `Background.uniform_comparison`, giving $C^{-1}(1+E_0)\le W\le C(1+E_0)$ on $Y$ with the supplied background. The constant may depend on the foliation. The comparison alone supplies neither completeness nor the curvature equation.

## 2. Manuscript correspondence

| Manuscript | Main Lean declarations | Scope at 0.5 |
|---|---|---|
| §2 and Lemma 2.1 | `Presents.witness_of_leaf`, `Presents.weight_of_leaf` | Extract $K$ and give the divergent projective weight. |
| §3 and (3.1) | `transition_exists`, `Presents.forward_box_analytic`, `exists_boxPartition` | Identify the complements in transverse transitions and construct a smooth finite partition with support in the boxes. |
| Lemma 3.1 | `disk_localization`, `diskDensity_continuousOn` | Boundary divergence, localization ratio tending to 1, and interior continuity. |
| (3.2), (3.4) | `UniformizedAt.log_density`, `disk_overlap_equation` | Smoothness and curvature of the planar density with the lifting hypothesis. Pullback to the manifold uses `Background.pull`. |
| Lemma 3.2 | `Transition.estimates`, `plane_energy` | $h\to0$, $\|Dh\|/\lambda_i\to0$, and (3.3), using lifts for the original transverse domains. |
| Lemma 3.3 | `Background.lemma_3_3`, `Background.local_energy` | With background and lifts, obtain the limits, (3.5), and energy. The formula (3.6) is in `Background.curvature_formula`. |
| Lemma 4.1 | `transverse_area`, `Background.lemma_4_1` | Transverse area divergence without uniformization. The initial metric then gives divergence of the integral of $Q_0^+$ and a lower bound for $Q_0$. |
| Proposition 4.2 | `Background.barriers`, `Exhaustion.corrected` | Construct barriers given a linear Poisson solver. Equations (4.1) and (4.2) follow given the solution sequence and its limit data. |
| Lemma 5.1 and Proposition 5.2 | `CompleteCutoff.exists_on_complete`, `Plaque.Weak.interior` | Construct cutoffs on complete length spaces and derive the difference equation and (5.3) from the weak identity. The geometric application remains. |
| §6 and Proposition 2.2 | `MetricData.final_integral`, `Manuscript.normal_square` | Obtain $4\pi^2k^2\le0$ given the geometric data and correction. |
| §7 and Proposition 7.1 | `SmoothLeviFlat.local_graph`, `SmoothLeviFlat.framed`, `Manuscript.preparation_of_contact` | Construct local graphs, conormals, and slope frames. Uniform normalization and moving-center contact are still required. |
| §8 | `Presents.extends_of_match`, `Manuscript.theoremB_of_inputs` | Given a reduced global presentation with dense agreement, verify regularity and tangency on the hypersurface. |

## 3. Data used for the initial metric and the main implications

[Background.lean](Levi/Background.lean) specifies the frame log lengths $b_i$, transverse covector squared norms $a_i=|dt_i|_g^2>0$, the length and curvature trace, and local formulas for the Laplacian. The construction from the Fubini–Study metric and $\mathcal O(d+2)$ remained to be supplied. Affine change of variables and comparison in flow boxes were available.

The scalar change of metric is $r=\sum_l\chi_l(\log\lambda_{j(l)}-b_{j(l)})$. Then $L_{0,i}=b_i+r$ and $v_i=L_{0,i}-\log\lambda_i$. The quantities $E_0,Q_0$ are the background square length multiplied by $e^{2r}$ and the background trace plus $\Delta r$. The lemmas `error_zero`, `length_ratio`, `length_growth`, and `length_not_integrable` give $v_i\to0$, $E_0/\lambda_i^2\to a_i(x)$, divergence, and nonintegrability. No uniformization is used for these assertions.

The predicate `DiskLifting` supplies locally unbranched test-disc lifts. An unbranched transverse covering gives it by `CoveredTransversals.lifting`. With this input, [PlaneEnergy.lean](Levi/PlaneEnergy.lean) uses smooth cutoffs, the derivative on the zero set, and Fatou's lemma for (3.3). Applying these bounds to the nonlinear finite sum and the mixed terms in (3.6) gives $Q_0/E_0\to1$ and $(Q_0-E_0)/\sqrt{1+E_0}\in L^2(Y)$. The construction `Background.initial` in [Gluing.lean](Levi/Gluing.lean) consequently supplies the earlier growth, ratio, forcing, and comparison inputs.

In [ManuscriptGluing.lean](Levi/ManuscriptGluing.lean), `Manuscript.theoremA_of_inputs` uses `RemainingInputs`. The equivalence `Manuscript.inputs_iff_minimal` has a vacuous reverse implication when there are no counterexamples. Thus supplying those arguments by hypothesis leaves a task as strong as the conjecture. The remaining analytic work included the covers, background, Poisson solver, solution sequence, and realization of the forms and integrals. The local `Weak` formulation requires the identity for compactly supported locally Lipschitz tests, energy, ellipticity, coefficient derivative bounds, and cutoff estimates. The formal argument handles differences and passes to the cutoff limit at a fixed increment.

The conditional `Manuscript.theoremB_of_inputs` also uses `ContactInput` and `Globalization`. The former supplies common `ContactCharts` and `MovingContact`. The latter supplies a reduced global presentation agreeing densely with the local field on a smaller neighborhood. The smooth statement starts from foliated coordinates with holomorphic plaques.

## 4. Verification

The release added 50 modules, giving 205 modules under `Levi/` and 33,499 lines. It exposed three existing auxiliary lemmas in `Translation.lean`. There were 1,724 explicit theorem and lemma declarations (248 private), up by 294. The audit covered 3,089 theorem declarations across 206 modules, including the root and generated lemmas. Build, signatures, and 18 examples succeeded. The dependency audit reported only `propext`, `Classical.choice`, and `Quot.sound`. The checked code used no placeholders, custom axioms, or `native_decide`. Run `sha256sum -c SHA256SUMS` before rebuilding, `bash bootstrap.sh` for dependency setup, and `bash verify.sh` for the checks.

[Index](INDEX.md) · [Axiom audit](reports/Verification.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt)
