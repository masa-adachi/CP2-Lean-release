# LeanLevi 0.4 — Formal results by manuscript section

**Lean 4.19.0 · Mathlib v4.19.0**. This historical release checked individual statements from the manuscript and recorded the remaining inputs in their types. The outstanding steps for the general theorems are described below. See the [current README](README.md) for the latest status.

| Manuscript | Verified result | Scope of the inputs at 0.4 |
|---|---|---|
| §2 and Lemma 2.1 | `Presents.witness_of_leaf` extracts a nonempty compact saturated set with empty interior and a transverse accumulation point. | A homogeneous form with compatible holomorphic flow boxes. Compact leaves are ruled out by earlier projective arguments. |
| Lemma 3.1 | `disk_localization` proves divergence and a limiting ratio of 1. `diskDensity_continuousOn` proves continuity. | Density defined by derivatives of holomorphic discs in a bounded planar open set. |
| Lemma 3.2 | `disk_overlap_log` gives a vanishing log ratio, `disk_overlap_gradient` controls its normalized gradient, and `overlap_energy` passes from truncated weak inequalities to the energy bound. | Disc lifting for the gradient argument. Existence of the covers and the passage from curvature to the integral inequality remained. |
| Lemma 3.3 | `glued_ratio`, `forcing_integrable` derive limits of finite sums and the forcing estimate. | Construction on the normal bundle and the differential and integral bounds on overlaps. |
| Lemma 4.1 | `transverse_area`, `Presents.infinite_area_of_leaf` prove infinite transverse area. `Initial.source_mass` gives infinite positive mass of $Q_0$ and bounded negative part. | The area result uses neither uniformization nor a null-set condition. The assertions about $Q_0$ use `Initial`. |
| Proposition 4.2 | `Initial.barriers` gives barriers, `Dirichlet.Data.weak_exists` a weak solution given a linear solver, and `Exhaustion.corrected` passes to (4.1) and (4.2). | Poisson and Dirichlet solvers, regularity, convergence, and limit tests. |
| Lemma 5.1 | `exists_on_complete` constructs compactly supported cutoffs on components of complete locally compact length spaces. `ae_chart_bound` bounds coordinate derivatives. | Completeness of $m^2g$, components, and coordinate speeds in the application. |
| Proposition 5.2 | `difference_quotient_L2`, `plaque_energy` give bounds for differences, actual second derivatives, and weighted first derivatives. | Equation (5.1), coefficient and domain hypotheses, and the test inequality from (5.4), especially near the deleted set. |
| §6 and Lemma 6.1 | Wedge cancellation and matrix estimates, `Weighted.integrable`, and `Weighted.flux_zero`. | Exterior derivative algebra, adapted frames, the two energies of (6.6), and cutoffs. |
| Proposition 2.2 and (6.9) | `MetricData.final_integral` gives $4\pi^2k^2=\int_Y\mathcal D\le0$. `Manuscript.normal_square` gets trace zero from the corrected equation. | Realization of `MetricData` including a partition for local divergence. |
| §7 and Lemma 7.2 | `unitary_contraction`, `Compatible.of_contact`, `Compatible.coefficient`, `ContactCharts.uniform`, `MovingContact.uniform` establish (7.6), the common radius, and (7.8). | Adapted coordinates, bounds at each fixed order, and common bounds on transition derivatives. |
| Proposition 7.1 | `Graph.from_real_charts` gives the holomorphic slope and `GraphView.unique` and `Prepared.extend` glue it. | Construction of `Prepared` from arbitrary smooth input. The result is a line field. |
| §8 | `MatchesOn.of_dense` and `Presents.extends_of_match` turn dense agreement into regularity and tangency. | Two-sided topology, Steinness, meromorphic Hartogs extension, clearing denominators, and reduction. |

## 1. Transverse area and the curvature argument

[ManuscriptA.lean](Levi/ManuscriptA.lean) uses a regular leaf closure avoiding singularities to obtain $K$, a box $i$, and an accumulation point $p\in T_i$. For each neighborhood $V$ of $p$ in the disc it gives
$$
\int_{V\setminus T_i}\lambda_{\mathbb D\setminus T_i}(z)^2\,dA(z)=+\infty,\qquad
\lambda_\Omega(z)=\frac{2}{\sup\{|f'(0)|:f:\mathbb D\to\Omega\text{ holomorphic},\ f(0)=z\}}.
$$
The logarithmic and Bloch-type bounds for maps omitting two points give a scale-independent lower bound on the integral over discs shrinking toward $p$. If the integral were finite, absolute continuity would contradict that bound. See [Annuli.lean](Levi/Annuli.lean), [Lattice.lean](Levi/Lattice.lean), [InfiniteArea.lean](Levi/InfiniteArea.lean), and [OverlapGradient.lean](Levi/OverlapGradient.lean).

[Source.lean](Levi/Source.lean) constructs the smooth real manifold from the standard charts. The projective volume has affine density $(1+|z|^2+|w|^2)^{-3}$, total mass $\pi^2/2$, and positive mass on every nonempty open set. In [Manuscript.lean](Levi/Manuscript.lean), `AnalyticSteps` identifies the outstanding tasks:

1. `initial` supplies $Q_0,E_0$, their limits, $(Q_0-E_0)/\sqrt{1+E_0}\in L^2$, and local volume and metric comparisons.
2. `poisson` supplies linear solvability for smooth mean-zero data, from which the barriers follow.
3. `exhaustion` supplies test inequalities, the smooth limit, and derivative convergence for approximants between the barriers.
4. `realize` supplies the corrected metric, frames, forms, reference connection, weighted energy, cutoffs, and Stokes partition. The predicate `MatchesMetric` identifies the trace, length and weight with scalar quantities. The Fubini–Study realizations of $\Delta$ and gradient length $N$ were still required.

The trace is derived in `Manuscript.residual` from the scalar equation and the two identifications. The reference normalization uses $2k$ with $(i/2)\partial\bar\partial$, giving $2(2k)^2(\pi^2/2)=4\pi^2k^2$. The compact-support integral vanishes using `LocalStokes.Partition`. The passage from almost-everywhere cutoff bounds to the corresponding partition and differential data remained. The equivalence `Manuscript.construction_iff_minimal` records the strength of the unresolved construction. Its reverse implication is vacuous if counterexamples do not exist.

## 2. Holomorphic extension and Theorem B

In [LocalSlope.lean](Levi/LocalSlope.lean), $D=f_t^{-1}\partial_t$ and the finite Taylor remainder at moving centers yield
$$
G(z,y)=\sum_{j\ge0}\frac{D^j f_z(z,0)}{j!}y^j,\qquad
G(z,f(z,t))=f_z(z,t)
$$
on a smaller box. The remainder prevents a flat error. The lemma `Graph.eq_germ` uses one-variable uniqueness on vertical slices, and `glue_near_compact` shrinks neighborhoods to glue the local representatives.

The predicate `LineAt` represents a holomorphic direction by an incident point in the dual projective plane. The predicate `Carries` imposes tangency to smooth plaques. The argument `extension_of_steps` and `theoremB_of_steps` uses `Preparation` for adapted coordinates, `Globalization` for a reduced global form agreeing densely with the local field, and Theorem A. Theorem A is stated via `Form d`, `Reduced`, and `Presents`. The smooth formulation starts from smooth foliated coordinates with holomorphic plaques.

## 3. Verification

Version 0.4 added 34 modules, 6,717 lines, and 300 explicit theorem or lemma declarations, 64 private. The library counted 155 modules, 27,688 lines, and 1,430 explicitly declared theorems or lemmas, 185 private. The audit covered 2,581 theorems in 156 modules including the root and generated declarations. The build, signature output, and example checks succeeded. The audit found only `propext`, `Classical.choice`, and `Quot.sound`, with no placeholders, project axioms, or `native_decide` in the checked declarations.

Run `sha256sum -c SHA256SUMS` before the build. With elan available, use `bash bootstrap.sh` for dependency setup and `bash verify.sh` for checks with dependencies already present.

[Index](INDEX.md) · [Verification](reports/Verification.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt)
