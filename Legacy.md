# Manuscript correspondence for LeanLevi 0.1

This historical note maps the original 21 modules to Parts I–VI of the manuscripts. See the [current README](README.md) for the scope of the CP² proofs.

## Main conditional conclusions

| Lean declaration | Verified inference | Required inputs |
|---|---|---|
| `Levi.Conclusions.boundary_square` | Nonpositive self-intersection from two exact forms and boundary estimates | `BoundaryData` for each candidate hypersurface |
| `Levi.RankOne.closures` | Each regular leaf closure meets the singular set | `Geometry` and `OnWitness` |
| `Levi.Conclusions.lifted_line` | The inverse image of the candidate under the additive universal covering contains a nonconstant complex affine line | `BoundaryData`, the base-point intersection formula, holomorphic fiber data, surjectivity, and a complex line in the kernel |

The structure `Geometry` packages three inputs for a rank-one intersection form: the flat case when the real Chern class vanishes, Bott vanishing in the absence of singularities, and restriction to a compact regular leaf. The statement `OnWitness` asks for `SingularGeometry` on the complement of each nonempty compact regular saturated set with empty interior and a transverse accumulation point. With a positive self-intersection fixed, `SingularGeometry.nonpos` makes this an obstruction to existence. Conversely, if such a set does not exist, the universal input holds vacuously. The same qualification applies to `onBoundary`.

## I–II. Numerical constraints on fake projective planes

[Curvature.lean](Levi/Curvature.lean) normalizes curvature to $-4$. Given a differential inequality at a maximum and two harmonic-mean identities, it uses the maximum of a continuous function and a third-moment estimate. For $u=2(m+1)$ with $m\ge1$ it gives $\beta>4u/3$, hence $-4-\beta<-28/3$. The stronger constant $-68/7$ uses a strict comparison of averages with the model. The module also derives the Schwarzian variance identity from an integrated Bochner identity and related inputs.

[Caps.lean](Levi/Caps.lean) handles the cap degree, isotropic dimension bound, and exclusion of the second candidate by signature and parity. The finite cover, characteristic-class estimates, signature formula, and geometric group identification are inputs. Developing map multivaluedness, probabilistic ray tracing, and boundary uniqueness were beyond this release.

## III (revision 2) and IV. Normal bundles and regularity

- [Forms.lean](Levi/Forms.lean) uses Hermitian matrix components to show that a rank-one form has square zero and to establish square completion, the trace-zero sign, and equality conditions.
- [Transgression.lean](Levi/Transgression.lean) computes frame changes, wedge signs, local cancellation, and two transgressions in a complex algebra with graded product rules and double-complex identities. [Integration.lean](Levi/Integration.lean) turns the pointwise bounds into integral formulas.
- [Barrier.lean](Levi/Barrier.lean) gives comparison by contact at a maximum, the $r^{7/4}$ barrier, and estimates from differentiating and squaring on a transition strip. For $\varepsilon=t^4$, the squared residual integral is $O(t^{12}+t^2)$.
- The lemma `half_energy` in [Chern.lean](Levi/Chern.lean) proves $4\pi^2s\le\tfrac12\int(Q-E)^2$. The real number $s$ is identified with self-intersection through the assumed reference integral.
- [Jets.lean](Levi/Jets.lean) obtains a uniform transverse radius from transition identities, truncated substitution bounds, the maximum principle, and Cauchy estimates. Differentiating finite Taylor polynomials at moving centers identifies their limit with the actual slope at fixed leaf coordinate.
- [Straighten.lean](Levi/Straighten.lean) proves holomorphic convergence for normalized contractions and straightening of a real curve. The lemma `of_contracting` in [FlowBox.lean](Levi/FlowBox.lean) applies this to complex flow boxes.

The remaining geometric steps were uniform coordinates and transitions for arbitrary smooth Levi-flats, joint holomorphy and extension, selection of contractions from positive curvature, construction of global connections and primitives, Stokes and Chern–Weil, and regular solutions on truncated domains with interior estimates.

## V. Exceptional minimal sets

[Minimal.lean](Levi/Minimal.lean) defines leaves by plaque chains with open transverse coordinates. It proves existence of minimal subsets in compact Hausdorff spaces, saturation of closures, propagation of isolated transverse points, and extraction of a compact leaf. The equivalence `Atlas.no_exceptional_iff` relates nonexistence of a nonempty compact minimal saturated set avoiding the singular locus to
$$
\forall x\in X_{\mathrm{reg}},\qquad
\overline{L_x}\cap\operatorname{Sing}\mathcal F\ne\varnothing .
$$
The type `Boxes` in [FlowBox.lean](Levi/FlowBox.lean) uses partial homeomorphisms to the unit bidisc with analytic and transverse coordinate changes. Analytic structure outside the regular locus and isolated singularities are not required. The predicate `Boxes.LeviFlat` specifies a nonempty compact set given locally by a noncritical equation $\operatorname{Im}\varphi(t)=0$ compatible with these boxes.

[Transverse.lean](Levi/Transverse.lean) treats comparison and gluing of densities, energy from weak test inequalities, difference quotients, and nonintegrability. [Dirichlet.lean](Levi/Dirichlet.lean) uses a supplied linear solver, order preservation, barriers, and adjoint tests on a fixed domain. Monotone iteration and dominated convergence give the weak solution for the specified family of tests.

Near a rough closed set, the method uses the combined density and a cutoff on the combined primitive. The lemma `SingularGeometry.toSingular` derives the cutoff identity from compact-support cancellation. The lemma `Singular.integral_formula` takes limits, and `rigidity` gives almost-everywhere vanishing in the equality case. [RankOne.lean](Levi/RankOne.lean) connects the rank-one intersection argument to the topological reduction. At this release, transverse uniformization, geometric overlap estimates, elliptic limits on varying domains, leafwise derivative bounds, complete-metric cutoffs with flux bounds, and the construction of `OnWitness` remained to be supplied.

## VI. Complex tori

- [Flat.lean](Levi/Flat.lean) proves Hahn–Banach separation, support properties of positive functionals, and saturation of the support using local tests. The lemma `Conclusions.trace_from_atlas` applies this to plaque chains.
- [Scroll.lean](Levi/Scroll.lean) treats quotients by periods, residue balance, a local equation at a pole, the Levi form of an exhaustion in complex line directions, and strip orbit counts. [Stein.lean](Levi/Stein.lean) gives compact sublevel sets and the obstruction to holomorphic separation under translation invariance.
- The lemma `PlaqueData.tube` in [Tube.lean](Levi/Tube.lean) derives the common analytic normal form $z=H(t\exp(a(w)))$ using Liouville and Phragmén–Lindelöf, assuming linearized holonomy, lattice overlap formulas, and uniform Taylor remainders at every order.
- [Gauss.lean](Levi/Gauss.lean) proves matrix positivity in the nonprojective case, elimination of base points by intersection numbers, descent from dense regular fibers, and propagation on connected fibers. The lemma `lifted_line` in [Conclusions.lean](Levi/Conclusions.lean) lifts the fiber using a covering presentation with a nonconstant complex line in the kernel.

The geometric constructions still required complex tori and elliptic quotients, Hartogs extension, divisor intersection formulas, Kodaira's projectivity criterion, existence of an elliptic direction, simultaneous linearization of holonomy, propagation to a global normal form, identification of strip orbits with complement components, and the Levi problem. Higher-dimensional nonexistence is also outside this note.

Start with the statement types in [Conclusions.lean](Levi/Conclusions.lean) and [RankOne.lean](Levi/RankOne.lean), then follow dependencies through [Applications.lean](Levi/Applications.lean). The original verification inputs include the two `ExactIntegral` fields in `BoundaryData` and the `pde`, `intA`, `intD`, `fluxBound`, and `compactStokes` fields in `SingularGeometry`. The complement data are defined on its subtype and require no extension across the deleted set.
