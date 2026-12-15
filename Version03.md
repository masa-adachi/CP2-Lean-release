# LeanLevi 0.3 — Jouanolou foliations and perturbations

**December 12, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. This release treated Jouanolou foliations in every degree $d\ge2$ and sufficiently small coefficient perturbations. It also proved that compact smooth Levi-flat hypersurfaces tangent to these forms must meet their singular set. The general targets in [Targets.lean](Levi/Targets.lean) were still open at this release. See the [current README](README.md).

## 1. Coefficient criterion

The projective plane is modeled by rank-one Hermitian orthogonal projectors. The coefficients $A_i$ of `Form d` are entire homogeneous functions of degree $d+1$ with $\sum_i A_i(z)z_i=0$. The predicate `Reduced` means that the three coefficients have no common nonconstant polynomial factor. Write $\Sigma_F$ for the projective common zero set. The Jouanolou convention is
$$
J_d(z)=(z_1^d,z_2^d,z_0^d),\quad A^J(z)=z\times J_d(z),\quad
\omega_d=\sum_{i=0}^2 A_i^J(z)\,dz_i.
$$
For $A_i-A_i^J=\sum_\alpha b_{i,\alpha}z^\alpha$, put $c_i(F)=\sum_\alpha|b_{i,\alpha}|$ (the definition `Jouanolou.coefficientSize F i`). The theorem `Jouanolou.stable_coefficients` gives $\delta_d>0$ such that $\max_i c_i(F)\le\delta_d$ implies `Jouanolou.Excludes F`. The same radius yields:

| Conclusion | Lean declaration |
|---|---|
| The tangent path leaf closure meets $\Sigma_F$. | `Jouanolou.Excludes.path_closure`, `Jouanolou.stable_path_closure` |
| In any compatible atlas every regular leaf closure meets the singular set and there is no exceptional minimal set. | `Jouanolou.Excludes.leaf_closure`, `Jouanolou.Excludes.no_exceptional` |
| A compact smooth Levi-flat $K$ tangent to $F$ meets $\Sigma_F$. No ambient flow boxes are required for this result. | `Jouanolou.Excludes.smooth_hit`, `Jouanolou.stable_family` |
| These results pass to $T^*F$ for $T\in\mathrm{GL}_3(\mathbb C)$. | `Jouanolou.Excludes.pullback` |

The radius is existential and the comparison is made for chosen homogeneous representatives. The theorem `Jouanolou.counterexample_gap` gives $\max_i c_i(T^*F)>\delta_d$ for every $T$ if $F$ admits a counterexample of the indicated kind.

Writing $N=d^2+d+1$, the unperturbed singularities are precisely
$$
[\zeta:(\zeta^d)^{-1}:1],\qquad \zeta^N=1.
$$
The lemmas `Jouanolou.form_reduced` and `Jouanolou.singular_ncard` establish reduction and the count $N$. Each regular leaf closure contains at least one point in the list by `Presents.jouanolou_root`. The theorem `Jouanolou.orbit_root` treats the orbit formed by projecting and concatenating regular solution pieces of $u'=aJ_d(u)$ on $[0,1]$, where $a\in\mathbb C$ may vary between pieces.

```lean
open Levi.CP2 Levi.CP2.Jouanolou Set

example (p : P) : ∃ ζ : ℂ, ζ ^ 7 = 1 ∧ singularPoint 2 ζ ∈ closure (orbit 2 p) := by
  simpa using orbit_root (d := 2) (by decide) p
```

## 2. Comparing tangent paths and plaques in general degree

The definition `Form.pathLeaf` uses projected differentiable real paths satisfying $\sum_j A_j(u(t))u'_j(t)=0$ in the regular locus and joins the pieces projectively. A compatible `Presents F B` identifies the regular loci and supplies local holomorphic lifts and transverse differentials proportional to the form. In `Presents.leaf_of_path` the transverse derivative along each path is zero, using a complex extension of its first jet. In `Presents.leaf_subset_path`, lifted straight segments give local reachability, which propagates across a connected plaque. Thus `Presents.pathLeaf_eq` and `Presents.leaf_independent` identify the leaves at regular points, independently of the compatible atlas. At a singular point the path leaf contains its start, while the plaque leaf is empty.

The lemma `Presents.no_exceptional_iff_paths` relates the atlas condition to `F.HitsSingularities`. The lemma `minimal_iff_paths` quantifies over reduced forms with presentations. This version does not construct a presentation from an arbitrary form. The inclusion `Jouanolou.orbit_subset_path` suffices to transfer the closure conclusion from the special orbit.

## 3. The cone and stability arguments

An `Admissible F S` is a closed complex cone in $\mathbb C^3$, regular off zero, such that every direction in $\ker A$ at a nonzero point is the derivative at zero of a curve in $S$. The curve only needs complex differentiability at zero. The result `Excludes F` forbids any nonzero point in such a cone.

For the exact Jouanolou field, `Trapped.only_zero` uses the $aJ_d$ directions. Maximization of a coordinate modulus ratio on a unit sphere yields a point on a coordinate line. Cyclic permutations and diagonal transformations by roots of unity then give a point with all coordinates nonzero and argument width less than $\pi/(2d)$. At a vertex, Picard iteration, a Grönwall estimate on distance to the cone, and a one-sided limit supply the needed local solution.

Normalize $\sum r_i=1$ and $\theta_0=0$. Bounds $r_i\ge a$ and $r_i+r_{i+1}\ge b$ control the boundary, and the median argument chooses a direction that reduces positive argument width. Compactness gives width zero. For $x=r_0/r_2$ and $y=r_1/r_2$, the function
$$
V=\frac{x^{d+1}-1}{d+1}-(x-1)+\frac{y^d-1}{d}-\log y
$$
decreases in the chosen direction at equal arguments away from the radial case. Minimizing $V$ where the argument width is small gives the contradiction by continuity of the differential inequality.

For perturbations, take the upper limit of a sequence of counterexample cones. Near a regular point, correct one component of each tangent vector to enforce the nearby kernel condition. The distance estimate at nearest points gives tangent arcs in the limit without requiring a common time interval. Near a putative singularity, minimize the squared field length locally on the normalized cone. The resulting critical point condition forces the real Hermitian pairing with the linearization to vanish in the limit. After multiplication by the second component of the singular point, the pairing on $w_2=0$ is
$$
-(d+1)|w_0|^2-|w_1|^2,
$$
strictly negative on unit vectors. This is the core of `Jouanolou.upper_regular`. Cauchy estimates transfer a uniform bound on the ball of radius 3 to a $C^1$ bound on the ball of radius 2. The uniform bound follows from $3^{d+1}\max_i c_i(F)$.

To realize tangent arcs in a path closure, choose a regular $x$, a tangent $w$, and $A_i(x)\ne0$. The lemma `kernel_field` uses
$$
V(y)=\frac{A_i(y)w-(\sum_jA_j(y)w_j)e_i}{A_i(x)}.
$$
Then $V(x)=w$ and $A(y)V(y)=0$. The lemma `short_step_of_smooth` solves $u'=aV(u)$ from $y$ with endpoint error bounded by $C|a|(|a|+\|y-x\|)$. Initial points within $|a|^2$ give first-order arcs in the closure, connecting `PathInvariant.direction` with `stable_path_closure`.

## 4. General necessary conditions

| Setting | Result |
|---|---|
| Compact smooth Levi-flat $K$ and a positive-degree projective curve $C$ | $\mathcal H^1(K\cap C)>0$ and $\dim_H(K\cap C)\ge1$, also locally at each intersection. `SmoothLeviFlat.section_measure_at` and `section_dimension`. |
| Transverse projection of these intersections | At most one irreducible curve, up to scaling its equation, has an intersection point and neighborhood where the projection fails to contain a neighborhood of 0. `SmoothLeviFlat.projection_exception_unique`. |
| Regular leaf of any compatible presentation | It is noncompact even as a projective subset. `Presents.leaf_not_compact`. |
| Exceptional set $E$ and a positive-degree projective curve $C$ | Removing countably many leaves leaves $E\cap C$ uncountable. `Presents.section_after_leaves`. |
| Reduced foliation | An invariant algebraic curve exists exactly when a nonempty relatively open part of some leaf lies in a countable union of zeros of nontrivial real-valued bihomogeneous equations. In that case every regular leaf closure meets the singular set. `Presents.invariant_iff_local_cover`. |

## 5. Complement estimates

The nested cutoff data in `Levi.Complement.Nested` give $M=2m^2\int_{\mathbb R^4}\rho$, costs $c_i=t_i^2\int A_i^2$, and final error $e_n$. For $m\ne0$, compact $K$, and nonnegative $w_i$, `weighted_bound` proves
$$
\left(\sum_{i<n}w_i\right)^2(M-e_n)\le5\sum_{i<n}w_i^2 c_i.
$$
A uniform positive lower bound $\eta$ for $M-e_n$ implies $\sum_i c_i^{-1}\le5/\eta$ and $n^{-2}\sum_{i<n}c_i\to\infty$. If $c_i\le B(i+1)$ instead, then $H_n(M-e_n)\le5B$ for the harmonic number $H_n$. The lemma `impossible_of_strips_linear` gives incompatibility with the specified strip residual estimates, allowing changing metrics at each stage. The construction of such estimates from a candidate remained open.

## 6. Scope and verification

The remaining case for the minimal set conjecture included degree at least 2 without an invariant curve, outside the Jouanolou neighborhoods and their coordinate images. A global tangent extension for arbitrary Levi-flats also remained open. The section bounds do not supply that extension.

Version 0.3 had 121 library modules with 1,130 explicit theorems and lemmas. Across 122 modules including the root, 1,931 theorem declarations including generated ones were audited. The axioms detected were `propext`, `Classical.choice`, and `Quot.sound` only. The examples file contained nine checks. Run `sha256sum -c SHA256SUMS` before rebuilding and `bash bootstrap.sh` from the project root with elan, Git, Bash and network access. After setup, `bash verify.sh` reproduces the checks. Dependencies are pinned in `lake-manifest.json`. The historical build used local source copies at the same revisions through Lake's `--packages` option.

[Index](INDEX.md) · [Verification](reports/Verification.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt)

## References

- M. Corrêa and F. Reis, *Singularities in leaf closures on complex surfaces*, 2026, Sections 7–8. The argument-width and radial-ratio analysis motivates the closed-cone argument. The growing lower bound on the number of singularities per leaf closure was beyond the formalization in 0.3. [arXiv](https://arxiv.org/abs/2611.12402)
- C. Camacho, A. Lins Neto and P. Sad, *Minimal sets of foliations on complex projective spaces*, 1988. Background on intersections with projective curves and the invariant-curve case. [Numdam](https://www.numdam.org/item/PMIHES_1988__68__187_0/)
- R. Shafikov, *Levi-flats in ℂPⁿ — a survey for nonexperts*, 2025. Background on the Levi-flat question. [arXiv](https://arxiv.org/abs/2501.15710)
