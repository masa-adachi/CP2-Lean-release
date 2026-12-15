# LeanLevi 0.2 — Algebraic obstructions for minimal sets and Levi-flats in CP²

**December 12, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. This note records 0.2. [Version03.md](Version03.md) describes the next release and the [README](README.md) gives the current results. The two propositions `SmoothNonexistence` and `MinimalSetConjecture` in [Targets.lean](Levi/Targets.lean) still had open general cases in 0.2.

## 1. Verified cases

| Hypothesis | Conclusion | Main declarations |
|---|---|---|
| An invariant algebraic curve | All regular leaf closures meet the singular set and no exceptional minimal set exists. The curve may be singular or reducible. | `Presents.closure_of_curve`, `Presents.no_exceptional_of_curve` |
| Degree 0 or 1 | The same conclusion holds. | `Presents.leaf_closure_low_degree` |
| Any degree | There is a singular point and there are no compact embedded regular leaves. | `Presents.singular`, `Presents.no_compact_leaf` |
| A regular leaf closure meets some positive-degree projective curve in at most countably many points | The leaf closure meets the singular set. | `Presents.closure_of_countable_section` |
| A regular leaf closure is covered by countably many real-algebraic zero sets | The leaf closure meets the singular set. | `Presents.closure_of_countable_cover` |
| A nonempty relatively open part of a compact smooth Levi-flat has such a cover | Such a Levi-flat does not exist. No global extension or nonvanishing gradient of the equations is required. | `SmoothLeviFlat.no_countable_cover_at`, `no_real_algebraic` |
| A global tangent foliation is regular along the candidate and has an invariant algebraic curve or has degree at most 1 | Such a Levi-flat does not exist. | `Presents.no_smooth_of_curve`, `Presents.no_smooth_low_degree` |

A countable cover uses nonzero polynomials $G_j(x,y)$ homogeneous of positive degree in the first variables and real valued on $y=\bar x$. This includes real-valued equations of bidegree $(m_j,m_j)$ with $m_j>0$. For every nonzero representative $x$, some $G_j(x,\bar x)$ vanishes. Degrees may be unbounded and a single equation can be repeated. Arbitrary local real-analytic equations lie outside this result.

## 2. Definitions

- [Projective.lean](Levi/Projective.lean) and [Affine.lean](Levi/Affine.lean) model $P$ by $vv^*/\|v\|^2$, proving the scalar equivalence, quotient topology, compactness, and three affine charts.
- [Smooth.lean](Levi/Smooth.lean) starts with nonempty compact $K\subset P$ and ambient $C^\infty$ coordinates $(z,s,r)\in\mathbb C\times\mathbb R^2$ near each point. The hypersurface is $r=0$ and plaques at fixed $s$ are holomorphic in $z$. Constructing these coordinates from a vanishing Levi form is outside the formalization.
- [ProjectiveFoliation.lean](Levi/ProjectiveFoliation.lean) describes `Form d` by entire homogeneous coefficients $A_i$ of degree $d+1$ with $\sum_i A_i(v)v_i=0$. The predicate `Reduced` excludes common nonunit factors. The predicate `Presents F B` requires the atlas to cover the regular locus, to have local holomorphic lifts of inverse boxes, and to have transverse differentials proportional to the form by a nonzero factor. The lemma `Presents.finite_singular_iff` identifies finiteness of the singular set with reduction. At this release, the atlas was supplied.
- [Minimal.lean](Levi/Minimal.lean) defines an exceptional minimal set as an inclusion-minimal, nonempty compact saturated set in the regular locus. A compact leaf in the predicate `CompactLeaf` locally fits in a single plaque in a suitable box.
- [Pencil.lean](Levi/Pencil.lean) gives compatible charts for $A=(-v_1,v_0,0)$. The lemmas `Pencil.reduced`, `Pencil.presents`, and `Pencil.vertex_mem_closure` show that the pencil is reduced and that its unique singularity $[0:0:1]$ belongs to every regular leaf closure.

## 3. Algebraic density and sections

The lemmas `HasDiscs.meets` and `HasDiscs.intersects` concern nonempty compact sets that carry a nonconstant holomorphic disc at each point. Such a set meets every positive-degree projective hypersurface. Any two such sets intersect, by a closest-pair argument using the first nonzero terms of the two discs. These results give connectedness of smooth Levi-flats and uniqueness of exceptional minimal sets of a given foliation.

Given a homogeneous equation on a compact regular saturated set, choose an irreducible equation $G$ of minimal degree on a minimal subset. The differential $dG$ is proportional to the defining form. Elimination shows that the corresponding minors are divisible by $G$. This Darboux identity saturates the critical zero set. The lemma `Presents.critical` gives a critical point, so minimality forces the gradient to vanish on the set, contradicting the minimal degree via a nonzero partial derivative. This proves `Presents.dense_cone`. An invariant curve would meet the compact saturated set in another nonempty compact regular saturated set satisfying an equation. At low degree the existence of an invariant line is proved directly. A compact embedded leaf gives a homogeneous equation using a finite disc cover and high-order vanishing.

For an exceptional set $S$ and a positive-degree curve, the intersection is perfect and nonempty. Persistence of zeros on nearby plaques gives the local step and Baire gives uncountability. For an irreducible curve, excluding the finite locus of vanishing of an appropriate minor leaves uncountably many transverse intersections. See [PerfectSection.lean](Levi/PerfectSection.lean) and [CountableSection.lean](Levi/CountableSection.lean).

## 4. Real-algebraic covers of smooth Levi-flats

The set `SmoothCore K f` consists of points at which $f$ vanishes along every disc germ in $K$ through the point. Such germs have constant local real transverse parameter. The core is closed and still carries disc germs. Two nonempty cores intersect, and the intersection carries discs. Irreducible factors and finite intersections of distinct projective curves then give one equation for all algebraic plaques when any exist. A homogeneous polynomial vanishing on a nonempty relatively open subset of a smooth real hypersurface is identically zero by the rank of the differential and induction in degree. Hence nonalgebraic plaques form an open dense locus.

If $G(v(z),\overline{v(z)})=0$ along the lift of a nonalgebraic plaque, polarization gives the corresponding two-variable identity. Uniqueness of the homogeneous equation in each variable yields $G=0$. With countably many equations, Baire on a common disc and real-analytic uniqueness give one equation vanishing on a germ. For an exceptional minimal set, density of each leaf supplies nonalgebraic plaques everywhere. See [DiscDensity.lean](Levi/DiscDensity.lean), [BaireDisc.lean](Levi/BaireDisc.lean), and [CountableCover.lean](Levi/CountableCover.lean).

## 5. Remaining cases at 0.2

The equivalence `minimal_iff_closures` states the leaf-closure version. The lemma `Presents.counterexample` extracts a unique exceptional minimal set from a closure avoiding the singular locus. The set is connected with empty interior and no isolated transverse points, and satisfies the algebraic density constraints above. The residual case includes foliations of degree at least 2 without an invariant algebraic curve. In `minimal_iff_restricted`, the predicate `ObstructionClass` incorporates minimality through `Remaining.exceptional`.

For smooth Levi-flats, `smooth_of_extension` requires both `Extends` for every candidate and the minimal set conjecture. The real-algebraic results do not settle the general real-analytic or smooth cases.

On the complement, `Levi.Complement.Test.lower_bound` gives for $m\ne0$ and an admissible test $T$
$$
2m^2\int_{\mathbb R^4}(1+|x|^2)^{-3}\,dx
\le T.\mathrm{error}+5T.\mathrm{cost}.
$$
The terms are a truncated squared residual and a squared cutoff rate times energy. [LocalStokes.lean](Levi/LocalStokes.lean) cancels the exact integral in coordinates. [Reference.lean](Levi/Reference.lean) and [FS.lean](Levi/FS.lean) give the positive reference integral. [Flux.lean](Levi/Flux.lean) bounds the boundary term. The lemma `Approximation.impossible` excludes a sequence with vanishing error and cost, but constructing the metrics, frames, partitions, and cutoffs from an arbitrary candidate remained open, as did the geometric inputs of `RankOne.closures`.
