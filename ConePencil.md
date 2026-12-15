# Hyperbolic cone metrics on a pencil of lines

**LeanLevi 0.10 extension · 14 December 2026**

[Main theorem](Levi/PencilTheorem.lean) · [Signatures](reports/Signatures.txt) · [Dependency checks](reports/ProofRoute.txt) · [Index](INDEX.md)

## What is proved

[The main invariant theorem](Levi/PencilTheorem.lean) rules out a nonempty compact nonsingular real analytic hypersurface in the complex projective plane that is saturated by a reduced projective foliation. The degree is arbitrary. Singular points of the foliation may initially lie on the hypersurface. There is no assumption on the type of these singularities, the topology of the complement, or the existence and variation of the metrics.

```lean
import Levi.PencilTheorem
open Levi.ConePencil

#print AnalyticHypersurface
#print Levi.CP2.Form.Reduced
#print Levi.CP2.Presents
#print Levi.Minimal.Atlas.Saturated
#check no_invariant_hypersurface
#check no_real_analytic_levi_flat
#check no_real_analytic_plaques
#check no_analytic_levi_flat
#print axioms no_invariant_hypersurface
```

| Theorem in `Levi.ConePencil` | Geometric input |
|---|---|
| [no_invariant_hypersurface](Levi/PencilTheorem.lean) | A reduced homogeneous form, its compatible atlas, a compact real analytic hypersurface and saturation by the leaves. |
| [no_invariant_analytic](Levi/PencilAnalyticConclusion.lean) | Local holomorphic flattenings and a reduced form tangent to the plaques. |
| [no_analytic_levi_flat](Levi/PencilAnalyticConclusion.lean) | A compact Levi-flat given by local holomorphic flattenings. |
| [no_real_analytic_levi_flat](Levi/PencilTheorem.lean) | Real analytic defining equations and a smooth foliated atlas with holomorphic plaques. |
| [no_real_analytic_plaques](Levi/PencilTheorem.lean) | The same defining equations with smooth real plaque charts whose tangent planes are complex lines. |

The first two statements use the pencil argument directly. For the last three, [the extension step](Levi/PencilExtension.lean) obtains a global reduced form by constructing a collar, extending a slope rationally and propagating agreement. [ProofRoute.lean](ProofRoute.lean) checks these dependencies separately. The pencil argument does not establish a claim about arbitrary exceptional minimal sets or a Levi-flat of only smooth regularity. The earlier proofs of those statements use other arguments.

## From defining equations to a foliation without singularities on the hypersurface

In each affine chart [AnalyticHypersurface](Levi/PencilDefining.lean) requires a real analytic function $r$ with nonzero differential and local zero set $M$. The coefficients of the defining form of the foliation are homogeneous of degree $d+1$, annihilate the radial direction and have no common nonunit factor. [Presents](Levi/ProjectiveFoliation.lean) identifies the domain of its regular flow boxes and the derivative of their transverse coordinate. Such an atlas exists for every form by `Form.hasPresentation`. Saturation propagates membership in $M$ along finite chains of plaques. At a singular point the leaf is empty.

**Exclusion of singularities.** In an affine chart write the two coefficients of the foliation as $a,b$. Write $u,v$ for the coefficients of the complex covector $dr-i\,dr\circ J$. At regular points saturation gives $av=bu$ on $M$. At a singular point both sides vanish. If such a point existed, the proof would choose a real two-dimensional slice of $M$ through it whose tangent vectors span the complex plane of dimension two. [Complexification](Levi/PencilSurfaceExtension.lean) extends the parametrization and $u,v$ to a complex bidisc. The proof bounds the norm of the complexified coefficient of order $n$ by $2^n$ times the original norm. The [identity theorem in the two coordinates](Levi/PencilSurfaceIdentity.lean) extends the relation throughout the germ. Since $u$ or $v$ is a unit, the common zero set there is the zero set of one holomorphic function. It cannot be isolated. The [complexified parametrization](Levi/PencilSurfacePatch.lean) is locally injective at the center. This contradicts finiteness of the singular set of a reduced form. See [regular_compact](Levi/PencilSurfaceRegular.lean).

**Straightening and separation.** Restrict $r$ to a transverse complex line in a regular flow box. Its real differential is nonzero because it vanishes on the plaque directions and is nonzero in the ambient chart. The [real analytic curve](Levi/PencilAnalyticCurve.lean) has a regular holomorphic parametrization after complexifying its real parameter. Inverting that parametrization gives [a local equation](Levi/PencilAnalyticSlice.lean) $\operatorname{Im}v=0$ with $dv\ne0$. [Submersion coordinates](Levi/PencilSubmersion.lean) give holomorphic flattenings. A [two-sheeted covering](Levi/PencilSurvivorSeparation.lean) records the two choices of local side labels. Lifts on the three affine charts agree by connectedness of their overlaps, giving disjoint open sides with common frontier $M$.

## Constructing the pencil and its ordinary metrics

**Choice of center.** On a complexified plaque with homogeneous lift $x(w)$, the inflection equation is $DA(x)[x']\cdot x'=0$. If this vanished identically on the plaque, its tangent line would be invariant. A regular compact saturated set rules that out. At a zero of order $n+1$ the $n$th derivative has a simple zero. Analytic implicit functions and a countable cover therefore suffice to cover the real inflectional conormals by curves. The corresponding family of lines is null in the affine cone. Avoiding it together with the bad Gauss values yields simple contacts on $M$ and a distinguished line transverse to $M$ with simple roots. The center avoids $M$ and its tangent line avoids singularities. The proof works with the polar polynomial at singularities as well.

**Ordinary parameters.** In coordinates with center $[0:0:1]$, use $[t:1:w]$ on the affine pencil. Write $P(t,w)=F.A([t,1,w])_2$. The exceptional affine set is exactly the union of the multiple-root parameters and the projected real contacts. A polynomial discriminant gives finiteness of the first set. The holomorphic normal form $v=q(t)+\xi^2$ near simple real contacts gives a finite cover of the second by smooth arcs. Only containment in the arcs is used. The union is compact and satisfies the covering estimate needed for Stokes' theorem.

**Planar construction.** At a transverse intersection each side has points on the line. Choose $a$ on the opposite side and set $s=(w-a)^{-1}$. The side in this coordinate is a bounded open domain, possibly disconnected. Its entire frontier is the inverse image of $M$. Exactly one side contains the center $s=0$. The reduced logarithm $H$ in this chart solves

$$
\Delta H=4|P_a|^2e^{2H}, \qquad \rho_a=|P_a|e^H.
$$

Analytic boundary coordinates are normalized by arclength. Their heights and model potentials agree on overlaps up to the sign choice of the transverse coordinate. A cutoff extends the model over the core. The proof constructs harmonic extension on disks, solves the harmonic Dirichlet problem by Perron's method, obtains the shifted linear solver and uses ordered barriers and exhaustion. Interior compactness follows from gradient estimates, diagonal subsequences and elliptic regularity. The earlier assumptions of linear solvability and subsequence compactness have been discharged.

At a zero of finite order $m$ the circumference divided by radial length tends to $2\pi(m+1)$. Every $C^1$ path in the domain tending to a boundary point has infinite length under the coefficient hypotheses above. With $\delta(s)=\operatorname{dist}(s,D^c)$ the stronger boundary limit is $\delta\rho_a\to 1/2$.

**Coordinate changes.** The coefficient in the omitted-point chart comes from the same homogeneous form. In the affine chart the reduced logarithm is

$$
U(t,w)=H((w-a)^{-1})-\log|(w-a)^{d+2}|.
$$

The vertical Jacobian accounts for the two extra powers. The curvature equation holds across the zeros without division by $P$. The converse change of chart extends smoothly across $s=0$ on each fixed ordinary fiber. The proof places no smoothness condition on how the omitted points are chosen on different fibers. To study variation, it holds the two omitted points fixed at a reference parameter.

## Differentiation in the parameter

The proof uses two regions on the same reference fiber. On the core, $f$ is a difference quotient of the reduced logarithm $U$ in a fixed chart. Near the boundary a [holomorphic leaf motion](Levi/PencilMotionGlue.lean) $T$ follows the foliation. Here $g$ is the corresponding quotient of the pulled-back log density

$$
U(t,T(t,w))+\log|P(t,T(t,w))\,T_w(t,w)|.
$$

Both quotients use the same base increment. A [chain rule along the intervening segment](Levi/PencilMotionError.lean) uses only continuity of the spatial derivative to control $g(w)-f(T(t,w))$. In particular its limit exists before parameter differentiability has been proved.

The [height](Levi/PencilHeight.lean) $y$ is harmonic where $0<y<3$, vanishes on the boundary and is locally bounded by a constant times the Euclidean boundary distance. The core is $y\ge1$. The equations have the form

$$
|\Delta f-cf|\le4B,\qquad \Delta g=c'g,\qquad c,c'\ge0 .
$$

Here $B$ also bounds the two errors in [matching the coordinates](Levi/PencilMatching.lean). Write $m=\sup_{y\ge1}|f|$ and bound the core radius by $R$. The collar comparison gives $|g|\le(m+B)y/3$. On the inner interface $y=1$ the local inverse of $T$ has height at most two. The core comparison thus gives

$$
m\le \tfrac23(m+B)+B+BR^2,\qquad
m\le5B+3BR^2,\qquad |g|\le(2B+BR^2)y .
$$

The [two maximum principle arguments](Levi/PencilTwoRegions.lean) work for every sufficiently small nonzero real increment. The quotient on the core has a smooth subsequential limit on compact interior sets. Near the boundary the same correction term occurs for every limit. Subtracting a fixed limit cancels this term. The difference solves a homogeneous linear equation and tends to zero on the boundary. [Uniqueness](Levi/PencilCommonTrace.lean) therefore gives convergence at moving interior points. [Spatial differentiation of the equation](Levi/PencilSpatialRegular.lean) supplies the mixed derivatives. [First variation of the pulled-back density](Levi/PencilMotionVariation.lean) and the collar estimate give $r=O(\delta)$, where $\delta$ denotes distance to the boundary.

## Energy, critical values and the residue

The coefficient $B$ is the finite sum of the local expression (7) over the actual affine polar divisor at an ordinary parameter. The degree calculation gives $d$ roots. On the distinguished member there are $d-1$ finite roots and the branch through the center. The analytic implicit function theorem supplies the moving branches. On a change of frame the correction is holomorphic along them, so its contribution to $\partial_{\bar t}B$ vanishes.

With this regularity and decay, Green's formula on the two cuts gives (9).

$$
\partial_{\bar t}B(t)=\frac{4}{\pi}\sum_D\int_D
\left(|\partial_{\bar w}r|^2+2\rho^2|r|^2\right)\,dA_w\ \geq\ 0.
$$

The proof controls the corrected flux at simple poles and derives the slicing condition from the analytic boundary. For each critical parameter, [comparison in surviving charts](Levi/PencilSurvivor.lean) gives local lower bounds and a common boundary profile. Interior clusters use a fixed circle and a disk integral. Real contacts use a [holomorphic quadratic normal form](Levi/PencilMorse.lean), a half-disk barrier and a rescaled gradient estimate. [Degeneration](Levi/PencilCriticalAssembly.lean) now follows for the actual solutions. Every cluster has a limit and no roots escape. This gives a continuous extension of the coefficient across the critical set.

At infinity use the parameter $z=1/t$ and write $\widetilde B(z)=-B(1/z)/z^2$. Omit a point of the opposite side on the distinguished line. In this [bounded coordinate](Levi/PencilExceptionalMetric.lean) homogeneity removes the apparent singularity from the vertical coefficient. Local comparison and an interior gradient bound suffice for the metric contributions after multiplication by $z$. The central branch supplies the principal term by applying the exceptional chart expansion to a model with zero reduced logarithm. The finite branches make no contribution to the scaled limit. [The proved limit](Levi/PencilExceptional.lean) is

$$
\lim_{z\to0}z\widetilde B(z)=\frac{(d+2)^2}{2}.
$$

For $d=3$ the coefficient is $25/2$. Thus the limit of $tB(t)$ is strictly negative, forcing negative flux of $(\operatorname{Re} B,-\operatorname{Im} B)$ across large squares. Off the critical set its divergence is nonnegative. A grid argument bounds the total perimeter of cells meeting the exceptional arcs. Uniform continuity makes the flux error there tend to zero, contradicting the negative outer flux.

## Relation to the intermediate criteria

The original [conditional criterion](Levi/PencilCriterion.lean) remains available. [The final proof](Levi/PencilFinal.lean) directly derives the ordinary estimates and degeneration for the constructed pencil. The scaled limit above suffices for the flux argument. The proof does not assert the stronger joint differentiable extension at infinity in `Distinguished` or a continuous remainder for the actual metric after subtraction of the pole. Neither `SolvedPencil.Estimates` nor the conditional criterion is a dependency of the final theorem.

## Guide to the source

| Draft | Lean entry points |
|---|---|
| §1 | [Selection](Levi/PencilSelection.lean), [inflections](Levi/PencilPlaque.lean), [incidence](Levi/PencilIncidence.lean), [discriminant](Levi/PencilDiscriminant.lean), [contact locus](Levi/PencilContactLocus.lean) |
| §2 | [Sides](Levi/PencilSides.lean), [arclength](Levi/PencilArcLength.lean), [Perron](Levi/PencilPerron.lean), [exhaustion](Levi/PencilExistence.lean), [boundary trace](Levi/PencilReference.lean), [angle and length](Levi/PencilDensity.lean), [distance](Levi/PencilDistance.lean) |
| §3 | [Parameter derivatives](Levi/PencilParameter.lean), [compactness](Levi/PencilCompact.lean), [quotients](Levi/PencilQuotients.lean), [ordinary limits](Levi/PencilOrdinaryLimits.lean) |
| §§4–5 | [Variation](Levi/PencilVariation.lean), [slices](Levi/PencilSliceBoundary.lean), [collar flux](Levi/PencilCollarFlux.lean), [moving roots](Levi/PencilRawPiece.lean), [cuts](Levi/PencilCuts.lean), [regular fibers](Levi/PencilRegular.lean) |
| §§6–7 | [Interior clusters](Levi/PencilDiskLimit.lean), [frame changes](Levi/PencilTransition.lean), [exceptional member](Levi/PencilExceptionalMetric.lean), [residue](Levi/PencilResidue.lean) |
| §§8–9 | [Normal form](Levi/PencilNormalForm.lean), [boundary comparison](Levi/PencilBoundary.lean), [interior control](Levi/PencilInterior.lean), [critical fibers](Levi/PencilCritical.lean) |
| §10 | [Stokes](Levi/PencilStokes.lean), [infinity](Levi/PencilInfinity.lean), [assembly](Levi/PencilAssembly.lean), [solved pencil](Levi/PencilConstruction.lean), [geometric contradiction](Levi/PencilFinal.lean), [main theorems](Levi/PencilTheorem.lean) |
