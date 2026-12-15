# Exceptional minimal sets and smooth Levi-flat hypersurfaces in CP²

**LeanLevi 0.9.0 · December 13, 2026** · Lean 4.19.0 and Mathlib v4.19.0

Version 0.9 proves both target propositions with the definitions from [Targets.lean](Levi/Targets.lean) and supplies versions stated in local coordinates. The entry point is [ManuscriptConclusion.lean](Levi/ManuscriptConclusion.lean). Names below generally omit `Levi.CP2`.

The source manuscript is *Exceptional Minimal Sets and Smooth Levi-Flat Hypersurfaces in the Complex Projective Plane* (December 12, 2026, 13 pages, SHA-256 `1af347e51edd28e464401820f0a7d6523bd12a6d5d7a202adf75a908238984ee`). The formal proof changes the coordinates in §7 and uses analytic discs and finite-dimensional linear algebra for §8.

| Result | Lean declaration | Input |
|---|---|---|
| Theorem A for leaf closures | `Manuscript.theoremA_local` | Holomorphic flow boxes and a regular starting point |
| Nonexistence of regular compact saturated sets | `HolomorphicBoxes.noRegularCompact` | Holomorphic flow boxes |
| Nonexistence of exceptional minimal sets | `HolomorphicBoxes.noExceptional`, `minimalSetConjecture` | Local and homogeneous presentations, respectively |
| Theorem A for tangent paths | `Manuscript.theoremA_paths` | A homogeneous 1-form and a starting point |
| Theorem B in real coordinates | `noRealPlaqueLeviFlat` | Smooth real foliated coordinates with complex plaque tangent planes |
| Original formulation of Theorem B | `smoothNonexistence` | Smooth foliated coordinates with holomorphic plaque parameters |
| Both theorems together | `both_local`, `both_conjectures` | The local and original formulations, respectively |

## 1. Formal statements

The space `P` consists of rank-one orthogonal projectors $vv^*/\|v\|_2^2$ for $v\in\mathbb C^3\setminus\{0\}$. By `mk_eq_iff`, two representatives give the same point exactly when they differ by a nonzero scalar. The chart `chart i` is the standard affine chart on $v_i\ne0$.

### 1.1. Theorem A in local coordinates

```lean
theorem Manuscript.theoremA_local (B : Boxes P I) (h : HolomorphicBoxes B)
    (p : P) (hp : B.atlas.regular p) :
    (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty
```

The type `Boxes` in [FlowBox.lean](Levi/FlowBox.lean) consists of coordinates onto unit bidiscs. The transition maps are holomorphic, with the new transverse coordinate locally a holomorphic function of the old one alone. The predicate `HolomorphicBoxes` in [LocalAffine.lean](Levi/LocalAffine.lean) requires the coordinates and their inverses to be holomorphic in the affine charts of CP².

In [Minimal.lean](Levi/Minimal.lean), the regular locus is the union of the flow boxes. Its complement is the singular set. A leaf consists of the points reached by finite chains of plaques, each given by a fixed transverse coordinate. If the boxes cover the whole regular locus of a foliation, the conclusion concerns its singular set. For boxes covering a smaller open subset, it asserts accumulation outside that subset. There is no size or singularity-type condition on the uncovered set.

[ManuscriptLocal.lean](Levi/ManuscriptLocal.lean) starts from these regular charts. The general construction of flow boxes from singular sheaves and the calculation of the Picard group lie outside this formalization.

### 1.2. Theorem B in real coordinates

```lean
theorem noRealPlaqueLeviFlat (K : Set P) : ¬ RealPlaqueLeviFlat K
```

[RealPlaqueBase.lean](Levi/RealPlaqueBase.lean) requires a nonempty compact set $K$ and ambient real $C^\infty$ local diffeomorphisms $e(z,s,r)$ at its points, with $(z,s,r)\in\mathbb C\times\mathbb R\times\mathbb R$. Membership in $K$ is equivalent to $r=0$. For fixed $s$, the real differential $T$ of $z\mapsto e(z,s,0)$ in affine coordinates has complex image, expressed by $\forall v\,\exists w,\ Tw=iTv$. This states integrability by the existence of foliated coordinates. The Frobenius step from the vanishing of the Levi form to such coordinates is outside the formal statement.

[RealPlaque.lean](Levi/RealPlaque.lean) chooses a complex coordinate projection that is nonzero on the plaque tangent plane. The real inverse function theorem makes this projection the plaque parameter while preserving the transverse parameters. Its derivative is the identity on the parameter, so invariance of the tangent plane under $J$ makes the reparametrized derivative complex linear. This gives `RealPlaqueLeviFlat.toSmooth`.

### 1.3. Original targets

```lean
def MinimalSetConjecture : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → Presents F B →
    ∀ K, ¬ B.atlas.Exceptional K

def SmoothNonexistence : Prop := ∀ K : Set P, ¬ SmoothLeviFlat K

theorem both_conjectures : MinimalSetConjecture ∧ SmoothNonexistence
```

In [ProjectiveFoliation.lean](Levi/ProjectiveFoliation.lean), `Form d` consists of three entire functions $A_j$ with $A_j(cv)=c^{d+1}A_j(v)$ and $\sum_j A_j(v)v_j=0$. The predicate `Presents` identifies the regular locus and the transverse differentials of the boxes with the form. The predicate `Reduced` excludes a common nonconstant factor. The path version proves that the closure of the tangent path leaf reaches a common zero of the coefficients. Before reduction, these zeros include the zeros of any common factor.

## 2. The curvature integral in Theorem A

[Version 0.8, Sections 2–3](Version08.md) gives the details of the curvature contradiction and the construction of flow boxes. The local formulations use the same argument once a homogeneous form is available.

1. From a nonempty compact regular saturated set, extract a minimal set $K$. On $Y=\mathbb{CP}^2\setminus K$, `ConeMetric.proposition_4_2` and `ConeMetric.proposition_5_2` give the corrected metric, finite energy, and local leaf-direction estimates.
2. The lemma `Bundle.equation_6_5` integrates the real part of the square of the reference curvature. The lemma `Bundle.global_6_6` controls the lift of the leafwise connection component. The lemmas `Bundle.trace_corrected` and `Bundle.density_nonpos` give $D_g\le0$.
3. The lemmas `Bundle.exact_chart`, `Bundle.cancellation_near`, and `Bundle.patch_limit` cancel the integral of the exact form combining the change of connection and the correction. The resulting contradiction is
   $$
   0<4\pi^2(d+2)^2=\int_Y D_g\,dV_g\le0.
   $$
   This calculation allows $K$ to have positive volume.

[ManuscriptBundle.lean](Levi/ManuscriptBundle.lean) packages the obstruction as `Presents.noRegularCompact`. The theorem `Form.hasPresentation` in [ManuscriptFlow.lean](Levi/ManuscriptFlow.lean) makes it applicable to the auxiliary homogeneous form constructed below.

## 3. From a smooth hypersurface to a holomorphic line field

The first extension step remaining in 0.8 was completed in [ManuscriptExtension.lean](Levi/ManuscriptExtension.lean).

```lean
theorem SmoothLeviFlat.collar (hs : SmoothLeviFlat K) :
    ∃ U, IsOpen U ∧ IsConnected U ∧ K ⊆ U ∧
      ∃ L, (∀ y ∈ U, LineAt L y) ∧ Carries K L

theorem Manuscript.proposition_7_1 : Manuscript.CollarExtension
```

Here $L$ maps into the dual projective plane. The condition `LineAt` records incidence, continuity, and local complex differentiability. The predicate `Carries` asserts agreement with the complex tangent direction on $K$.

### 3.1. Contraction in fixed graph coordinates

Use a finite collection of graph charts $w=f(z,t)$ with real transverse parameter $t$. Write $q=(z,t)$ and $s(q)=f_z(q)$.

1. Pull $dw-s\,dz$ back to a nonzero homogeneous representative $v$ and write $a_i$ for the resulting coefficients. The matrix $N(q)_{ij}=a_i v_j$ is invariant under scaling of $v$, is nonzero, and is holomorphic on each plaque. Its row space determines $[v]$. [NineNormalCone.lean](Levi/NineNormalCone.lean) and [NineNormal.lean](Levi/NineNormal.lean) establish these properties and the change-of-coordinate formula.
2. With $q+\zeta=(z+\zeta,t)$ and the Hermitian pairing linear in its second argument, set
   $$
   h_q(\zeta)=\frac{\langle N(q),N(q+\zeta)\rangle}{\|N(q)\|_2}.
   $$
   This function is nonzero on a common small disc since $h_q(0)=\|N(q)\|_2>0$. For $\zeta\ne0$, the two matrices represent different projective points and cannot be proportional. Strict Cauchy–Schwarz gives $|h_q(\zeta)|<\|N(q+\zeta)\|_2$.
3. At $|\zeta|=R$, use another graph chart $B$ centered at the corresponding point $p$. The map $(z,w)\mapsto(z',w')$ gives
   $$
   N_B(p)=\lambda N_A(q+\zeta),\qquad
   \lambda=\partial_w w'-s_B(p)\partial_w z'\ne0 .
   $$
   Along $w=f(q+\zeta)+h_q(\zeta)y$, use $Z=z'-z'_0$ and $Y=(w'-f_B(z',t'_0))/h_p(Z)$. Since the numerator vanishes at $y=0$,
   $$
   |Y'(0)|=\frac{|\lambda h_q(\zeta)|}{\|N_B(p)\|_2}
           =\frac{|h_q(\zeta)|}{\|N_A(q+\zeta)\|_2}<1 .
   $$
   This is `derivative_lt` in [NineContract.lean](Levi/NineContract.lean). Compactness and the finite chart collection give a common bound $\gamma<1$ and a common radius, as required in (7.1).

### 3.2. The transverse series and the actual tangent direction

Set $D=(\partial_t f)^{-1}\partial_t$, $b_j=D^j s/j!$, $g_{q,0}=0$, and $g_{q,j}(\zeta)=b_j(q+\zeta)h_q(\zeta)^j$ for $j\ge1$. Each fixed order has a uniform bound on the compact parameter sets.

The lemma `Match.compatible` in [NineMatch.lean](Levi/NineMatch.lean) uses the recovered real transverse parameter and finite Taylor remainders to match coefficients under changes of chart. The slope transforms by a fractional linear map. The unknown coefficient of order $j$ carries the factor $Y'(0)^j$, which decays uniformly.

The construction `centered_charts` in [NineSystem.lean](Levi/NineSystem.lean) supplies Lemma 7.2. Using `FormalCharts.radius` and `uniform_series` gives $|g_{q,j}(0)|r^j\le B$ for fixed $r,B>0$. Every point can serve as a center, and $|h_q(0)|$ has a uniform positive lower bound. Thus $|b_j(q)|\le C\delta^{-j}$ for some $\delta,C>0$.

In [NineSeries.lean](Levi/NineSeries.lean), `extend_series` uses the finite-sum identity corresponding to (7.9),
$$
\partial_t\sum_{j=0}^{n} b_j(z,t)(\xi-f(z,t))^j
=(n+1)f_t(z,t)b_{n+1}(z,t)(\xi-f(z,t))^n.
$$
Set $\xi=f(z,t_1)$ and shrink the interval so $|\xi-f|\le\delta/2$. The integrated remainder is $O((n+1)2^{-n})$. The series therefore gives the actual slope on the hypersurface. Uniqueness of holomorphic extension then glues the local fields.

## 4. Rationality of a slope near a compact set

The second extension result is `Manuscript.one_slope_extension`. The argument in [TenGlobal.lean](Levi/TenGlobal.lean), `slope_germs_of_discs`, uses analytic discs and projective dilations in place of the manuscript's Stein and meromorphic Hartogs argument.

> Suppose every point of a nonempty compact set $K$ lies on a nonconstant holomorphic disc germ contained in $K$. If $L$ is a holomorphic line field on a neighborhood $U$, then, for some affine coordinates and some nonempty open subset of $U$, its slope is the ratio of two polynomials that can be homogenized.

The denominator must be nonzero as a function on the selected open set. For this step, $U$ may be disconnected and the discs need not be tangent to $L$.

### 4.1. A compact neighborhood with inward discs

[TenTube.lean](Levi/TenTube.lean) takes
$$
C=\{[v+\|v\|_2 b]\mid v\ne0,\ [v]\in K,\ \|b\|_\infty\le\varepsilon\}
$$
with $\varepsilon>0$ small enough that $K\subset\operatorname{int}C\subset C\subset U$. If $u$ is a holomorphic disc lift with $u(0)=v$, set
$$
w(\zeta)=u(\zeta)+\frac{\langle v,u(\zeta)\rangle}{\|v\|_2}\,b .
$$
The center gives the prescribed displacement. Normalize a component of the lift and use isolated zeros to obtain $[u(\zeta)]\ne[v]$ for all sufficiently small $\zeta\ne0$. Strict Cauchy–Schwarz then puts $[w(\zeta)]$ inside $C$. This works even for a ramified disc.

[TenAtlas.lean](Levi/TenAtlas.lean) moves disc centers slightly and uses compactness to obtain finitely many closed bidiscs in $C$. For each $x\in C$, a disc centered at $x$ has its boundary covered by the half-radius bidiscs. The entire disc lies in $U$.

### 4.2. Dimension bound from finitely many bidiscs

Let $f(z)$ denote the slope at $o+z$ for $\|z\|_\infty<2r$. Dilation by $t$ near 1 is given by
$$
D_t[v]=[t v+(1-t)v_i\,\operatorname{rep}_i(o)].
$$
Choose the parameter neighborhood and the cover before choosing the number $m$ of dilations. This bounds local lifts of each $G_j=L\circ D_{t_j}$.

For expressions of degree $e$ in the base lift and degree 1 in each auxiliary lift, more than $|I|N^2$ candidates allow a nonzero linear combination whose coefficients of bidegrees less than $(N,N)$ vanish on each of the $|I|$ bidiscs. [TenJets.lean](Levi/TenJets.lean) uses successive divided differences and bounds the combination on the half-radius bidiscs by $3\cdot2^{-N}M$, with $M$ its maximum on the full bidiscs. The lifts have norms in $[1/2,2]$. Comparing the lifts on the boundary and at the center of the auxiliary discs and applying the maximum principle gives
$$
M\le3\cdot2^{-N}4^{2(e+m)}M .
$$
If the coefficient is less than 1, $M=0$, and the discs propagate vanishing to all of $C$. This is `dim_section` in [TenMaximum.lean](Levi/TenMaximum.lean).

Choose $n=m=256(|I|+1)$, $e=2n$, and $N=16m$. Then the coefficient is less than 1 and $m(n+1)^2>|I|N^2$. Use the interpolation basis $p_k$ of polynomials of degree at most $n$ in each variable and clear the denominators of the slope values. For all admissible $t_1,\ldots,t_m$, the family
$$
 p_k(z) f(t_jz)\qquad(1\le j\le m,\ 1\le k\le(n+1)^2)
$$
is linearly dependent on $\|z\|_\infty<r$.

### 4.3. Linear dependence forces rationality

The lemma `many_blocks` in [TenIndependent.lean](Levi/TenIndependent.lean) shows that a nonrational $f$ would allow independent blocks for suitable $t_j$ arbitrarily close to 1. The induction adds $p_k(z)f(tz)$ to an independent family $g_i$. If every admissible $t$ creates a dependency, `analytic_dependence` in [TenMinor.lean](Levi/TenMinor.lean) eliminates columns by evaluation, using cross-products to avoid division. The identity theorem extends the resulting relation to $|t|<2$,
$$
\sum_i a_i(t)g_i(z)=f(tz)\sum_k b_k(t)p_k(z).
$$
Some coefficient is nonzero for some $t\ne0$. Independence of the original $g_i$ then gives $b(t)\ne0$.

The Taylor coefficients of $f(tz)$ at $t=0$ are polynomials in $z$ by `radial_poly` in [TenRadial.lean](Levi/TenRadial.lean). The same holds for the right-hand side. To pass from coefficients to values, [TenMinorTaylor.lean](Levi/TenMinorTaylor.lean) uses the closed linear subspace
$$
E=\{c\in\mathbb C^{\#\{i\}}:\ \textstyle\sum_i c_i g_i
 \text{ is a polynomial restriction on the bidisc}\}.
$$
Every Taylor coefficient of $a(t)$ lies in $E$, so $a(t)$ lies in $E$. At the chosen $t\ne0$, the left side is polynomial and the right-side multiplier of $f(tz)$ is a nonzero polynomial by independence of the interpolation basis. Undoing the dilation gives a polynomial ratio near the origin. The dimension bound therefore yields `Ten.rational_slope`. [TenRational.lean](Levi/TenRational.lean) homogenizes the numerator and denominator to construct `SlopeGerms`.

## 5. From local data to the two conclusions

### 5.1. Discs tangent to a holomorphic line field

```lean
theorem noCompactTangentDiscs (hc : IsCompact K) (hn : K.Nonempty)
    (ho : IsOpen U) (hs : K ⊆ U) (hl : ∀ x ∈ U, LineAt L x) :
    ¬ TangentDiscs K L
```

Here `TangentDiscs K L` means that each point of $K$ lies on a nonconstant disc germ in $K$ tangent to $L$. By `HasDiscs.connected`, $K$ is connected. Shrink to a connected neighborhood and apply Section 4. Use `SlopeGerms.reduced` and `MatchesOn.propagate` to obtain a reduced global homogeneous form agreeing with $L$ throughout that neighborhood wherever the form is nonzero.

In [LocalRegular.lean](Levi/LocalRegular.lean), a dual chart shows that a zero of the corresponding coefficient is a common zero of all coefficients. The reduced form has finitely many singularities, and a scalar holomorphic function in two complex variables has no isolated zeros. Thus the auxiliary form is regular throughout the neighborhood.

In [LocalSaturated.lean](Levi/LocalSaturated.lean), the transverse coordinate is constant along each tangent disc. The open mapping theorem applied to the nonconstant plaque coordinate gives a plaque neighborhood in the disc image. Closedness then makes $K$ saturated for the auxiliary foliation, contradicting Section 2.

### 5.2. Theorem A

For transverse coordinates $t_i$ and the projection $\pi(v)=[v]$, pull back $d(t_i\circ\pi)_v$. A holomorphic lift of the inverse box coordinate shows this covector is nonzero. Changing boxes by $t_j=\varphi(t_i)$ and replacing $v$ by $cv$ multiplies the coefficient by $c^{-1}\varphi'(t_i)$. [LocalCompare.lean](Levi/LocalCompare.lean) identifies the projective classes. Since the covector annihilates the radial direction, [LocalField.lean](Levi/LocalField.lean) gives a holomorphic line field on the regular locus. A compact saturated set there supplies tangent discs via the first coordinates of the boxes. This contradicts Section 5.1. The closure of a regular leaf avoiding the singular set would be such a set.

### 5.3. Theorem B

Use `Manuscript.proposition_7_1` for the nearby holomorphic line field and `Manuscript.one_slope_extension` for a slope on one open set. The lemma `SmoothLeviFlat.no_slope_germs` propagates agreement, verifies regularity and tangency, and applies Theorem A in the homogeneous formulation. The conversion of Section 1.2 yields the result in real foliated coordinates. The earlier conditional propositions remain for comparison. The two extension proofs are independent.

## 6. Verification and reproduction

| Check | Record for 0.9 |
|---|---|
| Source | 478 modules under `Levi/`, 57,295 lines, and 2,998 explicit theorems or lemmas including 567 private declarations. The release adds 64 modules and 299 declarations. |
| [Audit.lean](Audit.lean) | Transitive dependencies of 5,054 theorem declarations in 479 modules including the root and generated declarations. Individual axiom reports for 63 selected declarations. |
| [ProofRoute.lean](ProofRoute.lean) | Seven proof routes. The §7 construction and rationality are independent of each other and the conclusions. Theorem B reaches both constructions and (6.9). Local Theorem A reaches rationality, regularity of the auxiliary foliation, saturation from discs, and (6.9). |
| [Replay.lean](Replay.lean) | 7,440 distinct safe declarations and 70 rechecks of duplicate-named theorem proofs, for 7,510 checks. |
| [CP2Examples.lean](CP2Examples.lean) | 47 examples, conversion of `Presents` to `HolomorphicBoxes`, and the pencil example with accumulation at its vertex. |
| [RealPlaqueExample.lean](RealPlaqueExample.lean) | Real local coordinates at every point of $\mathbb C\times\mathbb R$ given by $\operatorname{Im}w=0$. Nonemptiness and noncompactness are proved directly. |

The audit found only `propext`, `Classical.choice`, and `Quot.sound`. The proofs use no `sorry`, `admit`, added `axiom`, or `native_decide`. The build reused verified products for the previous 414 modules after comparing their sources, then compiled the 64 new modules and the root. Replay reintroduced the compiled declarations in dependency order into a kernel environment with prebuilt dependencies. It excluded 2,083 compiler-generated `unsafe` helpers and five `partial` helpers. Review of statement fidelity and the mathematics of the manuscript is separate from kernel verification.

With elan and network access for the dependencies, run from the project root:

```bash
sha256sum -c SHA256SUMS
bash bootstrap.sh
lake env lean --run Replay.lean
```

With dependencies already available, `bash verify.sh` builds and checks the axioms, types, examples, and proof routes. The archive did not include dependency sources or build products. The separately distributed `ManuscriptConclusion.lean` requires the other modules to compile.

[Index](INDEX.md) · [Build and axiom audit](reports/Verification.txt) · [Rebuild](reports/Rebuild.txt) · [Proof routes](reports/ProofRoute.txt) · [Replay](reports/Replay.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt) · [Noncompact model](reports/RealPlaqueExample.txt)
