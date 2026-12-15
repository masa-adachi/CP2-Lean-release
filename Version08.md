# LeanLevi 0.8 — Theorem A for homogeneous projective foliations

**December 13, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. This is a historical release note. See the [current README](README.md) for the completed local formulations and Theorem B.

The numbering follows *Exceptional Minimal Sets and Smooth Levi-Flat Hypersurfaces in the Complex Projective Plane* (December 12, 2026, 13 pages, SHA-256 `1af347e51edd28e464401820f0a7d6523bd12a6d5d7a202adf75a908238984ee`). In 0.8, the proof of Theorem A was complete for the project's homogeneous presentation. Theorem B still depended on two extension results.

| Result | Declaration | Scope |
|---|---|---|
| No exceptional minimal sets | `minimalSetConjecture` | Original target in [Targets.lean](Levi/Targets.lean) |
| Regular leaf closures meet the singular set | `Manuscript.theoremA` | With compatible flow boxes |
| Existence of flow boxes | `Form.hasPresentation` | Covers the entire regular locus of any `Form d` |
| Theorem A for tangent paths | `Manuscript.theoremA_paths` | Arbitrary homogeneous form, including a presentation with common factors |
| Obstructions for Theorem B | `Form.noSmoothTangent`, `SmoothLeviFlat.no_slope_germs` | Excludes a global tangent form regular along the hypersurface and excludes the relevant local slope germs |
| Conditional Theorem B | `Manuscript.theoremB_of_collar_and_one_slope` | Assumes a nearby holomorphic line field and one local slope extension |

## 1. Meaning of Theorem A

```lean
def MinimalSetConjecture : Prop :=
  ∀ {d : ℕ} {I : Type} (F : Form d) (B : Boxes P I), F.Reduced → Presents F B →
    ∀ K, ¬ B.atlas.Exceptional K

theorem theoremA_paths (F : Form d) (p : P) :
    ∃ v : Vec, v ≠ 0 ∧ point v ∈ closure (F.pathLeaf p) ∧ F.A v = 0
```

[ManuscriptBundle.lean](Levi/ManuscriptBundle.lean) proves `Presents.noRegularCompact` even without reduction or minimality. The space `P` models projective points by $vv^*/\|v\|^2$. In [ProjectiveFoliation.lean](Levi/ProjectiveFoliation.lean), `Form d` consists of entire coefficients $A_j$ of homogeneous degree $d+1$ with $\sum_jA_j(v)v_j=0$. The lemmas `Form.eval_coeff` and `Presents.finite_singular` give polynomial coefficients and finiteness of the singular locus in the reduced case.

In [TangentPath.lean](Levi/TangentPath.lean), each lifted path piece satisfies $u(t)\ne0$, $A(u(t))\ne0$, and $\sum_jA_j(u(t))u'_j(t)=0$ for $0\le t\le1$. Concatenation uses the projected endpoints. The equality `Presents.pathLeaf_eq` identifies this leaf with the plaque-chain leaf at a regular starting point. At a singular starting point the conclusion holds at that point itself. Before removing common factors the conclusion concerns the common zero set of the input coefficients. [Pencil.lean](Levi/Pencil.lean) checks reduction, regularity, and the unique singularity for $X_0\,dX_1-X_1\,dX_0$.

The homogeneous presentation is a starting point of this version. General representation results for foliations given as sheaves are outside its scope. See [signatures](reports/Signatures.txt).

## 2. Curvature contradiction (manuscript Sections 2–6)

### 2.1. The corrected potential

From the closure of a regular leaf avoiding the singular set, `exists_exceptional` and `exceptional_witness` give a compact saturated minimal set $K$ with empty interior and a transverse accumulation point. Put $Y=\mathbb{CP}^2\setminus K$ and $k=d+2$. The finite partition from `exists_boxPartition` glues the transverse metrics to give $Q_0,E_0$. The smooth bounded correction from `ConeMetric.proposition_4_2` satisfies
$$
\Delta_g u+Q_0=E_0e^{2u},\qquad
\int_Y (|\nabla_g u|^2+(1+E_0)u^2)\,dV_g<\infty .
$$
The local leaf-direction estimates apply to the same $u$ by `ConeMetric.proposition_5_2`. The approximation by projective polynomials is described in [Version07.md](Version07.md).

### 2.2. Reference connection and leafwise lift

[BundleReference.lean](Levi/BundleReference.lean) constructs the continuous density $g_B\,dV_g=\operatorname{Re}(P_B\wedge P_B)$ with $g_B=0$ near $K$ and integral $4\pi^2k^2$. The canonical density is $8k^2$ and the volume is $\pi^2/2$. The integrated change of connection vanishes by `global_stokes`. Near $K$, the reference curvature has a transverse factor $dt_i$. This is a direct projective calculation.

[BundleLift.lean](Levi/BundleLift.lean) constructs the leafwise lift $\eta$ using the partition and the transition ratio $(\partial_t z')/(\partial_z z')$. Writing $m=\sqrt{1+E_0}$, `global_6_6` gives
$$
\int_Y (m^2\operatorname{size}(\eta)^2+\operatorname{dSize}(\eta)^2)\,dV_g<\infty .
$$
The norms are the operator norms on homogeneous coordinates multiplied by $\|v\|_2$ and $\|v\|_2^2$, respectively. The comparison formerly supplied by `LiftBounds` is now proved by `lifted_bounds`.

### 2.3. The trace, sign, and combined primitive

For the corrected log length $L$ and homogeneous form $\beta$,
$$
H=d(2\partial L)+\tfrac12 e^{2L}\beta\wedge\overline{\beta}=i(P-\Psi).
$$
The lemma `trace_corrected` gives trace zero, and `density_nonpos` gives $D_g\le0$. The lemma `exact_chart` combines the change of connection and the term from $\Psi$ into a 3-form $\Xi$ with $\operatorname{Re}(d\Xi)=(D_g-g_B)dV_g$ in affine coordinates. The lemma `cancellation_near` cancels terms with a transverse factor. The trace identity and $(H-d\eta)^2=0$ give the bound on $H$ by $d\eta$ in `energy_control`. No pure transverse second-derivative estimate is needed. The lemmas `xi_integrable` and `density_integrable` control $m|\Xi|$ and $D_g$, respectively. The norm of $\Xi$ uses ordered components in the six real cone directions.

### 2.4. Stokes and (6.9)

[BundleIntegral.lean](Levi/BundleIntegral.lean) partitions the integral among the three affine charts. Compactly supported cutoffs in $Y$, `patch_limit`, `cutoff_limit`, and dominated convergence give
$$
0<4\pi^2(d+2)^2=\int_Y D_g\,dV_g\le0 .
$$
The positive integral is `Bundle.equation_6_9`, and `Bundle.no_witness` concludes the contradiction corresponding to Proposition 2.2. The proof allows positive volume for $K$ and uses integrability of the combined density.

## 3. Flow boxes from the form

In affine chart $i$ take $V=(A_{i+2},-A_{i+1})\circ\mathrm{rep}_i$, with indices modulo 3. At a regular $x$, choose a transverse vector $e$ linearly independent of $V(x)$ and solve
$$
u(s)=x+te+z\int_0^s V(u(\tau))\,d\tau .
$$
The analytic inverse function theorem on $C([0,1],\mathbb C^2)$ gives local existence and uniqueness in [StraightImplicit.lean](Levi/StraightImplicit.lean). Rescaling time and using uniqueness show that $G(z,t)=u(1)$ satisfies $\partial_zG=V(G)$ also at $z=0$. [StraightProjective.lean](Levi/StraightProjective.lean) normalizes the inverse to a bidisc and identifies its transverse differential with a nonzero multiple of the original form. The resulting `Form.hasPresentation` proves the earlier `Straightening` input.

## 4. Theorem B at this release

[Smooth.lean](Levi/Smooth.lean) uses a nonempty compact hypersurface flattened by real smooth coordinates, with holomorphic plaques. The starting hypothesis is stated using these foliated coordinates. If a global homogeneous form tangent to $K$ is regular on it, `Form.noSmoothTangent` gives a contradiction. On a connected neighborhood carrying a tangent holomorphic line field, even agreement with a reduced global form on a single nonempty open set suffices by `SmoothLeviFlat.no_matching_patch` in [ManuscriptCollar.lean](Levi/ManuscriptCollar.lean).

```lean
theorem theoremB_of_collar_and_one_slope
    (col : CollarExtension) (ext : OneSlopeExtension) : SmoothNonexistence
```

1. In §7, `CollarExtension` asks for the neighborhood and line field. The finite Taylor remainder, coefficient bounds, and gluing of local extensions were proved. The missing step was to construct common-radius centered charts, uniform finite-order bounds, contracting transitions, and matching on all recentered graphs from an arbitrary smooth Levi-flat. See [LocalContactReduction.lean](Levi/LocalContactReduction.lean) and [JetSubstitution.lean](Levi/JetSubstitution.lean).
2. In §8, `OneSlopeExtension` needs holomorphic germs $f,g$ at the cone origin such that $f(tv)=r([v])g(tv)$ for sufficiently small nonzero $t$ on one nonempty open patch, with $g(tv)\ne0$ arbitrarily near zero in at least one direction. These are `SlopeGerms` in [ClearedSlope.lean](Levi/ClearedSlope.lean). Extracting homogeneous polynomials, reducing, and propagating agreement were proved. The manuscript's passage through Steinness and meromorphic extension remained an input. The lemma `one_slope_of_meromorphic` reduces the slope hypothesis to that input. The dependencies are theorem arguments.

## 5. Verification and reproduction

The 0.8 library had 414 modules, 51,729 lines, and 2,699 explicit theorem or lemma declarations, an increase of 68 modules and 396 declarations. [Audit.lean](Audit.lean) checked 4,620 theorem declarations in 415 modules including the root and printed axioms for 26 main declarations. [CP2Examples.lean](CP2Examples.lean) checked 40 examples. [ProofRoute.lean](ProofRoute.lean) verified the correction, local estimates, (6.5), (6.6), (6.9), cutoff limits, and the flow-box construction for the path version. The two proofs of A do not depend on the earlier `SectionSix` and `FormInput`, their equivalence reductions, or the extension hypotheses for B.

[Replay.lean](Replay.lean) checked 6,806 distinct safe declarations and 61 duplicate-named theorem proofs, totaling 6,867 checks using precompiled dependencies. The exclusions were 1,973 compiler-generated `unsafe` and five `partial` helpers. The axiom checks found only `propext`, `Classical.choice`, and `Quot.sound`. Verification also checked for placeholders, added axioms, and `native_decide`. Kernel replay and mathematical review of statement fidelity are separate tasks.

```bash
sha256sum -c SHA256SUMS
bash bootstrap.sh
lake env lean --run Replay.lean
```

With dependencies installed, `bash verify.sh` runs the build and the standard checks. The archive excludes dependencies and build products. The separately distributed `ManuscriptFlow.lean` is a reading entry point and requires the other modules to build.

[Index](INDEX.md) · [Axiom audit](reports/Verification.txt) · [Proof routes](reports/ProofRoute.txt) · [Replay](reports/Replay.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt)
