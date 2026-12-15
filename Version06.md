# LeanLevi 0.6 — Transverse uniformization and local energy

**December 13, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. Historical record. The general forms of A and B still had open steps in this release. See the [current README](README.md).

| Manuscript | Result at 0.6 | Remaining input at that release |
|---|---|---|
| §2, Lemma 2.1 | Extract $K$ from a regular leaf closure avoiding the singular set. Construct a smooth divergent weight and cutoffs on its complement. | `Presents` and the hypothetical leaf closure |
| §3, Lemmas 3.1–3.2 | Uniformize bounded planar domains and prove the curvature equation, overlap limits, and (3.3). | The covering and disc lifts are now constructed. |
| Lemmas 3.3 and 4.1 | Gluing, $E_0\to\infty$, $Q_0/E_0\to1$, (3.5), divergent positive mass and a lower bound for $Q_0$. | Projective metric and Laplacian in `Background`. Transverse area divergence is independent of this input. |
| Proposition 4.2 | Barriers, shifted linear iteration, diagonal extraction, derivative convergence, and (4.2). | `Background.EllipticInput`, including linear solvers, regularity, Green's identity, and interior estimates |
| Proposition 5.2 | (5.3) up to the deleted set from the pointwise divergence equation and first energy. | In the projective application, the correction and coordinate formulas |
| §6, Proposition 2.2 | (6.6) from local splittings and cutoff error cancellation, yielding $k^2\le0$ conditionally. | Geometry for `FrameField`, `LiftBounds`, and `CutRealization` |
| Proposition 7.1 | Shrink the graph at each point and extend given common bounds. | Moving-center charts and uniform contact estimates in `LocalContactInput` |
| §8 | Connected neighborhood, slope chart, reduction from germs, propagation, regularity and tangency. | `MeromorphicInput` and `Straightening` |

## 1. Uniformization and overlap estimates

The theorem `Levi.Transverse.covering_disk_of_bounded` constructs an unbranched holomorphic covering of the component of $x\in\Omega$ by the unit disc, sending $0$ to $x$, for any bounded planar open $\Omega$. After rescaling into the unit disc, minimize $|P'(0)|$ among disc maps with the lifting property for test discs at prescribed preimages. The property survives normal-family limits. If the image leaves the component, precomposing with a degree-two Blaschke map branched over such a preimage preserves lifting and strictly reduces the derivative. Local inverses give the covering.

The theorem `log_density_of_bounded` gives the positive extremal density and $\Delta\log\lambda=\lambda^2$. The lemma `Levi.CP2.disk_lifting` obtains `DiskLifting B K` from the witness. With the constructed transverse change $G$, the lemma `lemma_3_2` controls $h=\log(\lambda_j(G)|G'|/\lambda_i)$ by
$$
h\to0,\qquad \|Dh\|/\lambda_i\to0,\qquad
\int_{V\cap\Omega_i}(\|Dh\|^2+\lambda_i^2h^2)\,dA<\infty
$$
for compact $V$ in the common chart.

The earlier `CoveredTransversals` condition used an `IsCoveringMap` to the whole transverse open set. The theorem `covering_surjective_of_nonempty` confirms that this requires surjectivity for a nonempty source, which is too strong for a disconnected target. Version 0.6 retains the old definition for compatibility and uses componentwise coverings.

## 2. A smooth comparison weight and cutoffs

The theorem `Presents.smooth_weight_of_leaf` chooses a minimal $K$ in a hypothetical regular leaf closure and constructs
$$
W=1+\sum_l\chi_l(\lambda_{j(l)}\circ t_{j(l)})^2 .
$$
It is smooth on $Y=\mathbb{CP}^2\setminus K$, at least 1, divergent toward $K$, and has infinite integral. In each box, $W/\lambda_i^2$ has a finite positive limit at each point of $K$. There is also a corresponding `MetricCutoffs` construction for $\sqrt W$. For the projective matrix distance $\delta(x)$ from $K$, put
$$
\xi_n(x)=\max\{0,1-\log\log(8/\delta(x))/(n+1)\}
$$
on $Y$ and extend by zero on $K$. The functions have compact support in $Y$, converge pointwise to 1 there, and have local Lipschitz constants bounded by $C\sqrt W/(n+1)$. The lemma `Background.metric_cutoffs` gives the analogous bound for $m=\sqrt{1+E_0}$. Comparison with the differential norm in the relevant metric remains in `CutRealization.comparison`.

## 3. Correction, leafwise derivatives, and the lift

The construction `Barriers.domainSolver` chooses a shift on each bounded domain. The local maximum principle controls the linear iteration, which gives a weak solution. The elliptic input supplies regularity and the boundary condition. The lemma `ChartBounds.extract` uses the assumed interior bounds to extract a subsequence common to all charts and derivative orders. The Green formulas and limit tests are assembled by `DirichletFamily.exhaustion`. The result `Background.proposition_4_2` is a bounded smooth solution with
$$
\Delta u+Q_0-E_0e^{2u}=0,\qquad
\int_Y((Nu)^2+(1+E_0)u^2)\,dV_{\rm FS}<\infty,
$$
where $N$ gives gradient length.

For open $V\subset\mathbb C^2$, compact $U\subset V$, and open $\Omega\subset\mathbb D$, put $V_\Omega=V\cap\{t\in\Omega\}$. Assume bounded $C^2$ $q$ satisfies
$$
\operatorname{div}(A\,dq)=b\lambda^2(e^{2q}-1),\qquad dq,\ \lambda q\in L^2(V_\Omega),
$$
where $A,b$ are $C^1$ on $V$, $A$ is positive definite, and $b>0$. Then `Levi.Transverse.Plaque.proposition_5_2` gives $d(\partial_vq),\lambda\partial_vq\in L^2(U_\Omega)$ for every real leaf direction $v=(v_z,0)$. The proof supplies the weak formulation, transverse cutoffs, admissibility of test functions, and local ellipticity for small shifts. In the projective case $q=u+v_i$. The lemmas `Background.corrected_laplacian` and `Background.first_energy` subtract the transverse curvature and give the first energy. The lemma `Background.plaque_energies` applies the local result via `BoxDivergence` and `GradientIdentity`.

The estimate `plaqueLift_bound` differentiates a $C^1$ combination of the two real leaf derivatives. Given `LiftBounds` and continuous bounds $a,b$ for $\eta,d\eta$, `Background.equation_6_6` yields $\int_Y((1+E_0)a^2+b^2)\,dV_{\rm FS}<\infty$. This feeds `FrameField.weighted`. The lemma `LocalStokes.euclidean_lip` permits compactly supported locally Lipschitz fields in the divergence calculation.

## 4. The extension steps

The revised `LocalContactInput` allows a smaller box around each point. This supplies the scope needed for the moving-center estimate (7.8) and connects to the existing extension argument through `preparation_of_local_contact`.

For §8, `SlopeGerms` gives $f(tv)=r(v)g(tv)$ near the cone origin along each relevant ray, with a nonzero denominator germ along some ray. Comparing Taylor coefficients gives same-degree homogeneous polynomials $A,B$ with $A(v)=r(v)B(v)$ and $B\ne0$. The cleared form is
$$
B(X\,dZ-Z\,dX)-A(X\,dY-Y\,dX).
$$
The lemma `Form.reduce` removes common nonunit factors by degree descent, preserving the projective conormal where regular. The lemma `MatchesOn.propagate` extends agreement over the connected neighborhood, and `globalization_of_germs` passes to regularity and tangency along the hypersurface.

The remaining work at 0.6 was to realize the projective metric and chart operators, discharge the linear and regularity inputs for the correction, realize the connections and Stokes computation, construct the uniform moving-center graphs, and supply the meromorphic and flow-box inputs. The target types use reduced homogeneous presentations and smooth foliated coordinates.

## 5. Verification

The source contained 260 modules (55 new) and 38,484 lines, with 1,933 explicit theorem or lemma declarations (276 private and 209 new). The environment had 3,451 theorems across 261 modules with the root. The build, signatures, and 24 examples succeeded. The axiom audit found only `propext`, `Classical.choice`, and `Quot.sound`. The project and examples used no placeholders, added axioms, `native_decide`, or `unsafe`. From the extracted project, compare hashes with `sha256sum -c SHA256SUMS`, run `bash bootstrap.sh` to prepare dependencies, and use `bash verify.sh` to reproduce verification with dependencies available.

[Index](INDEX.md) · [Axiom audit](reports/Verification.txt) · [Signatures](reports/Signatures.txt) · [Examples](reports/Examples.txt)
