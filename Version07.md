# LeanLevi 0.7 — The Fubini–Study correction equation

**December 13, 2026 · Lean 4.19.0 · Mathlib v4.19.0**. This note records the state at 0.7. See the [current README](README.md) for the main results.

Version 0.7 proves Proposition 4.2, the local estimates of Proposition 5.2, and the local version of (6.6) for the Fubini–Study metric. The remaining steps for Theorem A concerned global differential forms and integration. Theorem B also required the extension steps of Sections 7–8.

| Manuscript | Declaration | Result at 0.7 |
|---|---|---|
| Lemma 2.1 through §5 | `Presents.fs_of_leaf` | From a regular leaf closure avoiding singularities, obtain $K$, the finite partition, initial metric, cutoffs, corrected potential, and leafwise estimates |
| Lemmas 3.3 and 4.1 | `ConeMetric.lemma_3_3`, `ConeMetric.lemma_4_1` | The two limits after gluing, (3.5), divergence of the positive mass, and the lower bound |
| Proposition 4.2 | `ConeMetric.proposition_4_2` | Smooth bounded solution of the scalar equation and finite energy, with the analytic inputs constructed in the project |
| Proposition 5.2 | `corrected_energies`, `compact_5_2` | Estimates for every real leaf direction on compact parts of each box, including the coordinate divergence and gradient formulas |
| Equation (6.6) | `local_6_6`, `equation_6_6` | Square integrability of the local 1-form and its derivative. The global-norm version still takes continuity and `LiftBounds` as inputs. |
| Proposition 2.2 and Theorem A | `proposition_2_2`, `Manuscript.theoremA_of_section_six` | Conditional on the geometric construction for §6 |
| Theorem B | `Manuscript.theoremB_of_section_six` | Also conditional on contact, extension, and flow-box inputs |

Proposition 4.2 gives a smooth bounded $u$ on $Y=\mathbb{CP}^2\setminus K$ satisfying
$$
\Delta_g u+Q_0=E_0e^{2u},\qquad
\int_Y(|\nabla_g u|^2+(1+E_0)u^2)\,dV_g<\infty.
$$
The proposition specifies interior regularity and energy, with no boundary value on $K$.

## 1. Projective metric and divergence

With $W(v)=\sum_j|v_j|^2$, define
$$
\Delta_g f([v])=W(v)\sum_{j=0}^2
\left.\Delta_{\mathbb C}\bigl(z\mapsto f([v+ze_j])\bigr)\right|_{z=0}.
$$
The squared gradient uses the squared real derivatives in the same directions. These formulas are independent of the representative. The Fubini–Study volume is $\pi^2/2$. For $M([v])=\sum_j|A_j(v)|^2/W(v)^{d+1}$, the adapted frame has log length $\frac12(\log M-\log|dt_i|_g^2)$ and Laplacian $-4(d+2)$. [FSBackground.lean](Levi/FSBackground.lean) collects these computations.

For a local holomorphic lift $H$ of the inverse box map, put $\delta=\det(H,H_z,H_t)$ and $J=|\delta|^2/W(H)^3$. Cofactors give a positive definite coefficient matrix $G$. Cancellation of the first-order terms yields $J\Delta_g f=\mathrm{div}(G\,df)$ in [FSDivergence.lean](Levi/FSDivergence.lean). Identifying the density in affine charts and using a partition gives $\int_X\Delta_g f\,dV_g=0$ in [FSMean.lean](Levi/FSMean.lean).

## 2. The global approximation used for Proposition 4.2

For functions with $W^n(f\circ\pi)$ homogeneous polynomial of degree $2n$ in real variables, the identity
$$
\Delta_{\mathbb R^6}\big(W^n f([v])\big)
=W^{n-1}\big(\Delta_g f([v])+4n(n+2)f([v])\big)
$$
lowers the polynomial degree. Induction inverts the Laplacian on the polynomial spaces up to a constant, and inverts $-\Delta_g+k$ exactly for $k>0$. The projective matrix entries separate points, so Stone–Weierstrass gives uniform approximation of continuous right-hand sides. For mean-zero data the integral of the Laplacian controls the constant error. The slack in the upper and lower inequalities absorbs the approximation error, giving the barriers in [FSBarriers.lean](Levi/FSBarriers.lean).

Take $0\le\chi_n\le1$ vanishing near $K$ and eventually equal to $1$ locally on $Y$, and set $\varepsilon_n=1/(n+1)$. After moving the barriers outward by 1 and choosing $L$ to bound their Laplacians, construct smooth $u_n$ between the barriers with
$$
\left|\Delta_g u_n+\chi_n Q_0-\chi_n E_0e^{2u_n}
 -((1-\chi_n)L+\varepsilon_n)u_n\right|<\varepsilon_n .
$$
On $K$, both cut coefficients vanish. Clamp the shifted right-hand side between the barriers to obtain a Lipschitz constant below the shift. Linear approximation and the maximum principle then force the infimum of the residual bounds to be zero. Green's identity on the whole space and weighted Young's inequality give
$$
\sup_n\int_X\chi_n\big(|\nabla_g u_n|^2+(1+E_0)u_n^2\big)\,dV_g<\infty .
$$
This construction is in [PenaltySequence.lean](Levi/PenaltySequence.lean).

On the punctured cone the principal part is the real six-dimensional Laplacian. Radial averaging and integration by parts give an interior gradient bound in terms of the sup norms of the function and its Laplacian. Extract a locally uniformly convergent subsequence. Its Laplacians converge locally uniformly by the equation, and the bound applied to differences yields convergence of the first derivatives. The paired local limits are represented by `GraphOn`. Difference quotients preserve this property for directional derivatives when both components are $C^1$ and allow an induction in regularity. Local maximum comparisons with quadratic functions identify the classical Laplacian. Fatou's lemma passes the energy to the limit. See [FlatGradient.lean](Levi/FlatGradient.lean), [GraphBootstrap.lean](Levi/GraphBootstrap.lean), [ConeRegularity.lean](Levi/ConeRegularity.lean), and [FSCorrection.lean](Levi/FSCorrection.lean). The separate [GreenDirichlet.lean](Levi/GreenDirichlet.lean) establishes Green's identity on interior domains for continuous zero extensions.

## 3. The local form and the remaining global work

For leaf coordinate $z=x+iy$, transverse coordinate $t$, corrected box potential $q$, and a local $C^1$ splitting $dz+b\,dt$, [LocalEta.lean](Levi/LocalEta.lean) defines
$$
\eta_b=(q_x-iq_y)(dz+b\,dt),\qquad
d\eta_b(v,w)=(D\eta_b[v])(w)-(D\eta_b[w])(v).
$$
[EtaEnergy.lean](Levi/EtaEnergy.lean) gives
$$
\int_{V\cap\{t\notin T_i\}}\big(m^2\|\eta_b\|^2+\|d\eta_b\|^2\big)\,dV_{\rm Eucl}<\infty
$$
near each point of $K$ in a box. The second derivatives of $q$ that occur have at least one leaf direction. Here the weight is the pullback of the initial weight, and the norms and volume are in coordinates.

The global construction needed compatible forms and curvature for `FrameField`, a global leafwise lift with norms compared to the local expressions for `LiftBounds`, and a coordinate Stokes calculation with the reference integral for `CutRealization`. Together these formed `Manuscript.SectionSix` for the remaining obstruction class. The equivalence `section_six_iff_minimal` has a vacuous reverse implication when a counterexample does not exist, so it supplies no unconditional construction. Theorem B also retained the `LocalContactInput`, `MeromorphicInput`, and `Straightening` requirements for the moving-center estimates, slope germs, and regular flow boxes.

## 4. Verification

The release had 346 modules and 45,084 lines under `Levi/`, adding 86 modules and 6,600 lines. It contained 2,303 explicit theorem and lemma declarations, up by 370. The environment audit counted 3,996 theorems across 347 modules including the root and generated lemmas. The build, type reports, and 30 examples succeeded. The dependency audit reported only `propext`, `Classical.choice`, and `Quot.sound`. The proofs and examples used no placeholders, added axioms, `native_decide`, or `unsafe`.

Run `sha256sum -c SHA256SUMS` from the extracted project before rebuilding. With elan available, `bash bootstrap.sh` prepares the dependencies. With dependencies installed, `bash verify.sh` runs the build and checks. See [signatures](reports/Signatures.txt), [verification records](reports/Verification.txt), and [examples](reports/Examples.txt).
