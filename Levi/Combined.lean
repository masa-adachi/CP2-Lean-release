import Levi.Integration

/-!
# The weighted primitive and the integrable density in §6

Evaluation takes values in a normed algebra of forms with submultiplicative
norm. One can use the sum of absolute values of the coefficients in an
orthonormal real basis, in which a complex coordinate differential has
norm at most two and the volume-coefficient functional is contractive.
We recover the first row of the Hermitian error by two wedge tests. The
normal component of the connection disappears from both tests before
any norms are taken. This avoids any bound on its derivative.

The geometric inputs are made explicit in Adapted, Weighted and Cuts.
-/

noncomputable section
open MeasureTheory Filter Topology
open Levi.Forms Levi.Chern Levi.Integration Levi.Transgression
open Levi.Transgression.Calculus
namespace Levi.Combined

variable {R W : Type*} [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]
variable {j : Jet} {L : Frame R W j} {m K : ℝ}

/-- The choices in an adapted box. The scalar multiplying the vertical
covector can be singular at the deleted set. Its size is unrestricted. -/
structure Adapted (L : Frame R W j) (m K : ℝ) where
  u : R
  v : R
  hu : L.D.s u = u
  hv : L.D.s v = v
  vertical : L.D.p L.f - L.η = u * L.b
  reference : L.B = v * L.b
  closed : L.D.p L.b = 0
  normal : ∃ c : ℂ, L.ev L.b = c • L.F.w
  weighted : |j.l| * ‖L.ev L.b‖ ≤ K * m
  nz : ‖L.F.z‖ ≤ 2
  nw : ‖L.F.w‖ ≤ 2
  nt : ‖L.F.t‖ ≤ 2
  nr : ‖L.F.r‖ ≤ 2

namespace Adapted
variable (A : Adapted L m K)

include A in
theorem ref_zero : L.ref = 0 := by
  have hd : L.D.d L.b = 0 := by
    rw [d, LinearMap.add_apply, A.closed, L.hqb, add_zero]
  rw [Frame.ref, A.reference, L.D.P_vertical_sq A.hv L.hb hd]
  simp [Frame.coeff]

include A in
theorem cancellation :
    L.ev L.xi =
      (-2 * Complex.I) • (L.ev L.η * L.F.form j.H) + L.ev L.η * L.ev (L.D.d L.η) := by
  rw [Frame.xi, A.reference, L.D.Xi_adapted L.hh L.hb L.hph A.closed L.hqb L.hpc
    A.hu A.hv A.vertical, map_add, map_smul, map_mul, map_sub, L.E.curvature, L.E.psi,
    L.F.form_diff, map_mul]
  rfl

include A in
/-- The test form has a holomorphic normal factor. This kills the
curvature of the modified connection and the rank-one comparison form. -/
theorem row_test {T : W} (ht : L.F.w * T = 0) :
    L.F.form j.H * T = (-Complex.I) • (L.ev (L.D.d L.η) * T) := by
  have hkill : L.ev L.b * T = 0 := by
    obtain ⟨c,hc⟩ := A.normal
    rw [hc,smul_mul_assoc,ht,smul_zero]
  have hd : L.D.d L.b = 0 := by
    rw [d,LinearMap.add_apply,A.closed,L.hqb,zero_add]
  have hψ : L.F.form j.psi * T = 0 := by
    rw [← L.E.psi, Psi, ψ₀, L.D.anticomm L.hb L.hc, map_smul, map_mul,
      map_neg, map_mul, smul_mul_assoc, mul_assoc, neg_mul, mul_assoc, hkill,
      mul_zero, neg_zero, mul_zero, smul_zero]
  have hv : L.ev (L.D.P (L.D.p L.f - L.η)) * T = 0 := by
    rw [A.vertical, L.D.P_vertical hd, map_smul, map_mul, smul_mul_assoc,
      mul_assoc,hkill,mul_zero,smul_zero]
  have hp : L.D.P (L.D.p L.f - L.η) = L.D.P (L.D.p L.f) - L.D.P L.η := by
    rw [P, map_sub, smul_sub]; rfl
  rw [hp,map_sub,sub_mul,L.E.curvature] at hv
  rw [Jet.H, ← L.F.form_diff, sub_mul, hψ, sub_zero, sub_eq_zero.mp hv,
    P,map_smul,smul_mul_assoc]

private theorem read_row (H : Herm) (g k : ℂ) :
    L.rep (L.F.form H * coeff L.F.z L.F.w L.F.t L.F.r 0 0 g k) =
      2 * Complex.I * (((H.x : ℂ) + H.y * Complex.I) * g - H.a * k) := by
  have hz : L.G.s L.F.z = -L.F.z := L.G.dz_odd L.F.hx L.F.hy
  have hw : L.G.s L.F.w = -L.F.w := L.G.dz_odd L.F.hu L.F.hv
  have ht : L.G.s L.F.t = -L.F.t := L.G.dzBar_odd L.F.hx L.F.hy
  have hr : L.G.s L.F.r = -L.F.r := L.G.dzBar_odd L.F.hu L.F.hv
  rw [Coframe.form, smul_mul_assoc, L.G.coeff_mul hz hw ht hr, L.F.volume, map_smul,
    map_smul, map_smul, L.volume]
  simp only [smul_eq_mul]
  ring

omit [NormedAlgebra ℂ W] in
private theorem norm_prod {x y : W} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) : ‖x * y‖ ≤ 4 :=
  (norm_mul_le x y).trans ((mul_le_mul hx hy (norm_nonneg _) (by norm_num)).trans
    (by norm_num))

include A in
private theorem row_norm (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) (g k : ℂ) {s : W}
    (hs : ‖s‖ ≤ 2)
    (he : coeff L.F.z L.F.w L.F.t L.F.r 0 0 g k = L.F.w * s) :
    ‖((j.H.x : ℂ) + j.H.y * Complex.I) * g - j.H.a * k‖ ≤ 2 * ‖L.ev (L.D.d L.η)‖ := by
  have hw : L.F.w * (L.F.w * s) = 0 := by
    rw [← mul_assoc, L.G.odd_sq (t := L.F.w) (L.G.dz_odd L.F.hu L.F.hv),zero_mul]
  have h := rep (L.F.form j.H * coeff L.F.z L.F.w L.F.t L.F.r 0 0 g k)
  rw [read_row,he,A.row_test hw,norm_mul,norm_mul,Complex.norm_I,mul_one,norm_smul,
    norm_neg,Complex.norm_I,one_mul,show ‖(2:ℂ)‖ = 2 by norm_num] at h
  have h' := h.trans ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_prod A.nw hs) (norm_nonneg _)))
  linarith only [h']

include A in
theorem row_bound (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) :
    j.H.row ≤ 8 * ‖L.ev (L.D.d L.η)‖ ^ 2 := by
  have h₁ := A.row_norm rep 0 1 A.nr (by simp [coeff])
  have h₂ := A.row_norm rep 1 0 A.nt (by simp [coeff])
  simp only [mul_zero,mul_one,zero_sub,sub_zero,norm_neg,Complex.norm_real,Real.norm_eq_abs] at h₁ h₂
  have hx := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have hy := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [sq_abs] at hx
  rw [Complex.sq_norm, Complex.normSq_apply] at hy
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im] at hy
  unfold Herm.row
  linarith only [hx,hy]

include A in
theorem energy_bound (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) (eq : j.residual = 0) :
    j.H.energy ≤ 16 * ‖L.ev (L.D.d L.η)‖ ^ 2 := by
  rw [Herm.energy_eq_twice_row (j.trace_H.trans eq)]
  linarith only [A.row_bound rep]

include A in
theorem form_bound (H : Herm) : ‖L.F.form H‖ ≤ 8 * Real.sqrt H.energy := by
  have hxy : ‖(H.x : ℂ) + H.y * Complex.I‖ ≤ Real.sqrt H.energy := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Herm.energy]
    nlinarith [sq_nonneg H.a, sq_nonneg H.b, sq_nonneg H.x, sq_nonneg H.y]
  have hyx : ‖(H.x : ℂ) - H.y * Complex.I‖ ≤ Real.sqrt H.energy := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [Herm.energy]
    nlinarith [sq_nonneg H.a, sq_nonneg H.b, sq_nonneg H.x, sq_nonneg H.y]
  have ha : ‖(H.a : ℂ)‖ ≤ Real.sqrt H.energy := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Herm.energy]
    nlinarith [sq_nonneg H.b, sq_nonneg H.x, sq_nonneg H.y]
  have hb : ‖(H.b : ℂ)‖ ≤ Real.sqrt H.energy := by
    apply Real.le_sqrt_of_sq_le
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Herm.energy]
    nlinarith [sq_nonneg H.a, sq_nonneg H.x, sq_nonneg H.y]
  have bound {x : ℂ} {a b : W} (hx : ‖x‖ ≤ Real.sqrt H.energy)
      (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
      ‖x • (a * b)‖ ≤ Real.sqrt H.energy * 4 := by
    rw [norm_smul]
    exact mul_le_mul hx (norm_prod ha hb) (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [Coframe.form,norm_smul,norm_div,Complex.norm_I,show ‖(2:ℂ)‖ = 2 by norm_num,coeff]
  refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (show 1 / 2 * (((Real.sqrt H.energy * 4 + Real.sqrt H.energy * 4) +
      Real.sqrt H.energy * 4) + Real.sqrt H.energy * 4) ≤ 8 * Real.sqrt H.energy by linarith)
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (bound ha A.nz A.nt) (bound hxy A.nz A.nr)))
    (bound hyx A.nw A.nt))) (bound hb A.nw A.nr))

include A in
theorem torsion_bound (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) :
    j.torsion ≤ 4 * K ^ 2 * (m * ‖L.ev L.η‖) ^ 2 := by
  have hc : L.D.cov L.f L.b = L.η * L.b := by
    have h := sub_eq_iff_eq_add.mp A.vertical
    rw [cov,A.closed,zero_add,h,add_mul,mul_assoc A.u, L.D.odd_sq L.hb, mul_zero, zero_add]
  have hd : L.rep ((L.ev L.η * L.ev L.b) * (L.F.t * L.F.r)) =
      ((j.u : ℂ) + j.v * Complex.I) * 4 := by
    rw [← map_mul, ← hc, L.E.covariant, Coframe.deriv, smul_mul_assoc,
      L.F.volume, map_smul, map_smul, L.volume, smul_eq_mul,smul_eq_mul,mul_one]
  have hb := (rep ((L.ev L.η * L.ev L.b) * (L.F.t * L.F.r))).trans
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) (norm_prod A.nt A.nr)
      (norm_nonneg _) (by positivity)))
  rw [hd,norm_mul,show ‖(4:ℂ)‖ = 4 by norm_num] at hb
  have ht : |j.l| * ‖(j.u : ℂ) + j.v * Complex.I‖ ≤ K * (m * ‖L.ev L.η‖) := by
    linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg j.l),
      mul_le_mul_of_nonneg_right A.weighted (norm_nonneg (L.ev L.η))]
  have hsq := pow_le_pow_left₀ (by positivity) ht 2
  rw [mul_pow,mul_pow K,sq_abs,Complex.sq_norm,Complex.normSq_apply] at hsq
  simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] at hsq
  unfold Jet.torsion
  linarith only [hsq]

include A in
theorem density_bound (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) (eq : j.residual = 0) :
    |j.density| ≤ 16 * ‖L.ev (L.D.d L.η)‖ ^ 2 + 4 * K ^ 2 * (m * ‖L.ev L.η‖) ^ 2 := by
  rw [abs_of_nonpos (j.sign eq), j.subtract_square, Herm.primitive_square (j.trace_H.trans eq)]
  linarith only [A.torsion_bound rep, A.energy_bound rep eq]

include A in
theorem xi_bound (rep : ∀ w, ‖L.rep w‖ ≤ ‖w‖) (eq : j.residual = 0) :
    ‖L.ev L.xi‖ ≤ 65 * ‖L.ev L.η‖ * ‖L.ev (L.D.d L.η)‖ := by
  have he : Real.sqrt j.H.energy ≤ 4 * ‖L.ev (L.D.d L.η)‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity, by linarith only [A.energy_bound rep eq]⟩
  rw [A.cancellation]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_mul,norm_neg,Complex.norm_I,mul_one,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hh := (norm_mul_le (L.ev L.η) (L.F.form j.H)).trans
    (mul_le_mul_of_nonneg_left (A.form_bound j.H) (norm_nonneg _))
  linarith only [hh, norm_mul_le (L.ev L.η) (L.ev (L.D.d L.η)),
    mul_le_mul_of_nonneg_left he (norm_nonneg (L.ev L.η))]

end Adapted

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}

/-- Germ data for the metric of §6 with the two energy estimates (6.6).
In the compact part it suffices to bound the two smooth quantities by a
constant. Neither of the desired global integrals is part of the data. -/
structure Weighted (μ : Measure Y) (R W : Type*) [Ring R] [Algebra ℂ R]
    [NormedRing W] [NormedAlgebra ℂ W] where
  jet : Y → Jet
  frame : ∀ y, Frame R W (jet y)
  rep : ∀ y w, ‖(frame y).rep w‖ ≤ ‖w‖
  m : Y → ℝ
  mpos : ∀ y, 0 ≤ m y
  K : ℝ
  core : ℝ
  core_nonneg : 0 ≤ core
  cover : ∀ y, Nonempty (Adapted (frame y) (m y) K) ∨
    (m y * ‖(frame y).ev (frame y).xi‖ ≤ core ∧ |(jet y).density| ≤ core)
  intA : Integrable (fun y => (m y * ‖(frame y).ev (frame y).η‖)^2) μ
  intD : Integrable (fun y => ‖(frame y).ev ((frame y).D.d (frame y).η)‖^2) μ
  measXi : AEStronglyMeasurable (fun y => m y * ‖(frame y).ev (frame y).xi‖) μ
  measD : AEStronglyMeasurable (fun y => (jet y).density) μ

/-- Compactly supported tests as in Lemma 5.1, with compact Stokes
applied only to the derivative of the cut-off combined primitive. -/
structure Cuts (S : Weighted μ R W) where
  χ : ℕ → Y → ℝ
  cutoff : ∀ n y, (S.frame y).Cut (χ n y)
  meas : ∀ n, AEStronglyMeasurable (χ n) μ
  range : ∀ n y, χ n y ∈ Set.Icc (0 : ℝ) 1
  limit : ∀ y, Tendsto (fun n => χ n y) atTop (𝓝 1)
  t : ℕ → ℝ
  tpos : ∀ n, 0 ≤ t n
  rate : Tendsto t atTop (𝓝 0)
  derivative : ∀ n y, ‖(S.frame y).ev ((S.frame y).D.d (cutoff n y).χ)‖ ≤ t n * S.m y
  stokes : ∀ n, ExactIntegral μ (fun y => (cutoff n y).exactCoeff)

namespace Weighted
variable (S : Weighted μ R W) (C : Cuts S)

theorem flux_bound (n : ℕ) (y : Y) :
    ‖(C.cutoff n y).flux‖ ≤ C.t n * (S.m y * ‖(S.frame y).ev (S.frame y).xi‖) := by
  rw [Frame.Cut.flux,Frame.coeff,map_mul,Real.norm_eq_abs,← mul_assoc]
  exact (Complex.abs_re_le_norm _).trans ((S.rep y _).trans
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (C.derivative n y) (norm_nonneg _))))

variable [IsFiniteMeasure μ]

/-- Lemma 6.1. Only the combined density is treated. -/
theorem integrable (pde : ∀ y, (S.jet y).residual = 0) :
    Integrable (fun y => S.m y * ‖(S.frame y).ev (S.frame y).xi‖) μ ∧
    Integrable (fun y => (S.jet y).density) μ := by
  have ic : Integrable (fun _ : Y => S.core) μ := integrable_const _
  constructor
  · refine (ic.add ((S.intA.add S.intD).const_mul 65)).mono' S.measXi ?_
    apply Eventually.of_forall
    intro y
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (S.mpos y) (norm_nonneg _))]
    rcases S.cover y with ha | h
    · obtain ⟨A⟩ := ha
      have he := mul_le_mul_of_nonneg_left (A.xi_bound (S.rep y) (pde y)) (S.mpos y)
      have hs := sq_nonneg (S.m y * ‖(S.frame y).ev (S.frame y).η‖ -
        ‖(S.frame y).ev ((S.frame y).D.d (S.frame y).η)‖)
      linarith only [S.core_nonneg, he, hs, mul_nonneg (S.mpos y) (norm_nonneg
        ((S.frame y).ev (S.frame y).xi))]
    · exact h.1.trans (le_add_of_nonneg_right (by positivity))
  · refine (ic.add ((S.intD.const_mul 16).add (S.intA.const_mul (4 * S.K^2)))).mono' S.measD ?_
    apply Eventually.of_forall
    intro y
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases S.cover y with ha | h
    · obtain ⟨A⟩ := ha
      exact (A.density_bound (S.rep y) (pde y)).trans (le_add_of_nonneg_left S.core_nonneg)
    · exact h.2.trans (le_add_of_nonneg_right (by positivity))

omit [IsFiniteMeasure μ] in
private theorem cut_integrable {f : Y → ℝ} (hi : Integrable f μ) (n : ℕ) :
    Integrable (fun y => C.χ n y * f y) μ := by
  refine hi.abs.mono' ((C.meas n).mul hi.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (C.range n y).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (C.range n y).2

omit [IsFiniteMeasure μ] in
private theorem cut_limit {f : Y → ℝ} (hi : Integrable f μ) :
    Tendsto (fun n => ∫ y, C.χ n y * f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => |f y|)
    (fun n => (C.meas n).mul hi.aestronglyMeasurable) hi.abs ?_ ?_
  · intro n
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (C.range n y).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (C.range n y).2
  · apply Eventually.of_forall
    intro y
    simpa using (C.limit y).mul_const (f y)

theorem flux_zero (pde : ∀ y, (S.jet y).residual = 0) :
    Tendsto (fun n => ∫ y, (C.cutoff n y).flux ∂μ) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => C.t n * ∫ y, S.m y * ‖(S.frame y).ev (S.frame y).xi‖ ∂μ)
      atTop (𝓝 0) := by
    simpa using C.rate.mul_const (∫ y, S.m y * ‖(S.frame y).ev (S.frame y).xi‖ ∂μ)
  apply squeeze_zero_norm (fun n => ?_) ht
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((S.integrable pde).1.const_mul _)
    (Eventually.of_forall (S.flux_bound C n))

include C in
/-- (6.9), before normalizing the integral of the reference curvature.
Flux integrability is obtained by subtraction of integrable terms. -/
theorem integral_formula (pde : ∀ y, (S.jet y).residual = 0) (iRef : Integrable (fun y => (S.frame y).ref) μ) :
    (∫ y, (S.frame y).ref ∂μ) = ∫ y, (S.jet y).density ∂μ := by
  have iD := (S.integrable pde).2
  have ht := (S.cut_limit C iD).add (S.flux_zero C pde)
  rw [add_zero] at ht
  apply tendsto_nhds_unique (S.cut_limit C iRef)
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have ir := S.cut_integrable C iRef n
  have hd := S.cut_integrable C iD n
  have hi : Integrable (fun y => (C.cutoff n y).flux) μ := by
    refine ((ir.add (C.stokes n).integrable).sub hd).congr ?_
    apply Eventually.of_forall
    intro y
    simp only [Pi.sub_apply,Pi.add_apply]
    linarith only [(C.cutoff n y).identity]
  exact (cutoff_stokes (C.cutoff n) ir hi (C.stokes n)).symm

include C in
theorem nonpos (pde : ∀ y, (S.jet y).residual = 0) (iRef : Integrable (fun y => (S.frame y).ref) μ) {s : ℝ}
    (hc : (∫ y, (S.frame y).ref ∂μ) = cw s) : s ≤ 0 := by
  apply nonpos_of_cw
  rw [← hc, S.integral_formula C pde iRef]
  exact integral_nonpos (fun y => (S.jet y).sign (pde y))

end Weighted
end Levi.Combined
