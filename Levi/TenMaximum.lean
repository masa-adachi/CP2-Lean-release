import Levi.TenMaximumLift
import Levi.TenJets

/-!
# A quadratic bound for the number of independent sections

The maximum is taken on the finite family of closed bidisks. Every
point of C has a disk whose boundary is covered by half bidisks. Two
changes of lifts, one at the disk center and one at its boundary,
suffice to compare the maximum with the small Taylor bound.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

variable {m e : ℕ} {I κ : Type} [Fintype I] [Fintype κ]
    {C : Set P} {V : P → Set P}
    (A : Atlas C V I) (G : Fin m → P → P)
    (hG : ∀ x ∈ C, ∀ j, LocalLift (G j) (V x))
    (F : κ → Section m e) (a : κ → ℂ)

private theorem maximum_bidisk [Nonempty I] (f : I → D₂ → ℂ)
    (hd : ∀ i z, ‖z‖ ≤ 1 → DifferentiableAt ℂ (f i) z) :
    ∃ i z, ‖z‖ ≤ 1 ∧ ∀ j y, ‖y‖ ≤ 1 → ‖f j y‖ ≤ ‖f i z‖ := by
  let s := ⋃ i, (f i) '' closedBall (0:D₂) 1
  have hc : IsCompact s := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn fun z hz =>
      (hd i z (mem_closedBall_zero_iff.mp hz)).continuousAt.continuousWithinAt
  obtain ⟨k⟩ := ‹Nonempty I›
  have hn : s.Nonempty :=
    ⟨f k 0,mem_iUnion.mpr ⟨k,0,mem_closedBall_self zero_le_one,rfl⟩⟩
  obtain ⟨t,ht,hm⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
  obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp ht
  exact ⟨i,z,mem_closedBall_zero_iff.mp hz,fun j y hy =>
    hm (mem_iUnion.mpr ⟨j,y,mem_closedBall_zero_iff.mpr hy,rfl⟩)⟩

omit [Fintype I] in
include hG in
private theorem disk_bound (W : I → D₂ → Fin m → Vec)
    (hw : ∀ i z, ‖z‖ ≤ 1 → Framed G (A.w i z) (W i z))
    (B : ℝ) (hb : ∀ i z, ‖z‖ ≤ 1/2 → ‖blend F a (A.w i z) (W i z)‖ ≤ B)
    (x : P) (hx : x ∈ C) :
    ∃ v w, Framed G v w ∧ point v = x ∧ ‖blend F a v w‖ ≤ 4^(e+m) * B := by
  obtain ⟨v,p,hp,hv,he,hd⟩ := A.disks x hx
  obtain ⟨Y,hY⟩ := nice_lifts hv (hG p hp)
  let g := fun t : ℂ => blend F a (v t) (Y t)
  have hg : DiffContOnCl ℂ g (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ one_ne_zero]
    intro z hz
    obtain ⟨h₁,h₂,_⟩ := hY z (mem_closedBall_zero_iff.mp hz)
    exact (blend_diff F a h₁ h₂).differentiableWithinAt
  have hbd : ∀ t ∈ frontier (ball (0:ℂ) 1), ‖g t‖ ≤ 4^(e+m) * B := by
    rw [frontier_ball _ one_ne_zero]
    intro t ht
    have ht' := mem_sphere_zero_iff_norm.mp ht
    obtain ⟨i,z,hz,hze⟩ := hd t ht'
    exact ((hY t ht'.le).2.2.compare (hw i z (by linarith)) hze.symm F a).trans
      (mul_le_mul_of_nonneg_left (hb i z hz) (by positivity))
  exact ⟨v 0,Y 0,(hY 0 (by simp)).2.2,he,
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg hbd
      (subset_closure (mem_ball_self zero_lt_one))⟩

include hG in
/-- The maximum principle step works for any shrinkage factor q on the
half bidisks. It does not depend on how the coefficients were chosen. -/
private theorem vanish_of_half_bound (W : I → D₂ → Fin m → Vec)
    (hw : ∀ i z, ‖z‖ ≤ 1 → Framed G (A.w i z) (W i z))
    (hol : ∀ i z, ‖z‖ ≤ 1 →
      DifferentiableAt ℂ (fun y => blend F a (A.w i y) (W i y)) z)
    {q : ℝ} (hsmall : q * 4^(2*(e+m)) < 1)
    (hhalf : ∀ i (M : ℝ), 0 ≤ M →
      (∀ z, ‖z‖ ≤ 1 → ‖blend F a (A.w i z) (W i z)‖ ≤ M) →
      ∀ z, ‖z‖ ≤ 1/2 → ‖blend F a (A.w i z) (W i z)‖ ≤ q * M) :
    Vanish C G F a := by
  intro x hx v hv w hw'
  haveI : Nonempty I := by
    obtain ⟨_,_,_,_,_,hd⟩ := A.disks x hx
    obtain ⟨i,_⟩ := hd 1 norm_one
    exact ⟨i⟩
  let H := fun i z => blend F a (A.w i z) (W i z)
  obtain ⟨i,z,hz,hmax⟩ := maximum_bidisk H hol
  let M := ‖H i z‖
  have hM : 0 ≤ M := norm_nonneg _
  have hd := disk_bound A G hG F a W hw
    (q * M) (fun j => hhalf j M hM (hmax j))
  obtain ⟨u,U,hU,hpt,hu⟩ := hd _ (A.inside i z hz)
  have hle : M ≤ q * 4^(2*(e+m)) * M := by
    calc
      M ≤ 4^(e+m) * ‖blend F a u U‖ := (hw i z hz).compare hU hpt.symm F a
      _ ≤ 4^(e+m) * (4^(e+m) * (q * M)) :=
        mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by rw [two_mul,pow_add]; ring
  have hzero : M = 0 := by
    apply le_antisymm _ hM
    by_contra! hn
    exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left hn hsmall)
  obtain ⟨s,S,hS,he,hs⟩ := hd x hx
  rw [hzero,mul_zero,mul_zero] at hs
  exact hS.vanish he (norm_le_zero_iff.mp hs) hv hw'

include A hG in
/-- After lifting the sections to each bidisk, jet cancellation provides
a nonzero coefficient vector with the required half-bidisk bound. -/
theorem dim_section (N : ℕ)
    (hcard : Fintype.card I * N ^ 2 < Fintype.card κ)
    (hsmall : 3 * (1/2:ℝ)^N * 4^(2*(e+m)) < 1) :
    ∃ a : κ → ℂ, a ≠ 0 ∧ Vanish C G F a := by
  have hL (i : I) : ∃ W : D₂ → Fin m → Vec, ∀ z : D₂, ‖z‖ ≤ 1 →
      DifferentiableAt ℂ (A.w i) z ∧ DifferentiableAt ℂ W z ∧ Framed G (A.w i z) (W z) := by
    obtain ⟨x,hx,hw⟩ := A.small i
    exact nice_lifts hw (hG x hx)
  choose W hw using hL
  let f : I → κ → D₂ → ℂ := fun i k z => (F k).ev (A.w i z) (W i z)
  have hf (i : I) (k : κ) (z : D₂) (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (f i k) z :=
    eval_diff _ (hw i z hz).1 (hw i z hz).2.1
  obtain ⟨b,hb,hj⟩ := kill_jets f N hf hcard
  exact ⟨b,hb,vanish_of_half_bound A G hG F b W
    (fun i z hz => (hw i z hz).2.2)
    (fun i z hz => blend_diff F b (hw i z hz).1 (hw i z hz).2.1) hsmall hj⟩

end Levi.CP2.Ten
