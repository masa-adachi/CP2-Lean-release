import Levi.LineGerm
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Inverting the plaque parameter with a real transverse variable

The inverse of the horizontal projection is smooth jointly in both
variables. It is also holomorphic on each plaque. A smooth transverse
coordinate on the ambient chart prevents the resulting graphs from
having a zero transverse velocity.
-/

noncomputable section
namespace Levi.CP2.Param
open Set Filter Topology Metric Levi.Jets
open scoped ContDiff
abbrev X := ℂ × ℝ

def projectX (x : X → ℂ) (p : X) : X := (x p,p.2)

def horizontal (x : X → ℂ) (p : X) := deriv (fun z => x (z,p.2)) p.1

variable {x y : X → ℂ} {p : X}

private theorem horizontal_apply (hd : DifferentiableAt ℝ x p)
    (hc : DifferentiableAt ℂ (fun z => x (z,p.2)) p.1) (v : ℂ) :
    fderiv ℝ x p (v,0) = v * horizontal x p := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have h := (hd.hasFDerivAt.comp p.1 hp).unique (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  exact DFunLike.congr_fun h v

theorem horizontal_ne (hs : ∀ᶠ q in 𝓝 (0 : X), ContDiffAt ℝ ∞ x q)
    (hc : ∀ᶠ q in 𝓝 (0 : X), DifferentiableAt ℂ (fun z => x (z,q.2)) q.1)
    (hn : horizontal x 0 ≠ 0) : ∀ᶠ q in 𝓝 (0 : X), horizontal x q ≠ 0 := by
  have hd : ContinuousAt (fun q : X => fderiv ℝ x q (1,0)) 0 :=
    ((hs.self_of_nhds.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).continuousAt
  have hz (q : X) (h : ContDiffAt ℝ ∞ x q)
      (hc' : DifferentiableAt ℂ (fun z => x (z,q.2)) q.1) :
      fderiv ℝ x q (1,0) = horizontal x q :=
    (horizontal_apply (h.differentiableAt (by simp)) hc' 1).trans (one_mul _)
  have h0 := (hz 0 hs.self_of_nhds hc.self_of_nhds).trans_ne hn
  filter_upwards [hs,hc,hd.eventually_ne h0] with q hs' hc' hh
  rwa [← hz q hs' hc']

private theorem invertible (hd : DifferentiableAt ℝ x p)
    (hc : DifferentiableAt ℂ (fun z => x (z,p.2)) p.1) (hn : horizontal x p ≠ 0) :
    ∃ D : X ≃L[ℝ] X, HasFDerivAt (projectX x) (D : X →L[ℝ] X) p := by
  let L := (fderiv ℝ x p).prod (ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hd' : HasFDerivAt (projectX x) L p := hd.hasFDerivAt.prodMk hasFDerivAt_snd
  have hzero (u : X) (h : L u = 0) : u = 0 := by
    obtain ⟨z,t⟩ := u
    have ht : t = 0 := congrArg Prod.snd h
    subst t
    have hz : fderiv ℝ x p (z,0) = 0 := congrArg Prod.fst h
    rw [horizontal_apply hd hc] at hz
    exact Prod.ext ((mul_eq_zero.mp hz).resolve_right hn) rfl
  have hi : Function.Injective L.toLinearMap := by
    intro v w h
    apply sub_eq_zero.mp
    exact hzero _ (by rw [map_sub]; exact sub_eq_zero.mpr h)
  let e := LinearEquiv.ofBijective L.toLinearMap ⟨hi,LinearMap.surjective_of_injective hi⟩
  exact ⟨e.toContinuousLinearEquiv,hd'⟩

structure Inverse (x : X → ℂ) where
  r : X → X
  zero : r 0 = 0
  smooth : ∀ᶠ q in 𝓝 (0 : X), ContDiffAt ℝ ∞ r q
  hol : ∀ᶠ q in 𝓝 (0 : X), DifferentiableAt ℂ (fun z => (r (z,q.2)).1) q.1
  right : ∀ᶠ q in 𝓝 (0 : X), projectX x (r q) = q
  left : ∀ᶠ q in 𝓝 (0 : X), r (projectX x q) = q

theorem make_inverse (h0 : x 0 = 0)
    (hs : ∀ᶠ q in 𝓝 (0 : X), ContDiffAt ℝ ∞ x q)
    (hc : ∀ᶠ q in 𝓝 (0 : X), DifferentiableAt ℂ (fun z => x (z,q.2)) q.1)
    (hn : horizontal x 0 ≠ 0) : Nonempty (Inverse x) := by
  have hp : projectX x 0 = 0 := Prod.ext h0 rfl
  have ha : ∀ᶠ q in 𝓝 (0 : X), ContDiffAt ℝ ∞ (projectX x) q :=
    hs.mono fun _ h => h.prodMk contDiffAt_snd
  obtain ⟨D,hD⟩ := invertible (hs.self_of_nhds.differentiableAt (by simp)) hc.self_of_nhds hn
  let e := ha.self_of_nhds.toPartialHomeomorph (projectX x) hD (by simp)
  have hs₀ : (0 : X) ∈ e.source :=
    ha.self_of_nhds.mem_toPartialHomeomorph_source hD (by simp)
  have ht₀ : (0 : X) ∈ e.target := hp ▸ (show projectX x 0 ∈ e.target from e.map_source hs₀)
  have he₀ : e.symm 0 = 0 := by
    have h : e.symm (projectX x 0) = 0 := e.left_inv hs₀
    rwa [hp] at h
  have ht : Tendsto e.symm (𝓝 0) (𝓝 0) := by
    simpa only [he₀] using (e.continuousAt_symm ht₀).tendsto
  have hright : ∀ᶠ q in 𝓝 (0 : X), projectX x (e.symm q) = q := e.eventually_right_inverse ht₀
  have hleft : ∀ᶠ q in 𝓝 (0 : X), e.symm (projectX x q) = q := e.eventually_left_inverse hs₀
  have hn' := horizontal_ne hs hc hn
  refine ⟨⟨e.symm,he₀,?_,?_,hright,hleft⟩⟩
  · filter_upwards [ht.eventually hs,ht.eventually hc,ht.eventually hn',ht.eventually ha,
      e.open_target.mem_nhds ht₀] with q hq hq' hq'' hA hT
    obtain ⟨D',hD'⟩ := invertible (hq.differentiableAt (by simp)) hq' hq''
    exact e.contDiffAt_symm hT hD' hA
  · filter_upwards [hright.eventually_nhds,ht.eventually hc,ht.eventually hn',
      e.open_target.mem_nhds ht₀] with q hr hq hq' hT
    let f (z : ℂ) := x (z,q.2)
    let g (z : ℂ) := (e.symm (z,q.2)).1
    have hz : (e.symm q).2 = q.2 := by simpa only [projectX] using congrArg Prod.snd hr.self_of_nhds
    unfold horizontal at hq'
    rw [hz] at hq hq'
    have h₁ : DifferentiableAt ℂ f (g q.1) := hq
    have h₂ : deriv f (g q.1) ≠ 0 := hq'
    have hl : ContinuousAt (fun z : ℂ => (z,q.2)) q.1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    have h₃ : ContinuousAt g q.1 := ((e.continuousAt_symm hT).comp hl).fst
    apply (HasDerivAt.of_local_left_inverse h₃ h₁.hasDerivAt h₂ ?_).differentiableAt
    filter_upwards [hl.tendsto.eventually hr] with z hh
    have ht' : (e.symm (z,q.2)).2 = q.2 := by simpa only [projectX] using congrArg Prod.snd hh
    have hx' : x (e.symm (z,q.2)) = z := congrArg Prod.fst hh
    change x ((e.symm (z,q.2)).1,q.2) = z
    have he : ((e.symm (z,q.2)).1,q.2) = e.symm (z,q.2) := Prod.ext rfl ht'.symm
    rw [he,hx']

end Levi.CP2.Param
