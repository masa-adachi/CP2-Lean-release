import Levi.PencilWindows

/-!
# From local first jets to convergence of the actual sum on a disk

We enumerate the roots of the original affine polynomial only inside
one regular slice. The enumeration and even its length can vary freely.
No identity between the trace and the global coefficient is an input.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric Complex Levi.Transverse
open scoped Classical ComplexConjugate ContDiff
open private curl_analytic from Levi.PencilClusters

variable {G : MetricFamily} {z c t : ℂ} {r : ℝ} {K : Set ℂ}

def FiberEquation (G : MetricFamily) (t w : ℂ) :=
  ContDiffAt ℝ 2 (fun v => G.U (t,v)) w ∧
    planarLap (fun v => G.U (t,v)) w =
      4 * ‖G.P (t,w)‖ ^ 2 * Real.exp (2 * G.U (t,w))

def SimpleSlice (G : MetricFamily) (t : ℂ) :=
  ∀ w, G.p t w = 0 → deriv (G.p t) w ≠ 0

abbrev diskU (G : MetricFamily) (t w : ℂ) := G.U (t,w)
abbrev diskT (G : MetricFamily) := clusterCurl G.p G.q

theorem disk_enumerate (hf : Finite (RootsAt G t))
    (hs : SimpleSlice G t) (hp : ∀ w ∈ closedBall c r, FiberEquation G t w)
    (hn : ∀ w ∈ sphere c r, G.p t w ≠ 0) :
    Nonempty (DiskRoots c r (G.p t) (G.q t) (diskT G t) (diskU G t) (diskSum G c r t)) := by
  letI := Fintype.ofFinite (RootsAt G t)
  let S := {x : RootsAt G t // x.val ∈ closedBall c r}
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  let a := fun j => (e j).val.val
  have ha (j) : G.p t (a j) = 0 := (e j).val.property
  have hi (j) : a j ∈ ball c r :=
    lt_of_le_of_ne (mem_closedBall.mp (e j).property)
      (fun he => hn _ (mem_sphere.mpr he) (ha j))
  refine ⟨⟨n,a,fun i j h => e.injective (Subtype.ext (Subtype.ext h)),hi,?_,
    fun j => hs _ (ha j),fun w hw => (hp w hw).1,fun w hw => (hp w hw).2,?_⟩⟩
  · intro w hw
    constructor
    · intro hw'
      let b : S := ⟨⟨w,hw'⟩,hw⟩
      exact ⟨e.symm b,by simp [a,b]⟩
    · rintro ⟨j,rfl⟩
      exact ha j
  · unfold diskSum
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter,
      Finset.sum_subtype _ (p := fun x : RootsAt G t => x.val ∈ closedBall c r)
        (by simp)]
    symm
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hg := fiberGradient_eq ((hp _ (ball_subset_closedBall (hi i))).1.differentiableAt
      (by norm_num))
    unfold traceNumerator
    change (2 * G.q t (a i) * fiberGradient (fun v => G.U (t,v)) (a i) ^ 2 -
      2 * diskT G t (a i) * fiberGradient (fun v => G.U (t,v)) (a i)) / deriv (G.p t) (a i) = _
    rw [hg]
    rfl

def JetLimit (G : MetricFamily) (K : Set ℂ) (z w : ℂ) : Prop :=
  ∃ a : ℝ, ∃ b : ℂ, Tendsto (fun p : ℂ × ℂ => (G.U p,fiberGradient (diskU G p.1) p.2))
    (𝓝[Kᶜ] z ×ˢ 𝓝 w) (𝓝 (a,b))

def diskCircle (G : MetricFamily) (t : ℂ) := clusterBoundary (G.p t) (G.q t) (diskT G t) (diskU G t)
def diskArea (G : MetricFamily) (t : ℂ) := clusterArea (G.p t) (G.q t) (diskT G t) (diskU G t)

theorem disk_limit (hr : 0 < r)
    (hP : ∀ p, AnalyticAt ℂ G.P p) (hQ : ∀ p, AnalyticAt ℂ G.Q p)
    (hf : ∀ t, Finite (RootsAt G t)) (hs : ∀ᶠ t in 𝓝[Kᶜ] z, SimpleSlice G t)
    (he : ∀ᶠ t in 𝓝[Kᶜ] z, ∀ w ∈ closedBall c r, FiberEquation G t w)
    (hn : ∀ᶠ t in 𝓝 z, ∀ w ∈ sphere c r, G.p t w ≠ 0)
    (hj : ∀ w ∈ closedBall c r, JetLimit G K z w) :
    ∃ b, Tendsto (diskSum G c r) (𝓝[Kᶜ] z) (𝓝 b) := by
  have hp (t w : ℂ) : AnalyticAt ℂ (G.p t) w :=
    (hP _).comp (analyticAt_const.prod analyticAt_id)
  have hq (t w : ℂ) : AnalyticAt ℂ (G.q t) w :=
    (hQ _).comp (analyticAt_const.prod analyticAt_id)
  have hT (p : ℂ × ℂ) : AnalyticAt ℂ (Function.uncurry (diskT G)) p :=
    curl_analytic (P := G.p) (Q := G.q) (hP p) (hQ p)
  have ht (t w : ℂ) : AnalyticAt ℂ (diskT G t) w :=
    (hT _).comp (analyticAt_const.prod analyticAt_id)
  have hreg : ∀ᶠ t in 𝓝[Kᶜ] z, ContinuousOn (diskCircle G t) (sphere c r) ∧
      ContinuousOn (diskArea G t) (closedBall c r) ∧
      clusterTrace c r (diskCircle G t) (diskArea G t) = diskSum G c r t := by
    filter_upwards [hs,he,hn.filter_mono nhdsWithin_le_nhds] with t hs' he' hn'
    obtain ⟨D⟩ := disk_enumerate (hf t) hs' he' hn'
    obtain ⟨h₁,h₂⟩ := D.continuous_integrands (fun w _ => hp t w)
      (fun w _ => hq t w) (fun w _ => ht t w)
    exact ⟨h₁,h₂,((D.simpleCluster (fun w _ => hp t w)
      (fun w _ => hq t w) (fun w _ => ht t w)).equation_11 hr h₂).symm⟩
  unfold JetLimit at hj
  choose! u W h using hj
  let H := fun w => traceNumerator (G.q z) (diskT G z) W w / G.p z w
  let A := traceSource (G.p z) (G.q z) (diskT G z) W (fun w => (u w : ℂ))
  have hl (w : ℂ) : 𝓝[Kᶜ] z ×ˢ 𝓝 w ≤ 𝓝 (z,w) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
  refine ⟨clusterTrace c r H A,Tendsto.congr' (hreg.mono fun _ h => h.2.2)
    (tendsto_clusterTrace hr (hreg.mono fun _ h => h.1) (hreg.mono fun _ h => h.2.1) ?_ ?_)⟩
  · intro w hw
    have hW := (continuous_snd.tendsto _).comp (h w (sphere_subset_closedBall hw))
    have h₁ := (hP _).continuousAt.tendsto.mono_left (hl w)
    have h₂ := (hQ _).continuousAt.tendsto.mono_left (hl w)
    have h₃ := (hT _).continuousAt.tendsto.mono_left (hl w)
    exact (((h₂.const_mul 2).mul (hW.pow 2)).sub ((h₃.const_mul 2).mul hW)).div h₁
      (hn.self_of_nhds w hw)
  · intro w hw
    have hW := (continuous_snd.tendsto _).comp (h w hw)
    have hU := (continuous_ofReal.tendsto _).comp ((continuous_fst.tendsto _).comp (h w hw))
    have h₁ := (hP _).continuousAt.tendsto.mono_left (hl w)
    have h₂ := (hQ _).continuousAt.tendsto.mono_left (hl w)
    have h₃ := (hT _).continuousAt.tendsto.mono_left (hl w)
    exact ((((h₂.const_mul 4).mul hW).sub (h₃.const_mul 2)).mul
      ((continuous_conj.tendsto _).comp h₁)).mul (hU.const_mul 2).cexp

end Levi.ConePencil
