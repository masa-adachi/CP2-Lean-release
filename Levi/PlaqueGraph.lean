import Mathlib.Analysis.Calculus.Deriv.Prod
import Levi.GraphParameter

/-!
# The transverse graph of a smooth family of holomorphic plaques

A smooth transverse coordinate gives a left inverse on every short
vertical curve. This proves transverse regularity before straightening.
-/
noncomputable section
namespace Levi.CP2.Param
open Set Filter Topology Metric Levi.Jets
open scoped ContDiff

variable {x y g : X → ℂ} {τ : D₂ → ℝ}

def straight (g : X → ℂ) (q : X) := g q - g (q.1,0)

private theorem regular {q : X} (hg : DifferentiableAt ℝ g q)
    (hd : DifferentiableAt ℝ τ (q.1,g q))
    (he : ∀ᶠ w in 𝓝 q, τ (w.1,g w) = w.2) :
    deriv (fun t => g (q.1,t)) q.2 ≠ 0 := by
  let a (t : ℝ) := (q.1,t)
  have ha : DifferentiableAt ℝ a q.2 := (differentiableAt_const _).prodMk differentiableAt_id
  have hh := (hg.comp q.2 ha).hasDerivAt
  have hp := (hasDerivAt_const q.2 q.1).prodMk hh
  have hc := hd.hasFDerivAt.comp_hasDerivAt q.2 hp
  have h₁ := hc.unique ((hasDerivAt_id q.2).congr_of_eventuallyEq (ha.continuousAt.tendsto.eventually he))
  intro hz
  change deriv (g ∘ a) q.2 = 0 at hz
  rw [hz,Prod.mk_zero_zero,map_zero] at h₁
  exact zero_ne_one h₁

/-- Data in the unstraightened chart, on a common box around the origin. -/
structure PlaqueGraph (x y : X → ℂ) (τ : D₂ → ℝ) where
  g : X → ℂ
  a : ℝ
  b : ℝ
  graph : Graph (straight g) a b
  zero : g 0 = 0
  hol : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a)
  recover : ∀ᶠ q : X in 𝓝 0, τ (q.1,g q) = q.2
  backward : ∀ᶠ q : X in 𝓝 0, g (x q,q.2) = y q
  forward : ∃ r : X → X, Tendsto r (𝓝 0) (𝓝 0) ∧
    ∀ᶠ q : X in 𝓝 0, x (r q) = q.1 ∧ (r q).2 = q.2 ∧ y (r q) = g q

theorem has_graph (hx : x 0 = 0) (hy : y 0 = 0)
    (hs : ∀ᶠ q : X in 𝓝 0, ContDiffAt ℝ ∞ x q ∧ ContDiffAt ℝ ∞ y q)
    (hc : ∀ᶠ q : X in 𝓝 0, DifferentiableAt ℂ (fun z => x (z,q.2)) q.1 ∧
      DifferentiableAt ℂ (fun z => y (z,q.2)) q.1)
    (hn : horizontal x 0 ≠ 0)
    (hd : ∀ᶠ q : X in 𝓝 0, DifferentiableAt ℝ τ (x q,y q) ∧ τ (x q,y q) = q.2) :
    Nonempty (PlaqueGraph x y τ) := by
  obtain ⟨A⟩ := make_inverse hx (hs.mono fun _ h => h.1) (hc.mono fun _ h => h.1) hn
  let g := y ∘ A.r
  have ht : Tendsto A.r (𝓝 0) (𝓝 0) := by
    simpa only [A.zero] using A.smooth.self_of_nhds.continuousAt.tendsto
  have hs' : ∀ᶠ q : X in 𝓝 0, ContDiffAt ℝ ∞ g q := by
    filter_upwards [ht.eventually hs,A.smooth] with q h₁ h₂
    exact h₁.2.comp q h₂
  have hc' : ∀ᶠ q : X in 𝓝 0, DifferentiableAt ℂ (fun z => g (z,q.2)) q.1 := by
    filter_upwards [ht.eventually hc,A.hol,A.right.eventually_nhds] with q h₁ h₂ h₃
    have eq : (A.r q).2 = q.2 := by simpa only [projectX] using congrArg Prod.snd h₃.self_of_nhds
    have hy' := h₁.2
    rw [eq] at hy'
    apply (hy'.comp q.1 h₂).congr_of_eventuallyEq
    have hπ : ContinuousAt (fun z : ℂ => (z,q.2)) q.1 :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hπ.tendsto.eventually h₃] with z hz
    have hv : (A.r (z,q.2)).2 = q.2 := by simpa only [projectX] using congrArg Prod.snd hz
    have he : A.r (z,q.2) = ((A.r (z,q.2)).1,q.2) := Prod.ext rfl hv
    exact congrArg y he
  have hτ : ∀ᶠ q : X in 𝓝 0, DifferentiableAt ℝ τ (q.1,g q) ∧ τ (q.1,g q) = q.2 := by
    filter_upwards [ht.eventually hd,A.right] with q h₁ h₂
    have h₃ : x (A.r q) = q.1 := congrArg Prod.fst h₂
    have h₄ : (A.r q).2 = q.2 := by simpa only [projectX] using congrArg Prod.snd h₂
    rw [h₃,h₄] at h₁
    exact h₁
  have hreg : ∀ᶠ q : X in 𝓝 0, deriv (fun t => g (q.1,t)) q.2 ≠ 0 := by
    filter_upwards [hs',hτ,hτ.eventually_nhds] with q h₁ h₂ h₃
    exact regular (h₁.differentiableAt (by simp)) h₂.1 (h₃.mono fun _ h => h.2)
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp (hs'.and (hc'.and hreg))
  have hh {q : X} (hq : q ∈ graphBox a a) :=
    h (show dist q 0 < a by rw [Prod.dist_eq]; exact max_lt hq.1 hq.2)
  have h₀ : g 0 = 0 := by simp [g,A.zero,hy]
  have hol : DifferentiableOn ℂ (fun z => g (z,0)) (ball 0 a) :=
    fun z hz => (hh (q := (z,0)) ⟨hz,mem_ball_self ha⟩).2.1.differentiableWithinAt
  refine ⟨⟨g,a,a,⟨ha,ha,?_,?_,?_,?_⟩,h₀,hol,hτ.mono (fun _ h => h.2),?_,?_⟩⟩
  · intro q hq
    have hz := (hh (q := (q.1,0)) ⟨hq.1,mem_ball_self ha⟩).1
    exact ((hh hq).1.sub (hz.comp q (contDiffAt_fst.prodMk contDiffAt_const))).contDiffWithinAt
  · intro t ht' z hz
    exact (hh (q := (z,t)) ⟨hz,ht'⟩).2.1.differentiableWithinAt.sub (hol z hz)
  · intro z _
    exact sub_self _
  · intro z hz t ht'
    have hn' := (hh (q := (z,t)) ⟨hz,ht'⟩).2.2
    have hd' := (differentiableAt_of_deriv_ne_zero hn').hasDerivAt.sub_const (g (z,0))
    exact hd'.deriv.trans_ne hn'
  · filter_upwards [A.left] with q hq
    exact congrArg y hq
  · refine ⟨A.r,ht,?_⟩
    filter_upwards [A.right] with q hq
    exact ⟨congrArg Prod.fst hq,by simpa only [projectX] using congrArg Prod.snd hq,rfl⟩

end Levi.CP2.Param
