import Levi.SmoothLimit

/-!
# Diagonal subsequences on the open complement in CP²

The linear and nonlinear differential operators only need to be continuous
functions of the first two derivatives at each point of an affine chart.
This covers the Laplacian and the norm of the differential. No regularity of
the coefficients in the point variable is needed for passing to that limit.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Dirichlet
open scoped ContDiff Manifold

variable {K : Set P} {v : ℕ → P → ℝ} {u : P → ℝ}

def affineOutside (K : Set P) (i : Fin 3) : Set Plane4 :=
  (chart i).target ∩ (chart i).symm ⁻¹' Kᶜ

theorem affineOutside_open (hc : IsClosed K) (i : Fin 3) : IsOpen (affineOutside K i) :=
  (chart i).symm.continuousOn.isOpen_inter_preimage (chart i).open_target hc.isOpen_compl

theorem affineOutside_mem {x : P} (hx : x ∈ Kᶜ) {i : Fin 3} (hi : x ∈ (chart i).source) :
    chart i x ∈ affineOutside K i :=
  ⟨(chart i).map_source hi,by rw [mem_preimage,(chart i).left_inv hi]; exact hx⟩

def ChartBounds (K : Set P) (v : ℕ → P → ℝ) : Prop :=
  ∀ i : Fin 3, InteriorBounds (affineOutside K i) (fun n => v n ∘ (chart i).symm)

def JetAction (L : Operator) : Prop :=
  ∀ x i, x ∈ (chart i).source →
    ∃ G : (Covariant 1 × Covariant 2) → ℝ, Continuous G ∧
      ∀ u : P → ℝ, ContDiffAt ℝ ∞ (u ∘ (chart i).symm) (chart i x) →
        L u x = G (iteratedFDeriv ℝ 1 (u ∘ (chart i).symm) (chart i x),
          iteratedFDeriv ℝ 2 (u ∘ (chart i).symm) (chart i x))

/-- The sequence below is the chosen subsequence. -/
structure ChartLimit (K : Set P) (v : ℕ → P → ℝ) (u : P → ℝ) : Prop where
  bounds : ChartBounds K v
  pointwise : ∀ x ∈ Kᶜ, Tendsto (fun n => v n x) atTop (𝓝 (u x))
  smooth : ∀ i, ContDiffOn ℝ ∞ (u ∘ (chart i).symm) (affineOutside K i)
  derivatives : ∀ i (k : ℕ), ∀ z ∈ affineOutside K i,
    Tendsto (fun n => iteratedFDeriv ℝ k (v n ∘ (chart i).symm) z) atTop
      (𝓝 (iteratedFDeriv ℝ k (u ∘ (chart i).symm) z))

theorem ChartBounds.extract (h : ChartBounds K v) (hc : IsClosed K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : P → ℝ, ChartLimit K (fun n => v (φ n)) u := by
  classical
  obtain ⟨φ,hφ,hp⟩ := InteriorBounds.extract (V := affineOutside K)
    (g := fun i n => v n ∘ (chart i).symm) h
  have hh : ∀ i, JetLimits (affineOutside K i) (fun n => v (φ n) ∘ (chart i).symm) := hp
  have he (x : P) : ∃ a : ℝ, x ∈ Kᶜ → Tendsto (fun n => v (φ n) x) atTop (𝓝 a) := by
    by_cases hx : x ∈ Kᶜ
    · obtain ⟨i,hi⟩ := chart_cover x
      obtain ⟨a,ha⟩ := (hh i).pointwise (affineOutside_mem hx hi)
      exact ⟨a,fun _ => by simpa only [Function.comp_apply,(chart i).left_inv hi] using ha⟩
    · exact ⟨0,fun ht => False.elim (hx ht)⟩
  choose u hu using he
  have hb : ChartBounds K (fun n => v (φ n)) := fun i => (h i).subseq hφ
  have hg (i : Fin 3) := (hh i).smooth (affineOutside_open hc i) (hb i)
    (u := u ∘ (chart i).symm) (fun _ hz => hu _ hz.2)
  exact ⟨φ,hφ,u,hb,hu,fun i => (hg i).1,fun i => (hg i).2⟩

namespace ChartLimit
variable (h : ChartLimit K v u)
include h

theorem smooth_at (hc : IsClosed K) {x : P} (hx : x ∈ Kᶜ) :
    ContMDiffAt 𝓘(ℝ, Plane4) 𝓘(ℝ) ∞ u x := by
  let i := (chart_cover x).choose
  have hi : x ∈ (chart i).source := (chart_cover x).choose_spec
  have hs := (h.smooth i).contDiffAt ((affineOutside_open hc i).mem_nhds (affineOutside_mem hx hi))
  exact contMDiffAt_iff_source.mpr hs.contMDiffAt.contMDiffWithinAt

theorem action {L : Operator} (hl : JetAction L) (hc : IsClosed K) {x : P} (hx : x ∈ Kᶜ) :
    Tendsto (fun n => L (v n) x) atTop (𝓝 (L u x)) := by
  obtain ⟨i,hi⟩ := chart_cover x
  have hm := affineOutside_mem hx hi
  obtain ⟨G,hG,hL⟩ := hl x i hi
  have ht := (h.derivatives i 1 _ hm).prodMk_nhds (h.derivatives i 2 _ hm)
  rw [hL _ ((h.smooth i).contDiffAt ((affineOutside_open hc i).mem_nhds hm))]
  apply ((hG.tendsto _).comp ht).congr'
  obtain ⟨r,hr,C,_,hf⟩ := h.bounds i _ hm 0
  filter_upwards [hf] with n hn
  exact (hL _ (hn _ (Metric.mem_ball_self hr)).1).symm

end ChartLimit
end Levi.CP2
