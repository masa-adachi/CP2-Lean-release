import Levi.JLinear
import Levi.JConvergence

/-!
# Local minimizers near a limiting affine singularity

Minimize the squared field on the intersection of the affine chart,
the varying closed cone, and a fixed small ball isolating a zero of the
limit field. A nearby competitor makes every cluster point of the
minimizers a zero, hence the center. An interior subsequence then supplies
actual local minima on the affine slice.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric

private theorem min_selection {x : Vec} (hx : x 2 = 1) (hx' : ‖x‖ < 2)
    {S : ℕ → Set Vec} (hcl : ∀ n, IsClosed (S n))
    (hscale : ∀ n w, w ∈ S n → ∀ c : ℂ, c • w ∈ S n)
    {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) (hmem : ∀ n, v n ∈ S n)
    (f : ℕ → Vec → ℝ) (g : Vec → ℝ) (hcont : ∀ n, Continuous (f n))
    (hconv : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (u : ℕ → Vec) (z : Vec),
      Tendsto u atTop (𝓝 z) → ‖z‖ < 2 → Tendsto (fun n => f (φ n) (u n)) atTop (𝓝 (g z)))
    (hiso : ∀ᶠ z in 𝓝 x, z 2 = 1 → g z ≤ g x → z = x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → Vec, Tendsto y atTop (𝓝 x) ∧
      ∀ n, y n ∈ S (φ n) ∧ y n 2 = 1 ∧
        ∀ᶠ z in 𝓝 (y n), z ∈ S (φ n) → z 2 = 1 → f (φ n) (y n) ≤ f (φ n) z := by
  obtain ⟨r,hr,hU⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hiso.and (continuous_norm.continuousAt.tendsto.eventually (gt_mem_nhds hx')))
  let C := closedBall x r ∩ {z : Vec | z 2 = 1}
  have hc : IsCompact C := (isCompact_closedBall x r).inter_right
    (isClosed_eq (continuous_apply 2) continuous_const)
  let w := fun n => (v n 2)⁻¹ • v n
  have h2 : Tendsto (fun n => v n 2) atTop (𝓝 1) := hx ▸ tendsto_pi_nhds.mp hv 2
  have hw : Tendsto w atTop (𝓝 x) := by
    simpa only [inv_one,one_smul] using (h2.inv₀ one_ne_zero).smul hv
  have he : ∀ᶠ n in atTop, w n ∈ C ∩ S n := by
    filter_upwards [hw.eventually (closedBall_mem_nhds x hr),h2.eventually_ne one_ne_zero]
      with n hn hn'
    exact ⟨⟨hn,inv_mul_cancel₀ hn'⟩,hscale n _ (hmem n) _⟩
  obtain ⟨ψ,hψ,hgood⟩ := extraction_of_frequently_atTop he.frequently
  choose u hu hmin using fun n => (hc.inter_right (hcl (ψ n))).exists_isMinOn
    ⟨w (ψ n),hgood n⟩ (hcont (ψ n)).continuousOn
  obtain ⟨z,hz,σ,hσ,ht⟩ := hc.tendsto_subseq (x := u) (fun n => (hu n).1)
  have hzx : z = x := by
    apply (hU hz.1).1 hz.2
    apply le_of_tendsto_of_tendsto'
      (hconv _ (hψ.comp hσ) _ z ht (hU hz.1).2)
      (hconv _ (hψ.comp hσ) _ x (hw.comp (hψ.comp hσ).tendsto_atTop) hx')
    exact fun n => hmin (σ n) (hgood (σ n))
  subst z
  obtain ⟨τ,hτ,hint⟩ := extraction_of_frequently_atTop
    (ht.eventually (ball_mem_nhds x hr)).frequently
  refine ⟨ψ ∘ σ ∘ τ,hψ.comp (hσ.comp hτ), (u ∘ σ) ∘ τ, ht.comp hτ.tendsto_atTop, ?_⟩
  intro n
  refine ⟨(hu _).2,(hu _).1.2,?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hint n)] with z hzb hzs hz2
  exact hmin (σ (τ n)) ⟨⟨ball_subset_closedBall hzb,hz2⟩,hzs⟩

private theorem pair_limit {w : ℕ → Vec} {a : Vec} (hw : Tendsto w atTop (𝓝 a)) :
    Tendsto (fun i => pair (w i) (w i)) atTop (𝓝 (pair a a)) := by
  have h : Continuous (fun u : Vec => pair u u) :=
    pair_continuous.comp (f := fun u : Vec => (u,u)) (continuous_id.prodMk continuous_id)
  exact (h.tendsto a).comp hw

theorem affine_minima {d : ℕ} {F : ℕ → Form d} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    {S : ℕ → Set Vec} (hs : ∀ n, Admissible (F n) (S n))
    {x : Vec} (hx : x 2 = 1) (hz : (form d).A x = 0)
    {v : ℕ → Vec} (hv : Tendsto v atTop (𝓝 x)) (hmem : ∀ n, v n ∈ S n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → Vec, Tendsto y atTop (𝓝 x) ∧
      ∀ n, y n ∈ S (φ n) ∧ y n 2 = 1 ∧ ∀ᶠ z in 𝓝 (y n), z ∈ S (φ n) → z 2 = 1 →
        pair (field (F (φ n)) (y n)) (field (F (φ n)) (y n)) ≤
        pair (field (F (φ n)) z) (field (F (φ n)) z) := by
  have hx' : ‖x‖ < 2 := by rw [singular_norm hx hz]; norm_num
  let H : Form d → Vec → ℝ := fun G z => pair (field G z) (field G z)
  have h0 : H (form d) x = 0 := by simp [H,pair,field,hz,Fin.sum_univ_three]
  refine min_selection hx hx' (fun n => (hs n).closed)
    (fun n _ h => (hs n).scale h) hv hmem (fun n => H (F n)) (H (form d)) ?_ ?_ ?_
  · intro n
    have hh := (field_diff (F n)).continuous
    exact pair_continuous.comp (f := fun z => (field (F n) z, field (F n) z)) (hh.prodMk hh)
  · intro φ hφ u z hu hz'
    have ht := near_field (F := F ∘ φ) (e := e ∘ φ) (he.comp hφ.tendsto_atTop)
      (fun n => hn (φ n)) hz' hu
    exact pair_limit ht
  · filter_upwards [isolated_affine_zero hx hz] with z h h2 hle
    rw [h0] at hle
    exact h h2 (field_zero h2 (pair_zero (hle.antisymm (pair_nonneg _))))

end Levi.CP2.Jouanolou
