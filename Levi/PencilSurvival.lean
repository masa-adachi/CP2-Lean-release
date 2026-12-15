import Levi.PencilComparison

/-!
# Limits on a component of the limiting cut

At a change of topology, let D be just one component of the limiting
complement. Only eventual inclusion of its interior points is needed.
The uniform boundary estimate is expressed relative to a local profile
at each point of the frontier, which may include corners. Interior
subsequence compactness includes the Laplacian and first derivatives.
Uniqueness then gives convergence, including at moving interior points.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Levi.Transverse
open scoped ContDiff

/-- A limiting component and a family of approximations. -/
structure Surviving {ι : Type*} (l : Filter ι) where
  D : Set ℂ
  openD : IsOpen D
  bounded : Bornology.IsBounded D
  P : ℂ → ℂ
  Pn : ι → ℂ → ℂ
  U : ι → ℂ → ℝ
  coefficients : ∀ w ∈ D, Tendsto (fun t => Pn t w) l (𝓝 (P w))
  equations : ∀ w ∈ D, ∀ᶠ t in l,
    planarLap (U t) w = 4 * ‖Pn t w‖^2 * Real.exp (2 * U t w)
  collar : ∀ a ∈ frontier D, ∃ profile err : ℂ → ℝ,
    Tendsto err (𝓝[D] a) (𝓝 0) ∧ ∀ᶠ w in 𝓝[D] a, ∀ᶠ t in l,
      |U t w - profile w| ≤ err w

namespace Surviving
variable {ι : Type*} {l : Filter ι} (S : Surviving l)

/-- Convergence along a sequence in parameter space. -/
structure InteriorLimit (t : ℕ → ι) (u : ℂ → ℝ) : Prop where
  smooth : ∀ w ∈ S.D, ContDiffAt ℝ ∞ u w
  lap : ∀ w ∈ S.D, Tendsto (fun n => planarLap (S.U (t n)) w) atTop (𝓝 (planarLap u w))
  jet : ∀ w ∈ S.D, ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 w) →
    Tendsto (fun n => (S.U (t n) (v n), fderiv ℝ (S.U (t n)) (v n)))
      atTop (𝓝 (u w, fderiv ℝ u w))

/-- This is the remaining interior compactness input. It requires no
identification or uniqueness of the subsequential limits. -/
def Precompact : Prop :=
  ∀ t : ℕ → ι, Tendsto t atTop l → ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ),
    StrictMono σ ∧ S.InteriorLimit (t ∘ σ) u

variable {S} {t t' : ℕ → ι} {u v : ℂ → ℝ}

theorem InteriorLimit.values (h : S.InteriorLimit t u) (w : ℂ) (hw : w ∈ S.D) :
    Tendsto (fun n => S.U (t n) w) atTop (𝓝 (u w)) :=
  (continuous_fst.tendsto _).comp (h.jet w hw (fun _ => w) tendsto_const_nhds)

theorem InteriorLimit.solution (h : S.InteriorLimit t u) (ht : Tendsto t atTop l)
    (w : ℂ) (hw : w ∈ S.D) :
    planarLap u w = 4 * ‖S.P w‖^2 * Real.exp (2 * u w) := by
  have hp := ((S.coefficients w hw).comp ht).norm.pow 2
  have he := (hp.const_mul 4).mul (((h.values w hw).const_mul 2).rexp)
  exact tendsto_nhds_unique (h.lap w hw) (he.congr'
    ((ht.eventually (S.equations w hw)).mono fun _ heq => heq.symm))

theorem InteriorLimit.unique (h : S.InteriorLimit t u) (ht : Tendsto t atTop l)
    (k : S.InteriorLimit t' v) (ht' : Tendsto t' atTop l) : EqOn u v S.D := by
  apply cone_unique S.openD S.bounded h.smooth k.smooth (h.solution ht) (k.solution ht')
  intro a ha
  obtain ⟨p,e,he,hb⟩ := S.collar a ha
  apply squeeze_zero_norm' _ (show Tendsto (fun w => e w + e w) (𝓝[S.D] a) (𝓝 0)
    by simpa using he.add he)
  filter_upwards [self_mem_nhdsWithin,hb] with w hw hb'
  have hu : |u w - p w| ≤ e w := le_of_tendsto
    (((h.values w hw).sub_const _).abs) (ht.eventually hb')
  have hv : |v w - p w| ≤ e w := le_of_tendsto
    (((k.values w hw).sub_const _).abs) (ht'.eventually hb')
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hu,abs_le.mp hv])

/-- All approaches through regular fibers give one limiting solution and
the same first derivative, even if the evaluation point also moves. -/
theorem Precompact.converges [l.NeBot] [l.IsCountablyGenerated] (h : S.Precompact) :
    ∃ u : ℂ → ℝ, (∀ w ∈ S.D, ContDiffAt ℝ ∞ u w) ∧
      (∀ w ∈ S.D, planarLap u w = 4 * ‖S.P w‖^2 * Real.exp (2 * u w)) ∧
      ∀ w ∈ S.D, Tendsto (fun p : ι × ℂ =>
        (S.U p.1 p.2, fderiv ℝ (S.U p.1) p.2)) (l ×ˢ 𝓝 w) (𝓝 (u w, fderiv ℝ u w)) := by
  obtain ⟨t,ht⟩ := l.exists_seq_tendsto
  obtain ⟨σ,u,hσ,hu⟩ := h t ht
  have hu' := ht.comp hσ.tendsto_atTop
  refine ⟨u,hu.smooth,hu.solution hu',?_⟩
  intro w hw
  apply tendsto_of_subseq_tendsto
  intro p hp
  have ha := tendsto_fst.comp hp
  have hb := tendsto_snd.comp hp
  obtain ⟨τ,v,hτ,hv⟩ := h _ ha
  have hg : u =ᶠ[𝓝 w] v := by
    filter_upwards [S.openD.mem_nhds hw] with x hx
    exact hu.unique hu' hv (ha.comp hτ.tendsto_atTop) hx
  rw [hg.self_of_nhds,hg.fderiv_eq]
  exact ⟨τ,hv.jet w hw _ (hb.comp hτ.tendsto_atTop)⟩

end Surviving
end Levi.ConePencil
