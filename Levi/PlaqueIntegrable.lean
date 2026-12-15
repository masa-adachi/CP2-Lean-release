import Levi.GlobalEnergyTransfer
import Levi.Complement

/-!
# Integrability from a pointwise estimate on the deleted flow boxes

Only the two real directions tangent to a plaque are used for the
second derivatives. The function being estimated may be defined
arbitrarily on the deleted set.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Transverse.Plaque

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}
  {q : I → PlanePair → ℝ} {g : P → ℝ}

/-- A common integrable majorant for local estimates using the weighted
first energy and the derivatives along the two real plaque directions. -/
def plaqueMajorant (Ω : Set ℂ) (u : PlanePair → ℝ) (z : PlanePair) : ℝ :=
  1 + ‖fderiv ℝ u z‖ ^ 2 + ‖densityOn Ω z • u z‖ ^ 2 +
    ‖fderiv ℝ (fun y => fderiv ℝ u y (1,0)) z‖ ^ 2 +
    ‖densityOn Ω z • fderiv ℝ u z (1,0)‖ ^ 2 +
    ‖fderiv ℝ (fun y => fderiv ℝ u y (Complex.I,0)) z‖ ^ 2 +
    ‖densityOn Ω z • fderiv ℝ u z (Complex.I,0)‖ ^ 2

theorem plaqueMajorant_integrable {Ω : Set ℂ} {u : PlanePair → ℝ} {U : Set PlanePair}
    (hc : IsCompact U) (h₁ : FirstEnergy Ω U u)
    (hx : SecondEnergy Ω U u (1,0)) (hy : SecondEnergy Ω U u (Complex.I,0)) :
    IntegrableOn (plaqueMajorant Ω u) (domain Ω U) volume := by
  have hi : IntegrableOn (fun _ : PlanePair => (1 : ℝ)) (domain Ω U) volume :=
    integrableOn_const.mpr (Or.inr (lt_of_le_of_lt
      (measure_mono (show domain Ω U ⊆ U from inter_subset_left)) hc.measure_lt_top))
  exact (((((hi.add h₁.1).add h₁.2.1).add hx.1).add hx.2).add hy.1).add hy.2

/-- The chart, constant, and neighborhood may all depend on the chosen
point of the deleted set. -/
def PlaqueBound (B : Boxes P I) (K : Set P) (q : I → PlanePair → ℝ) (g : P → ℝ) : Prop :=
  ContinuousOn g Kᶜ ∧ ∀ x ∈ K, ∃ i, x ∈ (B.e i).source ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      ‖g ((B.e i).symm z)‖ ≤ C * plaqueMajorant (offTrace B K i) (q i) z

theorem PlaqueBound.integrable (hb : PlaqueBound B K q g)
    (h : Presents F B) (hk : B.atlas.Witness K)
    (he : ∀ x ∈ K, ∀ i, x ∈ (B.e i).source → ∃ U ∈ 𝓝 (B.e i x),
      IsCompact U ∧ U ⊆ (B.e i).target ∧ FirstEnergy (offTrace B K i) U (q i) ∧
      ∀ v : PlanePair, v.2 = 0 → SecondEnergy (offTrace B K i) U (q i) v) :
    Integrable (fun y : Levi.Complement.Domain K => g y.val) (Levi.Complement.vol K) := by
  apply (integrableOn_iff_comap_subtypeVal hk.compact.measurableSet.compl).mp
  apply h.global_integrable hk hb.1
  intro x hx
  obtain ⟨i,hi,C,_,hC⟩ := hb.2 x hx
  obtain ⟨U,hu,hc,ht,h₁,h₂⟩ := he x hx i hi
  have hg := plaqueMajorant_integrable hc h₁ (h₂ (1,0) rfl) (h₂ (Complex.I,0) rfl)
  obtain ⟨V,hv,ho,hxV⟩ := mem_nhds_iff.mp (inter_mem hu (eventually_nhdsWithin_iff.mp hC))
  refine ⟨i,hi,V,ho.mem_nhds hxV,?_⟩
  have hm := (open_domain (transverse_open_of_witness hk i) ho).measurableSet
  have hs : domain (offTrace B K i) V ⊆ domain (offTrace B K i) U :=
    fun _ hz => ⟨(hv hz.1).1,hz.2⟩
  have htar : domain (offTrace B K i) V ⊆ (B.e i).target := fun _ hz => ht (hs hz).1
  have hm' : MapsTo (B.e i).symm (domain (offTrace B K i) V) Kᶜ := by
    intro z hz
    apply (offTrace_iff hk.saturated ((B.e i).map_target (htar hz))).mp
    rw [show B.t i ((B.e i).symm z) = z.2 from congrArg Prod.snd ((B.e i).right_inv (htar hz))]
    exact hz.2
  have hcont := hb.1.comp ((B.e i).continuousOn_symm.mono htar) hm'
  apply ((hg.mono_set hs).integrable.const_mul C).mono' (hcont.aestronglyMeasurable hm)
  filter_upwards [ae_restrict_mem hm] with z hz
  exact (hv hz.1).2 hz.2

end Levi.CP2
