import Levi.ClassicalPlaque
import Levi.PlaqueInterior
import Levi.PlaneCutoffs
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Interior estimates up to the transverse deleted set

The input equation is pointwise on the open set. The small translations,
outer cutoff, transverse cutoffs, and admissibility of the tests are derived.
-/
noncomputable section
namespace Levi.Transverse.Plaque
open Set Filter Topology Metric MeasureTheory
open scoped Manifold ContDiff

local notation "X" => ℂ × ℂ
variable {Ω : Set ℂ} {V U : Set X} {q b : X → ℝ} {A : X → Bilinear (Cot X)}
  {k C : ℝ} {ι : Type*} [Fintype ι]

def domain (Ω : Set ℂ) (V : Set X) : Set X := V ∩ (Prod.snd ⁻¹' Ω)

def densityOn (Ω : Set ℂ) (z : X) : ℝ := diskDensity Ω z.2

def FirstEnergy (Ω : Set ℂ) (V : Set X) (q : X → ℝ) : Prop :=
  IntegrableOn (fun z => ‖fderiv ℝ q z‖ ^ 2) (domain Ω V) volume ∧
  IntegrableOn (fun z => ‖densityOn Ω z • q z‖ ^ 2) (domain Ω V) volume ∧
  ∃ M : ℝ, ∀ z ∈ domain Ω V, |q z| ≤ M

def SecondEnergy (Ω : Set ℂ) (U : Set X) (q : X → ℝ) (v : X) : Prop :=
  IntegrableOn (fun z => ‖fderiv ℝ (fun y => fderiv ℝ q y v) z‖ ^ 2) (domain Ω U) volume ∧
  IntegrableOn (fun z => ‖densityOn Ω z • fderiv ℝ q z v‖ ^ 2) (domain Ω U) volume

theorem FirstEnergy.mono (h : FirstEnergy Ω V q) (hs : U ⊆ V) : FirstEnergy Ω U q := by
  obtain ⟨hg,hp,M,hb⟩ := h
  have hu : domain Ω U ⊆ domain Ω V := fun _ h => ⟨hs h.1,h.2⟩
  exact ⟨hg.mono_set hu,hp.mono_set hu,M,fun _ hy => hb _ (hu hy)⟩

theorem open_domain (ho : IsOpen Ω) (hv : IsOpen V) : IsOpen (domain Ω V) :=
  hv.inter (ho.preimage continuous_snd)

private theorem transverse_cont (ho : IsOpen Ω) (hb : Ω ⊆ ball (0:ℂ) 1) :
    ContinuousOn (densityOn Ω) (domain Ω V) := by
  have hs : Ω ⊆ ball (1:ℂ) 2 := by
    intro z hz
    apply mem_ball.mpr
    refine (dist_triangle z 0 1).trans_lt ?_
    simpa using (show dist z 0 + 1 < 2 by linarith [mem_ball.mp (hb hz)])
  exact (diskDensity_continuousOn ho (unit_outside hb) hs).comp
    continuous_snd.continuousOn (fun _ h => h.2)

private theorem outer_test (hv : IsOpen V) (hu : IsCompact U) (hs : U ⊆ V) :
    ∃ (S : Set X) (χ : X → ℝ) (D : ℝ), IsCompact S ∧ U ⊆ S ∧ S ⊆ V ∧
      ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ S ∧
      (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧ (∀ z ∈ S, speed χ z ≤ D) ∧ (∀ z ∈ U, χ z = 1) := by
  obtain ⟨S,hS,hUS,hSV⟩ := exists_compact_between hu hv hs
  obtain ⟨g,hz,hg,hb⟩ := exists_smooth_zero_one_nhds_of_isClosed 𝓘(ℝ, X)
    isOpen_interior.isClosed_compl hu.isClosed (disjoint_compl_left.mono_right hUS)
  have hh : tsupport g ⊆ S := by
    apply closure_minimal _ hS.isClosed
    exact fun y hy => interior_subset (by_contra fun hn => hy (hz.self_of_nhdsSet y hn))
  have hd : ContDiff ℝ 1 g := (contMDiff_iff_contDiff.mp g.contMDiff).of_le (by simp)
  obtain ⟨D,hD⟩ := hS.exists_bound_of_continuousOn (hd.continuous_fderiv le_rfl).continuousOn
  exact ⟨S,g,D,hS,fun y hy => interior_subset (hUS hy),hSV,hd,
    hS.of_isClosed_subset (isClosed_tsupport g) hh,hh,hb,hD,hg.self_of_nhdsSet⟩

theorem deleted_interior (B : Basis ι ℝ X)
    (ho : IsOpen Ω) (hb : Ω ⊆ ball (0:ℂ) 1) (hv : IsOpen V)
    (hu : IsCompact U) (hs : U ⊆ V)
    {v : X} (hz : v.2 = 0) (a : Fields (domain Ω V) A b v k C)
    (hq : ContDiffOn ℝ 2 q (domain Ω V))
    (hd : ∀ z ∈ domain Ω V, divFlux B A q z = b z * densityOn Ω z ^ 2 * reaction (q z))
    (h : FirstEnergy Ω V q) :
    SecondEnergy Ω U q v := by
  letI : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have ht := open_domain ho hv
  have w := weak_of_equation (b := b) (ρ := densityOn Ω) volume B ht a.smoothA hq hd
  obtain ⟨S,χ,D,hS,hUS,hSV,hχ,hc,hsχ,hr,hD,h₁⟩ := outer_test hv hu hs
  have hm : MeasurableSet (domain Ω S) :=
    hS.measurableSet.inter (ho.preimage continuous_snd).measurableSet
  obtain ⟨H⟩ := plane_cutoffs ho hb hc hm (fun _ h => h.2) (fun _ h => ⟨hsχ h.1,h.2⟩)
  obtain ⟨δ,hδ,hsub⟩ := hS.exists_thickening_subset_open hv hSV
  have hn : 0 < ‖v‖ + 1 := by positivity
  have box : ∀ t : ℝ, |t| < δ / (‖v‖ + 1) → ∀ x ∈ domain Ω S,
      x + t • v ∈ domain Ω V ∧ densityOn Ω (x + t • v) = densityOn Ω x := by
    intro t hlt x hx
    have he : (x + t • v).2 = x.2 := by simp [hz]
    refine ⟨⟨hsub (mem_thickening_iff.mpr ⟨x,hx.1,?_⟩),?_⟩,by simp only [densityOn,he]⟩
    · rw [add_comm,dist_add_self_left,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (abs_nonneg t)).trans_lt ((lt_div_iff₀ hn).mp hlt)
    · change (x + t • v).2 ∈ Ω
      rw [he]
      exact hx.2
  obtain ⟨hg,hp,M,hM⟩ := h
  exact w.interior a hm ht hq (div_pos hδ hn) box hχ (fun z _ => hr z)
    (fun z h => hD z h.1) (transverse_cont ho hb) hg hp hM H
    (hu.measurableSet.inter (ho.preimage continuous_snd).measurableSet)
    (fun _ h => ⟨hUS h.1,h.2⟩) (fun _ h => h₁ _ h.1)
end Levi.Transverse.Plaque
