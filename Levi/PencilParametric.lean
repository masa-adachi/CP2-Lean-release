import Levi.PencilConstruction
import Levi.PencilOmittedFamily
import Levi.PencilContinueEquation
import Levi.PencilDistance
import Levi.PencilSliceBoundary

/-!
# Regular charts for the metrics actually constructed on the two sides

Fix the two omitted points at the parameter of interest. No smooth
dependence of the choice of those points on the parameter is required.
The reduced scalar is pulled back from the common affine expression.
At the center it is evaluated in the unique chart containing the center.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped ContDiff Classical

variable {d : ℕ} {F : Form d} {M : Set P} {t s a : ℂ}

namespace SolvedPencil
variable (S : SolvedPencil F M)

theorem local_value (ht : t ∉ badParameters F M) (i : Bool)
    (hs : s ∈ (S t ht).domains.D i) :
    S.localU ((S t ht).domains.a i) (t,s) = (S t ht).H i s := by
  by_cases hn : s = 0
  · subst s
    have he := (S t ht).domains.center.unique (S t ht).domains.center.exists.choose_spec hs
    simp [localU,ht,he]
  let b := (S t ht).domains.a i
  have hw : s⁻¹ + b ≠ b := by simpa using inv_ne_zero hn
  have ha : (S t ht).active (s⁻¹+b) i := ⟨hw,by simpa [flipCoord,b] using hs⟩
  have he := ((S t ht).germ ha).eq_of_nhds
  simp only [localU,hn,if_false,U,dif_pos ht]
  rw [he,pullSolution,sub_add_cancel]
  simp [flipCoord,b]

theorem unflip (S : SolvedPencil F M) (a : ℂ) {p : ℂ × ℂ} (hp : p.2 ≠ 0) :
    ∀ᶠ x in 𝓝 p.2, S.U (p.1,x⁻¹+a) =
      pullSolution d a (fun r => S.localU a (p.1,r)) (x⁻¹+a) := by
  filter_upwards [continuousAt_id.eventually_ne hp] with x hx
  change x ≠ 0 at hx
  simp [pullSolution,flipCoord,localU,hx]

/-- Regularity and the transverse variation estimate on the two fixed
charts. The zero set, cut geometry and density bounds are derived. -/
structure OrdinaryEstimates (t : ℂ) (ht : t ∉ badParameters F M) : Prop where
  metric : ∀ i, ∀ s ∈ (S t ht).domains.D i,
    MixedRegular (fun p => (S.localU ((S t ht).domains.a i) p : ℂ)) t s
  gradient : ∀ i, ∀ s ∈ (S t ht).domains.D i,
    MixedRegular (fun p => fiberU (S.localU ((S t ht).domains.a i)) p.1 p.2) t s
  base : ∀ i, ∀ s ∈ (S t ht).domains.D i,
    ContDiffAt ℝ ∞ (baseU (S.localU ((S t ht).domains.a i)) t) s
  variation : ∀ i, ∀ p ∈ frontier ((S t ht).domains.D i), ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ s in 𝓝[(S t ht).domains.D i] p,
      ‖(omittedFamily F ((S t ht).domains.a i)
        (S.localU ((S t ht).domains.a i))).r t s‖ ≤ C * infDist s ((S t ht).domains.D i)ᶜ

namespace OrdinaryEstimates
variable {S : SolvedPencil F M} {ht : t ∉ badParameters F M}

theorem interior (E : S.OrdinaryEstimates t ht) (hm : IsClosed M) (hk : IsClosed (badParameters F M))
    (i : Bool) (s : ℂ) (hs : s ∈ (S t ht).domains.D i) :
    (omittedFamily F ((S t ht).domains.a i) (S.localU ((S t ht).domains.a i))).Interior t s := by
  let D := (S t ht).domains
  have hn : omittedPoint t (D.a i) s ∉ M := by
    intro h
    have hf : s ∈ frontier (D.D i) := by rw [D.exactBoundary]; exact h
    exact hf.2 ((D.opened i).interior_eq.symm ▸ hs)
  have hcont : ContinuousAt (fun z => omittedPoint z (D.a i) s) t := by
    by_cases he : s = 0
    · simp [omittedPoint,omittedLift,he,continuousAt_const]
    · simp_rw [omittedPoint_inverse _ _ he]
      exact affinePoint_continuous.continuousAt.comp
        (continuousAt_id.prodMk continuousAt_const)
  refine ⟨omittedFamily_holP _ _ _ _,omittedFamily_holQ _ _ _ _,
    E.metric i s hs,E.gradient i s hs,?_⟩
  filter_upwards [hk.isOpen_compl.mem_nhds ht,
    hcont.preimage_mem_nhds (hm.isOpen_compl.mem_nhds hn)] with z hz hm'
  have hsm := S.local_smooth (D.a i) hz hm'
  exact ⟨hsm.of_le (WithTop.coe_le_coe.mpr le_top),S.local_equation (D.a i) hz hm' hm hsm⟩

def piece (E : S.OrdinaryEstimates t ht) (hF : AtCenter F) (hM : ContactGeometry F M)
    (hk : IsClosed (badParameters F M)) (i : Bool) : MetricFamily.RawPiece t where
  family := omittedFamily F ((S t ht).domains.a i) (S.localU ((S t ht).domains.a i))
  D := (S t ht).domains.D i
  openD := (S t ht).domains.opened i
  bounded := (S t ht).domains.bounded i
  boundary := ((S t ht).straight i).sliced ((S t ht).domains.bounded i)
  interior := E.interior hM.compact.isClosed hk i
  smoothU s hs := by
    apply S.local_smooth _ ht
    intro hm
    have hf : s ∈ frontier ((S t ht).domains.D i) := by
      rw [(S t ht).domains.exactBoundary]
      exact hm
    exact hf.2 (((S t ht).domains.opened i).interior_eq.symm ▸ hs)
  smoothZ := E.base i
  holP s _ := omittedFamily_holP _ _ _ _
  noBoundary s hs := omittedP_ne hM.offCenter ht
    (((S t ht).domains.boundary i s hs).self_of_nhds.mp hs)
  simple s _ := hF.omitted_simple _ _ ht s
  control := by
    intro p hp
    let D := (S t ht).domains
    obtain ⟨C,hC,hc⟩ := ((S t ht).solved i).distance (D.opened i) ((S t ht).straight i)
      (fun s _ => omittedP_hol _ _ _ s)
      (fun s hs => omittedP_ne hM.offCenter ht ((D.boundary i s hs).self_of_nhds.mp hs)) p hp
    obtain ⟨B,_,hb⟩ := E.variation i p hp
    refine ⟨max C B,le_max_of_le_left hC,?_⟩
    filter_upwards [self_mem_nhdsWithin,hc,hb] with s hs h₁ h₂
    refine ⟨?_,h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) infDist_nonneg)⟩
    change |Real.log (infDist s (D.D i)ᶜ) + Real.log
      (‖omittedP F t (D.a i) s‖ * Real.exp (S.localU (D.a i) (t,s)))| ≤ max C B
    rw [S.local_value ht i hs]
    exact h₁.trans (le_max_left _ _)

/-- No base-dependent selection of roots or of coordinate changes. -/
theorem change (E : S.OrdinaryEstimates t ht) (hF : AtCenter F)
    (hk : IsClosed (badParameters F M)) (i : Bool) (s : ℂ)
    (hs : s ∈ (S t ht).domains.D i) (h₀ : omittedP F t ((S t ht).domains.a i) s = 0) :
    let b := (S t ht).domains.a i
    ∀ᶠ p in 𝓝 (t,s), (omittedFamily F b (S.localU b)).P p = 0 →
      ChartTransition (omittedFamily F b (S.localU b)) (affineFamily F S.U) p id
        (omittedW b) (omittedUnit d) := by
  let b := (S t ht).domains.a i
  have hn : s ≠ 0 := fun he => hF.omittedP_zero_ne t b (he ▸ h₀)
  have he : ∀ᶠ p in 𝓝 (t,s), p.2 ≠ 0 := continuousAt_snd.eventually_ne hn
  have hr := (E.metric i s hs).smooth.eventually (by simp)
  filter_upwards [he,hr,continuousAt_fst.preimage_mem_nhds (hk.isOpen_compl.mem_nhds ht)]
    with p hp hd hz
  intro h
  have hH : DifferentiableAt ℝ (S.localU b) p :=
    Complex.reCLM.differentiableAt.comp p (hd.differentiableAt le_rfl)
  have hq := (omittedP_zero_iff F p.1 b hp).mp h
  exact omitted_switch hp h (fun he => hz (.inl ⟨p.2⁻¹+b,hq,he⟩)) hH
    (S.unflip_diff b hp hH) (S.unflip b hp)

/-- The two sides give the cut domains. Their omitted points were chosen
using transversality, independently of the positions of the roots. -/
def cuts (E : S.OrdinaryEstimates t ht) (hF : AtCenter F) (hM : ContactGeometry F M)
    (hk : IsClosed (badParameters F M)) : CutCharts F S.U t := by
  let e := Fintype.equivFin Bool
  let D := (S t ht).domains
  refine ⟨Fintype.card Bool,fun j => E.piece hF hM hk (e.symm j),
    fun j => omittedW (D.a (e.symm j)),fun _ => omittedUnit d,?_,?_,?_⟩
  · exact fun j s hs => E.change hF hk _ s hs.1 hs.2
  · intro i j x hx y hy he
    let b := D.a (e.symm i)
    let c := D.a (e.symm j)
    change x⁻¹ + b = y⁻¹ + c at he
    have hx' : x ≠ 0 := fun h => hF.omittedP_zero_ne t b (h ▸ hx.2)
    have hy' : y ≠ 0 := fun h => hF.omittedP_zero_ne t c (h ▸ hy.2)
    have hij : i = j := by
      apply e.symm.injective
      apply D.unique (x⁻¹+b)
      · simpa [b] using inv_ne_zero hx'
      · simpa [b] using (show x ∈ D.D (e.symm i) from hx.1)
      · rw [he]
        simpa [c] using inv_ne_zero hy'
      · rw [he]
        simpa [c] using (show y ∈ D.D (e.symm j) from hy.1)
    refine ⟨hij,?_⟩
    unfold b c at he
    rw [hij] at he
    exact inv_injective (add_right_cancel he)
  · intro w hw
    have hm : affinePoint (t,w) ∉ M := fun h => ht (.inr ⟨(t,w),⟨h,hw⟩,rfl⟩)
    obtain ⟨i,hn,hi⟩ := D.covers w hm
    refine ⟨e i,(w-D.a i)⁻¹,?_,?_⟩
    · simp only [e.symm_apply_apply]
      refine ⟨hi,?_⟩
      apply (omittedP_zero_iff F t (D.a i) (inv_ne_zero (sub_ne_zero.mpr hn))).mpr
      rw [inv_inv,sub_add_cancel]
      exact hw
    · simp [omittedW]

end OrdinaryEstimates

/-- The family estimates left after solving the ordinary fibers.
The second field refers only to the fixed coordinates chosen by the
construction, without arbitrary cut domains or changes of frame. -/
structure Estimates where
  distinguished : Distinguished F S.U
  ordinary : ∀ t, ∀ ht : t ∉ badParameters F M, S.OrdinaryEstimates t ht
  critical : ∀ z ∈ badParameters F M, Degeneration F M S.U (badParameters F M) z

def Estimates.variation {S : SolvedPencil F M} (E : S.Estimates) (hF : AtCenter F)
    (hM : ContactGeometry F M) (hk : IsClosed (badParameters F M)) : S.Variation where
  distinguished := E.distinguished
  regular t ht := ⟨(E.ordinary t ht).cuts hF hM hk⟩
  critical := E.critical

end SolvedPencil
end Levi.ConePencil
