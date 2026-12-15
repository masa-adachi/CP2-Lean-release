import Levi.PencilCover
import Levi.PencilBranches
import Levi.PencilContact
import Levi.PencilClusters

/-!
# Localizing the canonical sum near a critical parameter

Use disjoint disks about the distinct limiting points, without
labelling the approaching roots. The radius can be chosen after the
local limit arguments have been supplied. The exceptional direction
does not occur in this affine chart, so roots cannot escape to infinity.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped Classical

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ} {G : MetricFamily}
  {z c : ℂ} {r : ℝ} {K : Set ℂ}

theorem AtCenter.finite (h : AtCenter F) (U : ℂ × ℂ → ℝ) (z : ℂ) :
    Finite (RootsAt (affineFamily F U) z) := by
  obtain ⟨s,_,he⟩ := h.card_bound U z
  exact Finite.of_injective (fun w => (⟨w.1,(he _).mpr w.2⟩ : ↥s))
    (fun _ _ e => Subtype.ext (congrArg (fun x : ↥s => x.val) e))

/-- The contribution from all roots in one fixed disk. -/
def diskSum (G : MetricFamily) (c : ℂ) (r : ℝ) (t : ℂ) :=
  ∑ᶠ w : RootsAt G t, if w.1 ∈ closedBall c r then contribution G t w.1 else 0

/-- A common sufficiently small radius works even when the number
of labels inside a disk changes from one parameter to another. -/
theorem AtCenter.limit_of_disks (h : AtCenter F) (U : ℂ × ℂ → ℝ)
    (hl : ∀ c, (affineFamily F U).p z c = 0 →
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ b, Tendsto (diskSum (affineFamily F U) c r)
        (𝓝[Kᶜ] z) (𝓝 b)) :
    ∃ b, Tendsto (baseSum (affineFamily F U)) (𝓝[Kᶜ] z) (𝓝 b) := by
  let G := affineFamily F U
  letI : ∀ t, Finite (RootsAt G t) := h.finite U
  letI : ∀ t, Fintype (RootsAt G t) := fun t => Fintype.ofFinite _
  have hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a b : RootsAt G z, a ≠ b → 2*r < dist a.val b.val := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases he : a = b
    · exact Eventually.of_forall fun _ hne => False.elim (hne he)
    have hp : 0 < dist a.val b.val / 2 :=
      half_pos (dist_pos.mpr (fun eq => he (Subtype.ext eq)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr _
    change r < _ at hr
    linarith
  have hh : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a : RootsAt G z, ∃ b,
      Tendsto (diskSum G a.1 r) (𝓝[Kᶜ] z) (𝓝 b) :=
    eventually_all.mpr fun a => hl a.1 a.2
  obtain ⟨r,hr,hsep,lim⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and (hd.and hh)).exists
  choose b hb using lim
  have cov : ∀ᶠ t in 𝓝 z, ∀ w, G.p t w = 0 →
      ∃ a : RootsAt G z, w ∈ closedBall a.val r := by
    apply h.cluster_roots U (O := fun x => ∃ a : RootsAt G z, x.2 ∈ closedBall a.val r)
    intro w hw
    filter_upwards [(continuous_snd.tendsto (z,w)).eventually
      (closedBall_mem_nhds w (show 0 < r from hr))] with p hp
    exact ⟨⟨w,hw⟩,hp⟩
  refine ⟨_,(tendsto_finset_sum Finset.univ fun a _ => hb a).congr' ?_⟩
  filter_upwards [cov.filter_mono nhdsWithin_le_nhds] with t ht
  change (∑ a : RootsAt G z, diskSum G a.val r t) = baseSum G t
  simp only [diskSum,baseSum,finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨a,ha⟩ := ht w.val w.2
  rw [Finset.sum_eq_single a,if_pos ha]
  · intro b _ hba
    refine if_neg fun h₀ => (not_le_of_gt (hsep b a hba)) ?_
    rw [two_mul]
    exact (dist_triangle_left b.val a.val w.val).trans
      (add_le_add (mem_closedBall.mp h₀) (mem_closedBall.mp ha))
  · simp

/-- At a simple contact the implicit function theorem identifies the
full sum on a small disk with a single normal-form contribution. -/
theorem BoundaryContact.disk_limit (D : BoundaryContact G K z)
    (hf : ∀ t, Finite (RootsAt G t)) (hp : AnalyticAt ℂ G.P (z,c))
    (hz : G.p z c = 0) (hs : fderiv ℂ G.P (z,c) (0,1) ≠ 0)
    (hw : Tendsto (fun t => D.W (t,0)) (𝓝[Kᶜ] z) (𝓝 c)) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ b, Tendsto (diskSum G c r) (𝓝[Kᶜ] z) (𝓝 b) := by
  obtain ⟨s,_,_,_,hu⟩ := root_germ hp hz hs
  rw [nhds_prod_eq] at hu
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp hu
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hb
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)]
    with r (hr : 0 < r) (hr' : r < R)
  obtain ⟨L,hL⟩ := D.has_limit
  refine ⟨L,hL.congr' ?_⟩
  filter_upwards [D.root,hw.eventually (closedBall_mem_nhds c hr),
    mem_nhdsWithin_of_mem_nhds ha] with t ht hct hat
  letI := hf t
  letI := Fintype.ofFinite (RootsAt G t)
  let x : RootsAt G t := ⟨D.W (t,0),ht⟩
  have h₀ (y : RootsAt G t) (hy : y.val ∈ closedBall c r) : y.val = s t :=
    h hat (hsub (closedBall_subset_closedBall hr'.le hy)) y.property
  unfold diskSum
  rw [finsum_eq_sum_of_fintype,Finset.sum_eq_single x, if_pos (show x.val ∈ closedBall c r from hct)]
  · intro y _ hne
    exact if_neg fun hy => hne (Subtype.ext ((h₀ y hy).trans (h₀ x hct).symm))
  · simp

end Levi.ConePencil
