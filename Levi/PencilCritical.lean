import Levi.PencilDiskLimit
import Levi.PencilContactLocus
import Levi.PencilTransport

/-!
# Critical fibers of the affine pencil

At each distinct limiting root we decide whether its point lies in the
hypersurface. Choose a small common radius only after this decision.
There are no assumed limits of contact sums, no extensions of the metric
on singular fibers and no prescribed partition of the nearby roots.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped Classical

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ}
  {K : Set ℂ} {M : Set P} {z c : ℂ}

def affinePoint (p : ℂ × ℂ) := point ![p.1,1,p.2]

theorem affine_hol (F : Form d) (p : ℂ × ℂ) (j : Fin 3) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => F.A ![x.1,1,x.2] j) p := by
  apply (F.analytic j _).comp (f := fun x : ℂ × ℂ => ![x.1,1,x.2])
  refine AnalyticAt.pi (f := fun i (x : ℂ × ℂ) => ![x.1,1,x.2] i) ?_
  intro i
  match i with
  | 0 => exact analyticAt_fst
  | 1 => exact analyticAt_const
  | 2 => exact analyticAt_snd

theorem affinePoint_continuous : Continuous affinePoint := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hn : (![p.1,1,p.2] : Vec) ≠ 0 := by
    intro he
    exact one_ne_zero (show (1:ℂ) = 0 from congrFun he 1)
  have hv : Continuous (fun x : ℂ × ℂ => (![x.1,1,x.2] : Vec)) := by
    refine continuous_pi fun i => ?_
    match i with
    | 0 => exact continuous_fst
    | 1 => exact continuous_const
    | 2 => exact continuous_snd
  exact (continuousAt_point hn).comp (f := fun x : ℂ × ℂ => (![x.1,1,x.2] : Vec))
    hv.continuousAt

theorem AtCenter.circles (h : AtCenter F) (U : ℂ × ℂ → ℝ) (z c : ℂ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝 z, ∀ w ∈ sphere c r, (affineFamily F U).p t w ≠ 0 := by
  let G := affineFamily F U
  letI := h.finite U z
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ w : RootsAt G z, dist w.val c ≠ r := by
    apply eventually_all.mpr
    intro w
    by_cases he : dist w.val c = 0
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact he.trans_ne hr.ne
    exact (continuousAt_id.eventually_ne (Ne.symm he)).filter_mono nhdsWithin_le_nhds |>.mono
      fun r hr => Ne.symm hr
  filter_upwards [hv] with r hr
  have ho : IsOpen {p : ℂ × ℂ | p.2 ∉ sphere c r} :=
    isClosed_sphere.isOpen_compl.preimage continuous_snd
  have he := h.cover_roots U (z := z) ho (fun w hw h' => hr ⟨w,hw⟩ (mem_sphere.mp h'))
  exact he.mono fun _ ht w hw hz => ht w hz hw

/-- Information on the reduced metric away from a real contact,
and in the normal coordinate at each real contact. -/
structure Degeneration (F : Form d) (M : Set P) (U : ℂ × ℂ → ℝ)
    (K : Set ℂ) (z : ℂ) : Prop where
  ordinary : ∀ w, affinePoint (z,w) ∉ M →
    Nonempty (InteriorChart (affineFamily F U) K z w)
  contact : ∀ w, (z,w) ∈ contactLocus F M →
    ∃ D : BoundaryContact (affineFamily F U) K z,
      ContinuousAt D.W (z,0) ∧ D.W (z,0) = w

namespace Degeneration
variable (H : Degeneration F M U K z)

include H in
private theorem off_limit (hF : AtCenter F) (hM : IsClosed M)
    (h₀ : affinePoint (z,c) ∉ M) [NeBot (𝓝[Kᶜ] z)]
    (hs : ∀ t ∉ K, SimpleSlice (affineFamily F U) t)
    (he : ∀ t ∉ K, ∀ w, affinePoint (t,w) ∉ M → FiberEquation (affineFamily F U) t w) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∃ b, Tendsto (diskSum (affineFamily F U) c r) (𝓝[Kᶜ] z) (𝓝 b) := by
  have ho : ∀ᶠ p in 𝓝 (z,c), affinePoint p ∉ M :=
    affinePoint_continuous.continuousAt.preimage_mem_nhds (hM.isOpen_compl.mem_nhds h₀)
  rw [nhds_prod_eq] at ho
  obtain ⟨a,ha,b,hb,h⟩ := eventually_prod_iff.mp ho
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hb
  filter_upwards [hF.circles U z c,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with r hn (hr : 0 < r) (hr' : r < R)
  have hb' (w : ℂ) (hw : w ∈ closedBall c r) := hsub (closedBall_subset_closedBall hr'.le hw)
  refine disk_limit hr (fun p => affine_hol F p 2) (fun p => affine_hol F p 0)
    (hF.finite U) (eventually_mem_nhdsWithin.mono fun t ht => hs t ht) ?_ hn ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ha] with t ht hta
    exact fun w hw => he t ht w (h hta (hb' w hw))
  · intro w hw
    obtain ⟨D⟩ := H.ordinary w (h (mem_of_mem_nhds ha) (hb' w hw))
    exact D.limit

include H in
theorem has_limit (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ t ∉ K, SimpleSlice (affineFamily F U) t)
    (he : ∀ t ∉ K, ∀ w, affinePoint (t,w) ∉ M → FiberEquation (affineFamily F U) t w) :
    ∃ b, Tendsto (baseSum (affineFamily F U)) (𝓝[Kᶜ] z) (𝓝 b) := by
  rcases eq_or_neBot (𝓝[Kᶜ] z) with h|h
  · exact ⟨0,by rw [h]; exact tendsto_bot⟩
  letI := h
  apply hF.limit_of_disks
  intro c hc
  by_cases hm : affinePoint (z,c) ∈ M
  · have hp : (z,c) ∈ contactLocus F M := ⟨hm,hc⟩
    obtain ⟨D,hd,he'⟩ := H.contact c hp
    have hl : Tendsto (fun t => D.W (t,0)) (𝓝 z) (𝓝 c) := by
      rw [← he']
      exact hd.tendsto.comp (by rw [nhds_prod_eq]; exact tendsto_id.prodMk tendsto_const_nhds)
    exact D.disk_limit (hF.finite U) (affine_hol F _ 2) hc (hM.simple _ hp)
      (hl.mono_left nhdsWithin_le_nhds)
  · exact H.off_limit hF hM.compact.isClosed hm hs he

end Degeneration
end Levi.ConePencil
