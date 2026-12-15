import Levi.PencilAnalyticBoxes
import Levi.PencilBoxTransverse
import Levi.ReducedExtension

/-!
# An invariant real slice avoids the singularities of a reduced foliation

In a plaque chart only one transverse coefficient can survive. The zeros
of this holomorphic function of two complex variables cannot be isolated.
Reduction makes the projective singular set finite, and the local
injectivity of the chart therefore excludes every such zero.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P}

/-- No assumption about regularity along M is needed for a reduced
form tangent on the complexified plaques. -/
theorem RealBoxes.regular (h : RealBoxes F M) (hred : F.Reduced) :
    ∀ x (hx : x ≠ 0), mk x hx ∈ M → F.A x ≠ 0 := by
  obtain ⟨_,B,hB⟩ := F.hasPresentation
  intro x hx hm
  obtain ⟨D,hD⟩ := h _ hm
  obtain ⟨p,hp,he⟩ := D.covers _ hm hD
  have hn := D.nonzero _ hp
  let g := fun q => pairing F (D.L q) (fderiv ℂ D.L q (1,0))
  have hg : AnalyticAt ℂ g p := plaque_pairing_analytic F (D.hol _ hp) _
  have hz : g p ≠ 0 := by
    intro hz
    have hf := (hB.finite_singular hred).diff (t := {point (D.L p)})
    have ho : (B.atlas.singular \ {point (D.L p)})ᶜ ∈ 𝓝 (point (D.L p)) :=
      hf.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
    have hc : ContinuousAt (point ∘ D.L) p :=
      (continuousAt_point hn).comp (D.hol _ hp).continuousAt
    obtain ⟨q,⟨hne,hq⟩,hs,hi,ho⟩ := ((scalar_zero_accumulates
      (hg.eventually_analyticAt.mono fun _ h => h.differentiableAt) hz).and_eventually
      ((D.openS.eventually_mem hp).and ((D.point_injective hp).and
        (hc.eventually (eventually_mem_set.mpr ho))))).exists
    apply ho
    refine ⟨?_,fun h => hne (hi h)⟩
    intro hr
    have hn' := D.nonzero _ hs
    change B.atlas.regular (point (D.L q)) at hr
    rw [point_eq hn'] at hr
    exact D.transverse_nonzero hs ((hB.regular _ hn').mp hr) hq
  apply (hB.regular x hx).mp
  rw [← he,point_eq hn]
  apply (hB.regular _ hn).mpr
  intro hz'
  exact hz (by simp [g,pairing,hz'])

end Levi.ConePencil
