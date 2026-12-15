import Levi.PencilFinal
import Levi.PencilAnalyticRegular
import Levi.PencilAnalyticSmooth
import Levi.PencilSurvivorSeparation
import Levi.PencilExtension

/-!
# Nonexistence by hyperbolic cone metrics on a pencil

A compact Levi-flat given by local holomorphic flattenings is smooth
and separates. For a given tangent reduced form, the local real boxes
are constructed by analytic continuation. Their rank and the isolated
singular locus force regularity on the hypersurface. This proves the
invariant case without the global extension argument.

For the absolute conclusion we first apply the independent collar and
rational extension results to obtain such a form.
-/
namespace Levi.ConePencil
open Levi.CP2 Set

/-- The invariant case of the pencil argument, with no restriction
on the degree or singularity types of the reduced projective form. -/
theorem no_invariant_analytic {d : ℕ} {F : Form d} {M : Set P}
    (hred : F.Reduced) (h : AnalyticLeviFlat M) (ht : F.Tangent M) : False := by
  have hs := h.smooth
  obtain ⟨sides⟩ := hs.pencilSides
  have hb := h.boxes ht
  exact cone_metric_nonexistence hred hs (hb.regular hred) ht hb sides

/-- The global form is obtained from the geometry of the hypersurface. -/
theorem no_analytic_levi_flat (M : Set P) : ¬ AnalyticLeviFlat M := by
  intro h
  obtain ⟨_,_,_,_,hred,_,_,ht⟩ := h.smooth.pencil_extension
  exact no_invariant_analytic hred h ht

end Levi.ConePencil
