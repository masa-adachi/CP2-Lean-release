import Levi.HolomorphicCollar
import Levi.RationalSlope
import Levi.ManuscriptFlow

/-!
# Extension of the smooth Levi direction for the pencil argument

The smooth foliation first gives a holomorphic conormal on a connected
collar. The rational slope on one open patch determines a reduced
homogeneous form, whose agreement propagates throughout the collar.
Smooth nonexistence and the obstruction for minimal sets play no role.
-/

namespace Levi.CP2

/-- A reduced projective form regular and tangent along the smooth
Levi-flat hypersurface, together with its regular atlas. -/
theorem SmoothLeviFlat.pencil_extension {M : Set P} (h : SmoothLeviFlat M) : Extends M := by
  obtain ⟨U,ho,hc,hM,L,hl,ht⟩ := h.collar
  obtain ⟨τ,S,hS,hn,hsub,hp,hg⟩ :=
    Manuscript.one_slope_extension M h U ho hc hM L hl ht
  have H : ConnectedLineField U L := ⟨ho,hc,hl⟩
  obtain ⟨d,F,hr,hm⟩ := H.form_of_germs hS hn hsub hp hg
  obtain ⟨_,_,hF⟩ := F.hasPresentation
  exact hF.extends_of_match hr ho hM hl ht (fun _ _ => rfl) hm

end Levi.CP2
