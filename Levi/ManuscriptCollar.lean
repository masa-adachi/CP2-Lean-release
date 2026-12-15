import Levi.ExtensionCriteria
import Levi.ManuscriptFlow

/-!
# A local obstruction to extension in Theorem B

On a connected neighborhood, agreement on just one nonempty open set
propagates by the identity theorem. This yields a pointwise obstruction
for any proposed smooth hypersurface. No uniform chart hypothesis or
meromorphic extension hypothesis occurs in the obstruction.
-/
namespace Levi.CP2
open Set
variable {K U S : Set P} {L : P → P} {τ : Equiv.Perm (Fin 3)}

private theorem SmoothLeviFlat.not_global_match (hs : SmoothLeviFlat K)
    (h : ConnectedLineField U L) (hK : K ⊆ U) (ht : Carries K L)
    {d : ℕ} {F : Form d} (hr : F.Reduced) (hm : MatchesOn F L U) : False := by
  obtain ⟨_,_,presentation⟩ := F.hasPresentation
  exact hs.not_extends (presentation.extends_of_match hr h.isOpen hK h.lineAt ht
    (fun _ _ => rfl) hm)

/-- Even a single open matching patch is impossible, assuming the
holomorphic direction is already defined on the connected collar. -/
theorem SmoothLeviFlat.no_matching_patch (hs : SmoothLeviFlat K)
    (ho : IsOpen U) (hc : IsConnected U) (hK : K ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) (ht : Carries K L)
    (hS : IsOpen S) (hn : S.Nonempty) (hsub : S ⊆ U)
    {d : ℕ} {F : Form d} (hr : F.Reduced) (hm : MatchesOn F L S) : False := by
  exact hs.not_global_match ⟨ho,hc,hl⟩ hK ht hr (hm.propagate hS hn hsub ho hc hl)

theorem SmoothLeviFlat.no_slope_germs (hs : SmoothLeviFlat K)
    (ho : IsOpen U) (hc : IsConnected U) (hK : K ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) (ht : Carries K L)
    (hS : IsOpen S) (hn : S.Nonempty) (hsub : S ⊆ U)
    (hp : ∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source) :
    ¬ SlopeGerms τ S L := by
  intro hg
  have h : ConnectedLineField U L := ⟨ho,hc,hl⟩
  obtain ⟨_,_,hr,hm⟩ := h.form_of_germs hS hn hsub hp hg
  exact hs.not_global_match h hK ht hr hm

namespace Manuscript

theorem one_slope_of_meromorphic (mer : MeromorphicInput) : OneSlopeExtension := by
  intro K hs U ho hc hK L hl ht
  obtain ⟨τ,S,hS,hn,hsub,hp⟩ := slope_patch ho hc.nonempty hl
  obtain ⟨V,hV,hov,hvn,hg⟩ := mer K hs hs.connected U ho hc hK L hl ht τ S hS hn hsub hp
  exact ⟨τ,V,hov,hvn,hV.trans hsub,fun _ hy => hp _ (hV hy),hg⟩

theorem proposition_7_1_of_preparation (prep : Preparation) : CollarExtension := by
  intro K hs
  obtain ⟨M,hM,⟨A⟩⟩ := prep K hs
  obtain ⟨U,ho,hK,L,he,hl⟩ := A.extend hs.compact
  exact hs.collar_of_extension hM ho hK he hl

theorem theoremB_of_collar_and_one_slope (col : CollarExtension) (ext : OneSlopeExtension) :
    SmoothNonexistence := by
  intro K hs
  obtain ⟨U,ho,hc,hK,L,hl,ht⟩ := col K hs
  obtain ⟨τ,S,hS,hn,hsub,hp,hg⟩ := ext K hs U ho hc hK L hl ht
  exact hs.no_slope_germs ho hc hK hl ht hS hn hsub hp hg

theorem theoremB_of_local_contact_and_one_slope (ct : LocalContactInput) (ext : OneSlopeExtension) :
    SmoothNonexistence :=
  theoremB_of_collar_and_one_slope
    (proposition_7_1_of_preparation (preparation_of_local_contact ct)) ext

end Manuscript
end Levi.CP2
