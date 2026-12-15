import Levi.SlopePatch
import Levi.Uniqueness
import Levi.ClearedSlope
import Levi.MatchesPropagation

/-!
# Interfaces for the two extension arguments

A collar gives an open connected domain and a holomorphic direction on it.
Rationality requires a single nonempty slope patch. The reduction and the
identity theorem are shared by the local atlas and smooth hypersurface proofs.
None of these operations requires the global curvature integral.
-/
namespace Levi.CP2
open Set

/-- A holomorphic direction together with the domain needed for propagation. -/
structure ConnectedLineField (U : Set P) (L : P → P) : Prop where
  isOpen : IsOpen U
  connected : IsConnected U
  lineAt : ∀ x ∈ U, LineAt L x

variable {K U S : Set P} {L M : P → P} {τ : Equiv.Perm (Fin 3)}

/-- Shrink the domain without changing the field along the compact set. -/
theorem ConnectedLineField.near (hc : IsConnected K) (ho : IsOpen U) (hs : K ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) :
    ∃ V, K ⊆ V ∧ V ⊆ U ∧ ConnectedLineField V L := by
  obtain ⟨V,hV,hcV,hKV,hVU⟩ := connected_collar hc ho hs
  exact ⟨V,hKV,hVU,hV,hcV,fun _ hx => hl _ (hVU hx)⟩

/-- A single local ratio determines a reduced form on the whole domain. -/
theorem ConnectedLineField.form_of_germs (h : ConnectedLineField U L)
    (ho : IsOpen S) (hn : S.Nonempty) (hs : S ⊆ U)
    (hp : ∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source)
    (hg : SlopeGerms τ S L) :
    ∃ (d : ℕ) (F : Form d), F.Reduced ∧ MatchesOn F L U := by
  obtain ⟨d,F,hr,hm⟩ := hg.reduced ho hp (fun _ hy => h.lineAt _ (hs hy))
  exact ⟨d,F,hr,hm.propagate ho hn hs h.isOpen h.connected h.lineAt⟩

/-- Turn any extension of the conormal into a connected collar. -/
theorem SmoothLeviFlat.collar_of_extension (hs : SmoothLeviFlat K) (hm : Carries K M)
    (ho : IsOpen U) (hK : K ⊆ U) (he : EqOn L M K) (hl : ∀ y ∈ U, LineAt L y) :
    ∃ V, IsOpen V ∧ IsConnected V ∧ K ⊆ V ∧ ∃ F, (∀ y ∈ V, LineAt F y) ∧ Carries K F := by
  obtain ⟨V,hKV,_,h⟩ := ConnectedLineField.near hs.connected ho hK hl
  exact ⟨V,h.isOpen,h.connected,hKV,L,h.lineAt,hm.congr he⟩

namespace Manuscript

/-- Proposition 7.1 in terms of the neighborhood of the hypersurface. -/
def CollarExtension : Prop :=
  ∀ K, SmoothLeviFlat K → ∃ U, IsOpen U ∧ IsConnected U ∧ K ⊆ U ∧
    ∃ L, (∀ y ∈ U, LineAt L y) ∧ Carries K L

/-- Only one choice of affine coordinates on one nonempty open patch is needed. -/
def OneSlopeExtension : Prop :=
  ∀ K, SmoothLeviFlat K → ∀ U, IsOpen U → IsConnected U → K ⊆ U →
    ∀ L, (∀ y ∈ U, LineAt L y) → Carries K L →
    ∃ (τ : Equiv.Perm (Fin 3)) (S : Set P), IsOpen S ∧ S.Nonempty ∧ S ⊆ U ∧
      (∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source) ∧ SlopeGerms τ S L

end Manuscript
end Levi.CP2
