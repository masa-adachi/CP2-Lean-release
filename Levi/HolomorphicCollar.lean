import Levi.NineSystem
import Levi.NineCover
import Levi.ExtensionCriteria

/-! # Proposition 7.1 from the smooth foliated charts of the hypersurface -/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
variable {K : Set P} {x y : P} {A : GraphView K x} {B : GraphView K y} {r : Data}

theorem local_line {L : P → P} (hs : SmoothLeviFlat K)
    (hl : ∀ q ∈ K, ConormalAt K q (L q)) (p : K) :
    ∃ F : P → P, ∀ᶠ x in 𝓝 p.val, LineAt F x ∧ (x ∈ K → F x = L x) := by
  obtain ⟨I,hI,D,i,hc,hx,⟨S⟩⟩ := patches hs hl p
  letI : Nonempty I := ⟨i⟩
  obtain ⟨B,r,hB,hr,H⟩ := uniform_series D hc
  obtain ⟨u,δ,he⟩ := extend_series (C := D i) hr hB (H i)
  rw [← hx]
  exact ⟨_,S.local_extension he⟩

theorem extend {L : P → P} (hs : SmoothLeviFlat K)
    (hl : ∀ q ∈ K, ConormalAt K q (L q)) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ ∃ F : P → P, EqOn F L K ∧ ∀ x ∈ U, LineAt F x :=
  glue_lines hs.compact (Manuscript.chosenView hs) (local_line hs hl)

end Levi.CP2.Nine

namespace Levi.CP2
open Set
variable {K : Set P}

/-- Proposition 7.1 with the open neighborhood chosen connected. -/
theorem SmoothLeviFlat.collar (hs : SmoothLeviFlat K) :
    ∃ U, IsOpen U ∧ IsConnected U ∧ K ⊆ U ∧ ∃ L, (∀ y ∈ U, LineAt L y) ∧ Carries K L := by
  obtain ⟨M,hM,h⟩ := hs.exists_conormal
  obtain ⟨U,ho,hK,L,he,hl⟩ := Nine.extend hs (fun q hq => (h q hq).2)
  exact hs.collar_of_extension hM ho hK he hl

namespace Manuscript

theorem proposition_7_1 : CollarExtension := fun _ hs => hs.collar

end Manuscript
end Levi.CP2
