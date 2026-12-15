import Levi.JResults
import Levi.KernelField
import Levi.TangentPath

/-!
# Intrinsic leaf closures throughout the coefficient neighbourhood
A tangent vector at a regular point extends to a smooth vector field annihilated
by the form everywhere. The endpoint estimate for the field then transfers
tangency to the closure of any set invariant by tangent paths.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Jouanolou

variable {d : ℕ} {F : Form d} {p : P} {K : Set P}

def PathInvariant (F : Form d) (K : Set P) : Prop :=
  ∀ u, TangentPath F u → point (u 0) ∈ K → point (u 1) ∈ K

theorem Form.pathLeaf_invariant (F : Form d) (p : P) : PathInvariant F (F.pathLeaf p) :=
  fun _ hu h => Travel.next hu h

theorem PathInvariant.direction (h : PathInvariant F K) (x : Vec)
    (hx : x ∈ cone (closure K)) (hr : F.A x ≠ 0)
    (w : Vec) (hw : (∑ j, F.A x j * w j) = 0) :
    ∃ u : ℂ → Vec, u 0 = x ∧ HasDerivAt u w 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), u z ∈ cone (closure K) := by
  obtain ⟨V,hV,he,hker⟩ := kernel_field hr hw
  rw [← he, ← one_smul ℂ (V x)]
  apply direction_of_short _ (short_step_of_smooth hV) hx hr 1
  intro u a hd hu
  apply h
  refine ⟨hu,fun t ht => ⟨_,hd t ht,?_⟩⟩
  calc
    _ = a * ∑ j, F.A (u t) j * V (u t) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
    _ = 0 := by rw [hker,mul_zero]

namespace Jouanolou

theorem Excludes.path_hit (h : Excludes F) (hs : PathInvariant F K) (hne : K.Nonempty) :
    ∃ v ∈ cone (closure K), F.A v = 0 :=
  h.hit isClosed_closure hne.closure hs.direction

theorem Excludes.path_closure (h : Excludes F) (p : P) :
    ∃ v ∈ cone (closure (F.pathLeaf p)), F.A v = 0 :=
  h.path_hit (F.pathLeaf_invariant p) ⟨p,Travel.start⟩

/-- All projective starting points, no atlas, no reduction assumption. -/
theorem stable_path_closure (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Form d, (∀ i, coefficientSize F i ≤ δ) →
      ∀ p : P, ∃ v ∈ cone (closure (F.pathLeaf p)), F.A v = 0 := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  exact ⟨δ,hδ,fun F hf => (h F hf).path_closure⟩

theorem orbit_subset_path (d : ℕ) (p : P) : orbit d p ⊆ (form d).pathLeaf p := by
  intro q h
  change Reaches d p q at h
  induction h with
  | start => exact Travel.start
  | next hu _ ih =>
    apply Travel.next _ ih
    exact ⟨fun t ht => ⟨hu.nz t ht,hu.reg t ht⟩,
      fun t ht => ⟨_,hu.diff t ht,annihilates _ _ _⟩⟩

theorem path_root (hd : 2 ≤ d) (p : P) :
    ∃ ζ : ℂ, ζ ^ (d^2+d+1) = 1 ∧ singularPoint d ζ ∈ closure ((form d).pathLeaf p) := by
  obtain ⟨ζ,hζ,hp⟩ := orbit_root hd p
  exact ⟨ζ,hζ,closure_mono (orbit_subset_path d p) hp⟩

end Jouanolou
end Levi.CP2
