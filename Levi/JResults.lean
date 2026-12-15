import Levi.JNeighborhood
import Levi.JOrbit
import Levi.JSingular

/-!
# Coefficient neighbourhood and explicit accumulation points
The neighbourhood depends on the degree, independently of the atlas or
hypersurface. The statement about roots of unity uses trajectories only.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Levi.FlowBox

variable {d : ℕ}

theorem stable_coefficients (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Form d, (∀ i, coefficientSize F i ≤ δ) → Excludes F := by
  obtain ⟨ε,hε,h⟩ := stable_close hd
  have h3 : 0 < (3:ℝ)^(d+1) := by positivity
  exact ⟨ε / 3^(d+1), div_pos hε h3,
    fun F hf => h F (close_of_coefficients fun i => (le_div_iff₀' h3).mp (hf i))⟩

theorem stable_family (hd : 2 ≤ d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Form d, (∀ i, coefficientSize F i ≤ δ) →
      (∀ {I : Type} (B : Boxes P I), Presents F B → ∀ K, ¬ B.atlas.Exceptional K) ∧
      (∀ K, SmoothLeviFlat K → F.Tangent K → ∃ v ∈ cone K, F.A v = 0) := by
  obtain ⟨δ,hδ,h⟩ := stable_coefficients hd
  refine ⟨δ,hδ,fun F hf => ⟨?_,?_⟩⟩
  · intro I B hp
    exact (h F hf).no_exceptional hp
  · exact fun _ hk ht => (h F hf).smooth_hit hk ht

/-- Normal form of a projective zero, independent of any presentation. -/
theorem root_of_zero {v : Vec} (hv : v ≠ 0) (hz : (form d).A v = 0) :
    ∃ x : ℂ, x ^ (d^2+d+1) = 1 ∧ singularPoint d x = mk v hv := by
  have h2 : v 2 ≠ 0 := fun he => regular_infinity d hv he hz
  let x := (v 2)⁻¹ * v 0
  let y := (v 2)⁻¹ * v 1
  have heq : (![x,y,1] : Vec) = (v 2)⁻¹ • v := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact (inv_mul_cancel₀ h2).symm
  have ha : (form d).A ![x,y,1] = 0 := by
    rw [heq]
    funext i
    rw [(form d).hom,hz,Pi.zero_apply,mul_zero]
  obtain ⟨hx,hy⟩ := (affine_zero d x y).mp ha
  have hxy : (![x,y,1] : Vec) ≠ 0 := nonzero_of_coord (i := 2) one_ne_zero
  refine ⟨x,hx,?_⟩
  unfold singularPoint
  rw [← hy,point_eq hxy,eq_comm,mk_eq_iff]
  exact ⟨_,inv_ne_zero h2,heq⟩

theorem orbit_root (hd : 2 ≤ d) (p : P) :
    ∃ ζ : ℂ, ζ ^ (d^2+d+1) = 1 ∧ singularPoint d ζ ∈ closure (orbit d p) := by
  obtain ⟨v,⟨hv,hp⟩,hz⟩ := orbit_closure hd p
  obtain ⟨ζ,hζ,heq⟩ := root_of_zero hv hz
  exact ⟨ζ,hζ,heq.symm ▸ hp⟩

end Levi.CP2.Jouanolou
