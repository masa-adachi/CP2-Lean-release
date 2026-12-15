import Levi.PencilChoice

/-!
# Bounded charts on a cut projective line

Choose an omitted point a, then use s = 1/(w-a). The point s = 0
is the center of the original pencil. The definition explicitly keeps
track of the open planar domains and their true boundary germs.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

def omittedLift (t a s : ℂ) : Vec := s • (![t,1,a] : Vec) + ![0,0,1]
def omittedPoint (t a s : ℂ) : P := point (omittedLift t a s)

/-- A disjoint cover of the punctured fiber by open sides in the sphere.
The side containing the center can also contain many other points. -/
structure OmittedCharts (M : Set P) (t : ℂ) where
  a : Bool → ℂ
  D : Bool → Set ℂ
  opened : ∀ i, IsOpen (D i)
  bounded : ∀ i, Bornology.IsBounded (D i)
  exactBoundary : ∀ i, frontier (D i) = omittedPoint t (a i) ⁻¹' M
  center : ∃! i, 0 ∈ D i
  covers : ∀ w, affinePoint (t,w) ∉ M → ∃ i, w ≠ a i ∧ (w - a i)⁻¹ ∈ D i
  unique : ∀ w i j, w ≠ a i → (w - a i)⁻¹ ∈ D i → w ≠ a j → (w - a j)⁻¹ ∈ D j → i = j

theorem OmittedCharts.boundary {M : Set P} {t : ℂ} (D : OmittedCharts M t)
    (i : Bool) (s : ℂ) (_hs : s ∈ frontier (D.D i)) :
    ∀ᶠ r in 𝓝 s, r ∈ frontier (D.D i) ↔ omittedPoint t (D.a i) r ∈ M := by
  rw [D.exactBoundary]
  exact Eventually.of_forall fun _ => Iff.rfl

theorem omittedLift_eq {w a : ℂ} (t : ℂ) (hw : w ≠ a) :
    omittedLift t a (w-a)⁻¹ = (w-a)⁻¹ • (![t,1,w] : Vec) := by
  have hn := sub_ne_zero.mpr hw
  ext i
  fin_cases i <;> simp [omittedLift]
  field_simp

theorem omittedPoint_eq {w a : ℂ} (t : ℂ) (hw : w ≠ a) :
    omittedPoint t a (w-a)⁻¹ = affinePoint (t,w) := by
  rw [omittedPoint,omittedLift_eq t hw,point_smul
    (nonzero_of_coord (i := 1) one_ne_zero) (inv_ne_zero (sub_ne_zero.mpr hw))]
  rfl

end Levi.ConePencil
