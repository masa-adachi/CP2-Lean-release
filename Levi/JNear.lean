import Levi.JForm
import Levi.JIntrinsic
import Levi.JSingular

/-!
# Local stability of exclusion near the cyclic homogeneous form

We use a uniform bound on the coefficients of the form and their
first derivatives on the ball of radius two in the covering vector space.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology

variable {d : ℕ}

def Near (F : Form d) (ε : ℝ) : Prop :=
  ∀ v : Vec, ‖v‖ ≤ 2 → ‖F.A v - (form d).A v‖ ≤ ε ∧
    ‖fderiv ℂ F.A v - fderiv ℂ (form d).A v‖ ≤ ε

def field (F : Form d) (v : Vec) : Vec := ![F.A v 1,-F.A v 0,0]
def unitField (F : Form d) (v : Vec) : Vec := (‖field F v‖ : ℂ)⁻¹ • field F v
def pair (x y : Vec) : ℝ := ∑ i, ((star (x i)) * y i).re

structure Admissible (F : Form d) (S : Set Vec) : Prop where
  closed : IsClosed S
  scale : ∀ {v}, v ∈ S → ∀ c : ℂ, c • v ∈ S
  reg : ∀ {v}, v ∈ S → v ≠ 0 → F.A v ≠ 0
  arc : ∀ {v}, v ∈ S → v ≠ 0 → ∀ w : Vec, (∑ i, F.A v i * w i) = 0 →
    ∃ u : ℂ → Vec, u 0 = v ∧ HasDerivAt u w 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ S

def upperLimit (S : ℕ → Set Vec) : Set Vec :=
  {x | ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → Vec,
    (∀ n, y n ∈ S (φ n)) ∧ Tendsto y atTop (𝓝 x)}

theorem pair_continuous : Continuous (fun p : Vec × Vec => pair p.1 p.2) := by
  unfold pair
  fun_prop

theorem pair_nonneg (v : Vec) : 0 ≤ pair v v := by
  apply Finset.sum_nonneg
  intro i _
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (v i).re,sq_nonneg (v i).im]

theorem pair_zero {v : Vec} (he : pair v v = 0) : v = 0 := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ((star (v i)) * v i).re := by
    intro i _
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg (v i).re,sq_nonneg (v i).im]
  funext i
  have hh := (Finset.sum_eq_zero_iff_of_nonneg h).mp he i (Finset.mem_univ _)
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hh
  apply Complex.ext <;> simp only [Pi.zero_apply,Complex.zero_re,Complex.zero_im] <;>
    nlinarith [sq_nonneg (v i).re,sq_nonneg (v i).im]

theorem field_zero {F : Form d} {v : Vec} (hv : v 2 = 1) (he : field F v = 0) :
    F.A v = 0 := by
  have h1 : F.A v 1 = 0 := congrFun he 0
  have h0 : -F.A v 0 = 0 := congrFun he 1
  rw [neg_eq_zero] at h0
  have h2 := F.radial v
  simp only [Fin.sum_univ_three,h1,h0,hv,zero_mul,zero_add,mul_one] at h2
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end Levi.CP2.Jouanolou
