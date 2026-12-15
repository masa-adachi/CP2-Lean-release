import Levi.FrameField
import Levi.PlaqueLift

/-!
# Equation (6.6) for the solution of the scalar equation

A smooth lift of a leaf covector is described by its two coefficients
acting on the real plaque derivatives. The two metric norms a and b are
compared separately to the coordinate form and its first derivative.
No integral estimates for either are input.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology MeasureTheory Levi.FlowBox Levi.Reference Levi.Complement
open Levi.Transverse.Plaque

variable {I : Type} {B : Boxes P I} {K : Set P} {d : ℕ} {F : Form d}
  {S : Initial B K} {Δ N : Operator} {u a b : P → ℝ}
  {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
  {R W : Type} [Ring R] [Algebra ℂ R] [NormedRing W] [NormedAlgebra ℂ W]

/-- The two coefficients are defined across the trace. No transverse
derivative of either of the two scalar bounds is required. -/
def LiftBounds (B : Boxes P I) (K : Set P) (q : I → PlanePair → ℝ) (a b : P → ℝ) : Prop :=
  ∀ x ∈ K, ∃ i, x ∈ (B.e i).source ∧ ∃ F H : PlanePair → (PlanePair →L[ℝ] ℂ),
    ContDiffAt ℝ 1 F (B.e i x) ∧ ContDiffAt ℝ 1 H (B.e i x) ∧
    ∃ C : ℝ, ∀ᶠ z in 𝓝[Prod.snd ⁻¹' offTrace B K i] (B.e i x),
      |a ((B.e i).symm z)| ≤ C * ‖plaqueLift (q i) F H z‖ ∧
      |b ((B.e i).symm z)| ≤ C * ‖fderiv ℝ (plaqueLift (q i) F H) z‖

private theorem lift_pair_bound {a b c m X Y : ℝ} (hm : 0 ≤ m)
    (ha : |a| ≤ c * X) (hb : |b| ≤ c * Y) :
    ‖(m * a)^2 + b^2‖ ≤ c^2 * ((m * X)^2 + Y^2) := by
  rw [Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)),mul_add]
  have h₁ := pow_le_pow_left₀ (mul_nonneg hm (abs_nonneg a)) (mul_le_mul_of_nonneg_left ha hm) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg b) hb 2
  rw [mul_pow,sq_abs,mul_pow,mul_pow,mul_left_comm] at h₁
  rw [sq_abs,mul_pow] at h₂
  rw [mul_pow,mul_pow]
  exact add_le_add h₁ h₂

theorem Background.cost_bound (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (ha : ContinuousOn a Kᶜ) (hb : ContinuousOn b Kᶜ)
    (hs : LiftBounds B K (fun i => D.plaqueQ K j χ i u) a b) :
    PlaqueBound B K (fun i => D.plaqueQ K j χ i u)
      ((D.initial h hk (disk_lifting hk) A).pairCost a b) := by
  let T := D.initial h hk (disk_lifting hk) A
  refine ⟨((((continuousOn_const.add T.continuous).sqrt).mul ha).pow 2).add (hb.pow 2),?_⟩
  intro x hx
  obtain ⟨i,hi,G,H,hG,hH,C,hc⟩ := hs x hx
  obtain ⟨M,hm⟩ := D.upper_weight hk A hx hi
  obtain ⟨L,hL,hl⟩ := plaqueLift_bound (m := fun z => T.rootWeight ((B.e i).symm z))
    hG hH (D.plaque_regular h hk A hu hi) hm
  refine ⟨i,hi,C^2 * L,mul_nonneg (sq_nonneg _) hL,?_⟩
  filter_upwards [hm,hc,hl] with z hm' hc' hl'
  rw [mul_assoc]
  exact (lift_pair_bound hm'.1 hc'.1 hc'.2).trans (mul_le_mul_of_nonneg_left hl' (sq_nonneg _))

theorem Background.equation_6_6 (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hn : GradientIdentity Δ N) (L : BoxDivergence D)
    (ha : ContinuousOn a Kᶜ) (hb : ContinuousOn b Kᶜ)
    (hs : LiftBounds B K (fun i => D.plaqueQ K j χ i u) a b) :
    Integrable (fun y : Domain K =>
      (1 + D.E (D.offset K j χ) y.val) * a y.val ^ 2 + b y.val ^ 2) (vol K) := by
  let T := D.initial h hk (disk_lifting hk) A
  have hi := (D.cost_bound h hk A hu ha hb hs).integrable h hk (D.plaque_energies h hk A hu hn L)
  have he (y : Domain K) : T.pairCost a b y.val =
      (1 + D.E (D.offset K j χ) y.val) * a y.val ^ 2 + b y.val ^ 2 := by
    rw [Initial.pairCost,mul_pow,T.root_sq]
    rfl
  exact hi.congr (Eventually.of_forall he)

theorem FrameField.finite_of_lift {D : Background B Δ} {h : Presents F B}
    {hk : B.atlas.Witness K} {A : BoxPartition B K j χ}
    (T : FrameField (D.initial h hk (disk_lifting hk) A) Δ u R W)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hn : GradientIdentity Δ N) (L : BoxDivergence D)
    (hs : LiftBounds B K (fun i => D.plaqueQ K j χ i u) T.a T.b) :
    T.FinitePair :=
  (D.cost_bound h hk A hu T.contA T.contB hs).integrable h hk (D.plaque_energies h hk A hu hn L)

end Levi.CP2
