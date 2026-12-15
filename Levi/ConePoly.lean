import Levi.FSBackground

/-!
# Real homogeneous polynomials on the punctured cone

We only require polynomial representatives away from zero. Every
projective expression in this filtration is invariant under rescaling.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Levi.Transverse
open scoped ContDiff Manifold

inductive HomPoly : ℕ → (Vec → ℝ) → Prop
  | zero (n : ℕ) : HomPoly n (fun _ => 0)
  | const (c : ℝ) : HomPoly 0 (fun _ => c)
  | add {n : ℕ} {p q : Vec → ℝ} : HomPoly n p → HomPoly n q → HomPoly n (fun v => p v + q v)
  | scale {n : ℕ} {p : Vec → ℝ} (c : ℝ) : HomPoly n p → HomPoly n (fun v => c * p v)
  | step {n : ℕ} {p : Vec → ℝ} (L : Vec →L[ℝ] ℝ) :
      HomPoly n p → HomPoly (n+1) (fun v => L v * p v)

def PolynomialAt (n : ℕ) (f : P → ℝ) : Prop :=
  ∃ p, HomPoly (n+n) p ∧ ∀ v, v ≠ 0 → p v = weight v ^ n * f (point v)

namespace HomPoly
variable {m n : ℕ} {p q : Vec → ℝ}

theorem linear (L : Vec →L[ℝ] ℝ) : HomPoly 1 L := by
  simpa using step L (const 1)

theorem mul (hp : HomPoly m p) (hq : HomPoly n q) : HomPoly (m+n) (fun v => p v * q v) := by
  induction hp with
  | zero m => simpa using zero (m+n)
  | const c => rw [zero_add]; exact scale c hq
  | add _ _ ih jh => simp only [add_mul]; exact add ih jh
  | scale c _ ih => simp only [mul_assoc]; exact scale c ih
  | step L _ ih => rw [Nat.succ_add]; simp only [mul_assoc]; exact step L ih

theorem smooth (hp : HomPoly n p) : ContDiff ℝ ∞ p := by
  induction hp with
  | zero | const => exact contDiff_const
  | add _ _ ih jh => exact ih.add jh
  | scale c _ ih => exact contDiff_const.mul ih
  | step L _ ih => exact L.contDiff.mul ih

theorem degree_zero (hp : HomPoly n p) (hn : n = 0) : ∃ c, ∀ v, p v = c := by
  induction hp with
  | zero => exact ⟨0,fun _ => rfl⟩
  | const c => exact ⟨c,fun _ => rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih hn
    obtain ⟨b,hb⟩ := jh hn
    exact ⟨a+b,fun v => by simp only [ha,hb]⟩
  | scale c _ ih =>
    obtain ⟨a,ha⟩ := ih hn
    exact ⟨c*a,fun v => by simp only [ha]⟩
  | step => contradiction

end HomPoly

namespace PolynomialAt
variable {m n : ℕ} {f g : P → ℝ}
theorem smooth (hf : PolynomialAt n f) (x : P) : SmoothScalarAt f x := by
  obtain ⟨p,hp,he⟩ := hf
  apply descend_smooth
  intro v hv _
  apply (hp.smooth.contDiffAt.div ((weight_smooth v).pow n)
    (pow_ne_zero _ (weight_pos hv).ne')).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw
  change w ≠ 0 at hw
  rw [he w hw, mul_div_cancel_left₀ _ (pow_ne_zero _ (weight_pos hw).ne')]
  rfl

theorem mul (hf : PolynomialAt m f) (hg : PolynomialAt n g) :
    PolynomialAt (m+n) (fun x => f x * g x) := by
  obtain ⟨p,hp,he⟩ := hf
  obtain ⟨q,hq,hq'⟩ := hg
  refine ⟨_,show HomPoly (m+n+(m+n)) (fun v => p v * q v) from
    (by rw [show m+n+(m+n) = m+m+(n+n) by omega]; exact hp.mul hq),?_⟩
  intro v hv
  rw [he v hv,hq' v hv,pow_add]
  ring

end PolynomialAt
end Levi.CP2.ConeMetric
