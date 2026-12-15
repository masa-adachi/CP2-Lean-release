import Levi.PencilHarmonicLimit
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Harmonic Dirichlet problem on a disk

On the circle the real parts of holomorphic polynomials form an algebra.
Indeed, in a mixed product of modes, each pair of opposite powers yields
a factor of the squared radius. The algebra separates points. By the
real Stone–Weierstrass theorem, continuous data can therefore be
approximated uniformly by traces of entire harmonic functions.
The maximum principle extends this approximation to the whole closed
disk, and interior compactness gives the equation for the limit.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Complex Levi.Transverse
open scoped ContDiff ComplexConjugate

namespace DiskApprox
variable {c : ℂ} {r : ℝ}

/-- A single real Fourier mode in Cartesian coordinates. -/
def mode (c : ℂ) (r : ℝ) (a : ℂ) (n : ℕ) : C(↥(sphere c r), ℝ) :=
  ⟨fun w => (a * (w.val - c)^n).re, by fun_prop⟩

/-- Finite sums of modes. -/
inductive Modes (c : ℂ) (r : ℝ) : C(↥(sphere c r), ℝ) → Prop
  | single (a : ℂ) (n : ℕ) : Modes c r (mode c r a n)
  | add {f g} : Modes c r f → Modes c r g → Modes c r (f + g)

private theorem product_re (u v : ℂ) :
    u.re * v.re = (u * v / 2).re + (u * conj v / 2).re := by
  simp [Complex.div_re]
  ring

private theorem mixed {x : ℂ} (hx : ‖x‖ = r) (a b : ℂ) (n m : ℕ) (hm : m ≤ n) :
    a * x^n * conj (b * x^m) / 2 =
      (a * conj b * ((r : ℂ)^2)^m / 2) * x^(n-m) := by
  have h : x * conj x = (r : ℂ)^2 := by
    rw [mul_conj,normSq_eq_norm_sq,hx,ofReal_pow]
  rw [← h, map_mul, map_pow,mul_pow]
  conv_lhs => rw [← Nat.sub_add_cancel hm, pow_add]
  ring

private theorem mul_modes_ordered (a b : ℂ) (n m : ℕ) (hm : m ≤ n) :
    Modes c r (mode c r a n * mode c r b m) := by
  have he : mode c r a n * mode c r b m =
      mode c r (a * b / 2) (n+m) +
      mode c r (a * conj b * ((r : ℂ)^2)^m / 2) (n-m) := by
    ext w
    have hw : ‖w.val - c‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp w.property
    change (a * (w.val-c)^n).re * (b * (w.val-c)^m).re = _ + _
    rw [product_re,mixed hw a b n m hm,
      show a * (w.val-c)^n * (b * (w.val-c)^m) / 2 =
        (a * b / 2) * (w.val-c)^(n+m) by rw [pow_add]; ring]
    rfl
  rw [he]
  exact .add (.single _ _) (.single _ _)

private theorem mul_modes (a b : ℂ) (n m : ℕ) :
    Modes c r (mode c r a n * mode c r b m) := by
  rcases le_total m n with h | h
  · exact mul_modes_ordered a b n m h
  · rw [mul_comm]
    exact mul_modes_ordered b a m n h

private theorem Modes.mul {f g} (hf : Modes c r f) (hg : Modes c r g) :
    Modes c r (f * g) := by
  induction hf with
  | single a n =>
    induction hg with
    | single b m => exact mul_modes a b n m
    | add _ _ ih₁ ih₂ => rw [mul_add]; exact .add ih₁ ih₂
  | add _ _ ih₁ ih₂ => rw [add_mul]; exact .add ih₁ ih₂

private theorem const_mode (d : ℝ) :
    Modes c r (algebraMap ℝ C(↥(sphere c r), ℝ) d) := by
  have he : algebraMap ℝ C(↥(sphere c r), ℝ) d = mode c r d 0 := by
    ext w
    change d = ((d : ℂ) * (w.val-c)^0).re
    simp
  rw [he]
  exact .single _ _

def algebra (c : ℂ) (r : ℝ) : Subalgebra ℝ C(↥(sphere c r), ℝ) where
  carrier := {f | Modes c r f}
  algebraMap_mem' := const_mode
  zero_mem' := by simpa using (const_mode (c := c) (r := r) 0)
  one_mem' := by simpa using (const_mode (c := c) (r := r) 1)
  add_mem' := fun ha hb => Modes.add ha hb
  mul_mem' := fun ha hb => Modes.mul ha hb

private theorem separates (c : ℂ) (r : ℝ) : (algebra c r).SeparatesPoints := by
  intro x y hxy
  have hm (a : ℂ) : mode c r a 1 ∈ algebra c r := Modes.single _ _
  by_cases hr : x.val.re = y.val.re
  · refine ⟨_,⟨_,hm I,rfl⟩,?_⟩
    intro h
    simp [mode] at h
    exact hxy (Subtype.ext (Complex.ext hr (by linarith)))
  · refine ⟨_,⟨_,hm 1,rfl⟩,?_⟩
    simpa [mode] using hr

private theorem Modes.entire {f} (hf : Modes c r f) :
    ∃ F : ℂ → ℂ, (∀ z : ℂ, AnalyticAt ℂ F z) ∧ ∀ w : ↥(sphere c r), (F w.val).re = f w := by
  induction hf with
  | single a n =>
    exact ⟨fun z => a * (z - c)^n,
      fun _ => analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow n),
      fun _ => rfl⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨F,hF,hf⟩ := ih₁
    obtain ⟨G,hG,hg⟩ := ih₂
    refine ⟨fun z => F z + G z, fun z => (hF z).add (hG z), fun w => ?_⟩
    rw [Complex.add_re,hf,hg]
    rfl

/-- Approximation by real parts of entire functions, for data given
only on the circle. -/
theorem approximate {g : ℂ → ℝ} (hg : ContinuousOn g (sphere c r)) (ε : ℝ) (hε : 0 < ε) :
    ∃ u : ℂ → ℝ, (∀ x, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0) ∧
      ∀ x ∈ sphere c r, |u x - g x| < ε := by
  letI : CompactSpace ↥(sphere c r) := isCompact_iff_compactSpace.mp (isCompact_sphere c r)
  obtain ⟨f,hf⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (algebra c r) (separates c r) _ hg.restrict ε hε
  obtain ⟨F,hF,he⟩ := Modes.entire (show Modes c r f.val from f.property)
  refine ⟨fun x => (F x).re, fun x => ⟨?_,planarLap_re (hF x)⟩, fun x hx => ?_⟩
  · exact reCLM.contDiff.contDiffAt.comp x ((hF x).contDiffAt.restrict_scalars ℝ)
  · have hv := hf ⟨x,hx⟩
    rw [Real.norm_eq_abs] at hv
    change |(F (⟨x,hx⟩ : ↥(sphere c r)).val).re - g x| < ε
    rw [he]
    exact hv

end DiskApprox

/-- The harmonic Dirichlet problem on any disk with continuous data
on its boundary. -/
theorem harmonic_disk {c : ℂ} {r : ℝ} (_hr : 0 < r) {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere c r)) :
    ∃ u : ℂ → ℝ, ContinuousOn u (closedBall c r) ∧ EqOn u g (sphere c r) ∧
      ∀ x ∈ ball c r, ContDiffAt ℝ ∞ u x ∧ planarLap u x = 0 :=
  harmonic_disk_limit (DiskApprox.approximate hg)

end Levi.ConePencil
