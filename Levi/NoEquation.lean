import Levi.Gradient
import Levi.Dependence
import Levi.Retain
import Levi.EntirePolynomial

/-!
# Obstruction to equations on regular compact saturated sets

For a degree d foliation, a nonzero homogeneous equation vanishing
on such a set must have degree strictly greater than d+2, and its
projective zero locus must have a singular point on the set.
No irreducibility or finiteness of the singular locus is assumed.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox
variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d} {K : Set P}

theorem Form.vector_hom (F : Form d) (c : ℂ) (v : Vec) :
    F.A (c • v) = c ^ (d+1) • F.A v := funext (F.hom c v)

theorem Form.diff (F : Form d) : Differentiable ℂ F.A :=
  differentiable_pi.mpr F.entire

theorem Form.analytic (F : Form d) (j : Fin 3) (v : Vec) :
    AnalyticAt ℂ (fun x => F.A x j) v :=
  Levi.EntirePolynomial.analyticAt (fun x => F.A x j) (F.entire j)
    (d := d+1) (fun c u => F.hom c u j) v

theorem Presents.proportional (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {g : Vec → ℂ} (ha : ∀ v, AnalyticAt ℂ g v) (hz : ∀ v ∈ cone K, g v = 0) :
    ∀ v ∈ cone K, F.A v ≠ 0 ∧ ∃ a : ℂ, grad g v = a • F.A v := by
  rintro v ⟨hv,hp⟩
  obtain ⟨a,he⟩ := h.cone_dependenceAt hK (g := g) (fun w hw hp' => hz w ⟨hw,hp'⟩)
    hv hp (ha v).differentiableAt
  refine ⟨(h.regular v hv).mp (hK.regular hp),a,?_⟩
  funext i
  simpa [Pi.single_apply, grad] using he (Pi.single i 1)

/-- Descend the degree by taking partial derivatives. Each has a
negative-degree ratio to the conormal before proceeding to the next step. -/
theorem Presents.no_small_equation (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {q : ℕ} (hq : q ≤ d+1) (g : Vec → ℂ) (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hz : ∀ v ∈ cone K, g v = 0) : ∀ v, g v = 0 := by
  induction q generalizing g with
  | zero =>
    obtain ⟨w, hw⟩ := cone_nonempty hK.nonempty
    intro v
    have h₁ := hom 0 w
    have h₂ := hom 0 v
    simp only [zero_smul, pow_zero, one_mul] at h₁ h₂
    exact h₂.symm.trans (h₁.trans (hz w hw))
  | succ q ih =>
    have hgrad := (h.discs hK).lower hK.compact (show q < d+1 by omega)
      (grad g) F.A (grad_diff ha) F.diff (grad_hom ha hom) F.vector_hom (h.proportional hK ha hz)
    have hg (j : Fin 3) : ∀ v, grad g v j = 0 := by
      apply ih (by omega) (fun v => grad g v j) (fun v => grad_analytic (ha v) j)
      · intros c v
        rw [grad_hom ha hom, Pi.smul_apply, smul_eq_mul]
      · intro v hv
        rw [hgrad v hv, Pi.zero_apply]
    intro v
    have eq := grad_euler ha hom v
    simp only [hg, zero_mul, Finset.sum_const_zero] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- At the limiting degree the ratio is constant on a smaller saturated
compact set. Apply the lower-degree theorem there to every component
of dg − aA and contract the resulting global identity with the Euler field. -/
theorem Presents.no_equation (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {q : ℕ} (hq : q ≤ d+2) (g : Vec → ℂ) (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v)
    (hz : ∀ v ∈ cone K, g v = 0) : ∀ v, g v = 0 := by
  by_cases hs : q ≤ d+1
  · exact h.no_small_equation hK hs g ha hom hz
  have hq' : q = d+1+1 := by omega
  subst q
  obtain ⟨S, a, sub, hn, hc, _, he, hr⟩ := (h.discs hK).same_degree_strong hK.nonempty
    hK.compact (grad g) F.A (grad_diff ha) F.diff (grad_hom ha hom) F.vector_hom
    (h.proportional hK ha hz)
  have hS := h.hol.retain hK sub hn hc hr
  have hid (j : Fin 3) (v : Vec) : grad g v j = a * F.A v j := by
    apply sub_eq_zero.mp
    refine h.no_small_equation hS (le_refl _) (fun u => grad g u j - a * F.A u j)
      (fun u => (grad_analytic (ha u) j).sub (analyticAt_const.mul (F.analytic j u))) ?_ ?_ v
    · intro c w
      dsimp only
      rw [grad_hom ha hom, Pi.smul_apply, smul_eq_mul, F.hom]
      ring
    · intro w hw
      dsimp only
      rw [he _ hw, Pi.smul_apply, smul_eq_mul, sub_self]
  intro v
  have eq := grad_euler ha hom v
  simp only [hid, mul_assoc, ← Finset.mul_sum, F.radial, mul_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Every nontrivial positive-degree homogeneous equation on the set
has a critical point on its punctured cone. -/
theorem Presents.critical (h : Presents F B) (hK : B.atlas.RegularCompact K)
    {q : ℕ} (g : Vec → ℂ) (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v)
    (hz : ∀ v ∈ cone K, g v = 0) (hn : ∃ v, g v ≠ 0) :
    ∃ v ∈ cone K, grad g v = 0 := by
  have hgt : d+1 < q := by
    by_contra hq
    obtain ⟨v,hv⟩ := hn
    exact hv (h.no_equation hK (by omega : q+1 ≤ d+2) g ha hom hz v)
  by_contra hne
  have rel := h.proportional hK ha hz
  have rev : ∀ v ∈ cone K, grad g v ≠ 0 ∧ ∃ a : ℂ, F.A v = a • grad g v := by
    intro v hv
    have hgv : grad g v ≠ 0 := fun he => hne ⟨v,hv,he⟩
    obtain ⟨a, he⟩ := (rel v hv).2
    have hh : a ≠ 0 := fun hz' => hgv (by rw [he, hz', zero_smul])
    exact ⟨hgv,a⁻¹,by rw [he, inv_smul_smul₀ hh]⟩
  obtain ⟨v,hv⟩ := cone_nonempty hK.nonempty
  exact (rel v hv).1 ((h.discs hK).lower hK.compact hgt F.A (grad g) F.diff
    (grad_diff ha) F.vector_hom (grad_hom ha hom) rev v hv)

end Levi.CP2
