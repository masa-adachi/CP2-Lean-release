import Levi.TenRadialPoly

/-!
# The derivative of each radial order is a polynomial in the direction

The proof uses the one-variable interpolation argument from
Levi.EntirePolynomial, applied directly to the two coordinates.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric
namespace Radial
private theorem inv_at_infinity : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact tendsto_inv₀_cobounded

private theorem lower_order (n : ℕ) (f : ℂ → ℂ) (a : ℂ)
    (h : Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * f z) (cocompact ℂ) (𝓝 0)) :
    Tendsto (fun z : ℂ => z⁻¹ ^ n * dslope f a z) (cocompact ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => 1 - z⁻¹ * a) (cocompact ℂ) (𝓝 1) := by
    simpa using (inv_at_infinity.mul_const a).const_sub 1
  have hu : Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * f a) (cocompact ℂ) (𝓝 0) := by
    simpa using (inv_at_infinity.pow (n+1)).mul_const (f a)
  have hv := (h.sub hu).mul (ht.inv₀ one_ne_zero)
  rw [sub_zero, zero_mul] at hv
  refine Tendsto.congr' ?_ hv
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
    (isCompact_singleton (x := a)).compl_mem_cocompact] with z hz hz'
  change z ≠ 0 at hz
  change z ≠ a at hz'
  have h1 : 1 - z⁻¹ * a = (z - a) / z := by field_simp
  rw [dslope_of_ne _ hz', slope_def_field, h1, pow_succ, inv_div]
  field_simp [sub_ne_zero.mpr hz']
  ring

private theorem interpolate {u : D₂ → ℂ} (hu : Poly u) (n : ℕ)
    (F : D₂ → ℂ → ℂ) (h : ∀ v, Differentiable ℂ (F v))
    (growth : ∀ v, Tendsto (fun z : ℂ => z⁻¹ ^ n * F v z) (cocompact ℂ) (𝓝 0))
    (nodes : ∀ᶠ a in cocompact ℂ, Poly (fun v => F v a)) :
    Poly (fun v => F v (u v)) := by
  induction n generalizing F with
  | zero =>
    have he : (fun v => F v (u v)) = fun _ => 0 :=
      funext fun v => (h v).apply_eq_of_tendsto_cocompact _ (by simpa using growth v)
    rw [he]
    exact Poly.const 0
  | succ n ih =>
    obtain ⟨a,ha⟩ := nodes.exists
    let g := fun v => dslope (F v) a
    have hg (v) : Differentiable ℂ (g v) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr
        (h v).differentiableOn)
    have hn : ∀ᶠ b in cocompact ℂ, Poly (fun v => g v b) := by
      filter_upwards [nodes, (isCompact_singleton (x := a)).compl_mem_cocompact] with b hb hne
      change b ≠ a at hne
      simp only [g,dslope_of_ne _ hne,slope_def_field,div_eq_mul_inv]
      exact (hb.sub ha).mul (Poly.const _)
    have hp := ih g hg (fun v => lower_order n (F v) a (growth v)) hn
    have he : (fun v => F v (u v)) = fun v => (u v - a) * g v (u v) + F v a := by
      funext v
      unfold g
      rw [← smul_eq_mul,sub_smul_dslope,sub_add_cancel]
    rw [he]
    exact ((hu.sub (Poly.const _)).mul hp).add ha

theorem along {f : D₂ → ℂ} (hf : ∀ᶠ z in 𝓝 (0:D₂), DifferentiableAt ℂ f z)
    (n : ℕ) (a b : D₂) :
    Tendsto (fun z : ℂ => z⁻¹ ^ (n+1) * D f n (z • a + b)) (cocompact ℂ) (𝓝 0) := by
  have ht := (linewise hf n b a).continuous.tendsto 0
  simp only [zero_smul,zero_add] at ht
  have hv := inv_at_infinity.mul (ht.comp inv_at_infinity)
  rw [zero_mul] at hv
  refine Tendsto.congr' ?_ hv
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
  change z ≠ 0 at hz
  have he : z⁻¹ • (z • a + b) = z⁻¹ • b + a := by
    rw [smul_add,inv_smul_smul₀ hz,add_comm]
  dsimp only [Function.comp_apply]
  rw [← he,homogeneous hf,pow_succ']
  ring

end Radial

open Radial in
/-- A radial Taylor coefficient of a holomorphic germ on a bidisk is a polynomial.
Only complex differentiability near the center is required. -/
theorem radial_poly {f : D₂ → ℂ} (hf : ∀ᶠ z in 𝓝 (0:D₂), DifferentiableAt ℂ f z)
    (n : ℕ) :
    Poly (fun x : D₂ => iteratedDeriv n (fun t : ℂ => f (t • x)) 0) := by
  let F := fun (v : D₂) (z : ℂ) => D f n (z • ((1,0) : D₂) + (0,v.2))
  have hp : Poly (fun v : D₂ => F v v.1) := by
    apply interpolate Poly.fst (n+1) F (fun v => linewise hf n _ _) (fun v => along hf n _ _)
    refine Eventually.of_forall fun a => ?_
    let G := fun (_ : D₂) (z : ℂ) => D f n (z • ((0,1) : D₂) + (a,0))
    have hg : Poly (fun v : D₂ => G v v.2) :=
      interpolate Poly.snd (n+1) G (fun v => linewise hf n _ _) (fun v => along hf n _ _)
        (Eventually.of_forall fun _ => Poly.const _)
    simpa [G,F,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk] using hg
  simpa [F,D,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk] using hp

end Levi.CP2.Ten
