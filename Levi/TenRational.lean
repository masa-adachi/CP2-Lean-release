import Levi.TenDefs
import Levi.ClearedSlope

/-!
# Clearing an affine polynomial ratio at the cone vertex

A polynomial in local translated coordinates has a homogeneous lift
on the cone. Multiplying each lift by the coordinate power belonging
to the other polynomial gives two analytic germs of the same degree.
The denominator is checked on a particular line through the origin.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

private theorem coordinate (i : Fin 3) : AnalyticAt ℂ (fun v : Vec => v i) 0 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _

private theorem Poly.lifted {f : D₂ → ℂ} (hf : Poly f) (i : Fin 3) (o : D₂) :
    ∃ (n : ℕ) (F : Vec → ℂ), AnalyticAt ℂ F 0 ∧
      ∀ (v : Vec), v i ≠ 0 → ∀ t : ℂ,
        F (t • v) = (t * v i) ^ n * f (chart i (point v) - o) := by
  induction hf with
  | const a =>
    refine ⟨0,fun _ => a,analyticAt_const,?_⟩
    intros
    simp
  | fst =>
    refine ⟨1,fun v => v (i+1) - v i * o.1,
      (coordinate _).sub ((coordinate _).mul analyticAt_const),?_⟩
    intro v hv t
    rw [point_eq (nonzero_of_coord hv),chart_mk]
    simp only [Pi.smul_apply,smul_eq_mul,Prod.fst_sub,pow_one]
    field_simp
    ring
  | snd =>
    refine ⟨1,fun v => v (i+2) - v i * o.2,
      (coordinate _).sub ((coordinate _).mul analyticAt_const),?_⟩
    intro v hv t
    rw [point_eq (nonzero_of_coord hv),chart_mk]
    simp only [Pi.smul_apply,smul_eq_mul,Prod.snd_sub,pow_one]
    field_simp
    ring
  | add _ _ hf hg =>
    obtain ⟨n,F,hF,eF⟩ := hf
    obtain ⟨m,G,hG,eG⟩ := hg
    refine ⟨n+m,fun v => v i ^ m * F v + v i ^ n * G v,
      (((coordinate i).pow _).mul hF).add (((coordinate i).pow _).mul hG),?_⟩
    intro v hv t
    simp only [eF v hv,eG v hv,Pi.smul_apply,smul_eq_mul,pow_add]
    ring
  | mul _ _ hf hg =>
    obtain ⟨n,F,hF,eF⟩ := hf
    obtain ⟨m,G,hG,eG⟩ := hg
    refine ⟨n+m,fun v => F v * G v,hF.mul hG,?_⟩
    intro v hv t
    simp only [eF v hv,eG v hv,pow_add]
    ring

theorem rational_germs {τ : Equiv.Perm (Fin 3)} {S : Set P} {L : P → P}
    {o : D₂} {r : ℝ} {f g : D₂ → ℂ}
    (hS : ∀ z ∈ ball (0 : D₂) r, (chart (τ 0)).symm (o+z) ∈ S)
    (hf : Poly f) (hg : Poly g)
    (he : ∀ z ∈ ball (0 : D₂) r,
      f z = -(normalizedDual τ (L ((chart (τ 0)).symm (o+z))) (τ 1)) * g z)
    (hn : ∃ z ∈ ball (0 : D₂) r, g z ≠ 0) :
    ∃ T : Set P, IsOpen T ∧ T.Nonempty ∧ T ⊆ S ∧ SlopeGerms τ T L := by
  let i := τ 0
  let T := (chart i).source ∩ (chart i) ⁻¹' ((fun z : D₂ => z-o) ⁻¹' ball 0 r)
  obtain ⟨z,hz,hnz⟩ := hn
  have hT : IsOpen T :=
    (chart i).isOpen_inter_preimage (isOpen_ball.preimage (continuous_id.sub continuous_const))
  have hu : (chart i).symm (o+z) ∈ T := by
    have h : o+z ∈ (chart i).target := mem_univ _
    refine ⟨(chart i).map_target h,?_⟩
    change chart i ((chart i).symm (o+z)) - o ∈ ball 0 r
    rwa [(chart i).right_inv h,add_sub_cancel_left]
  have back (x : P) (hx : x ∈ T) : (chart i).symm (o + (chart i x - o)) = x := by
    rw [add_sub_cancel,(chart i).left_inv hx.1]
  refine ⟨T,hT,⟨_,hu⟩,?_,?_⟩
  · intro x hx
    rw [← back x hx]
    exact hS (chart i x - o) hx.2
  obtain ⟨n,F,hF,eF⟩ := hf.lifted i o
  obtain ⟨m,G,hG,eG⟩ := hg.lifted i o
  refine ⟨fun v => v i ^ m * F v,fun v => v i ^ n * G v,
    ((coordinate i).pow m).mul hF,((coordinate i).pow n).mul hG,?_,?_⟩
  · rintro v ⟨hv,hv'⟩
    have hvT : point v ∈ T := by rwa [point_eq hv]
    have hi : v i ≠ 0 := (chart_mem_iff hv).mp hv'.1
    have he' : f (chart i (point v) - o) = localRatio τ L v * g (chart i (point v) - o) := by
      have hh := he (chart i (point v) - o) hvT.2
      change _ = -(normalizedDual τ (L ((chart i).symm (o+_))) (τ 1)) * _ at hh
      rw [back _ hvT] at hh
      exact hh
    exact Eventually.of_forall fun t => by
      simp only [eF v hi,eG v hi,he',Pi.smul_apply,smul_eq_mul]
      ring
  · let v := rep i (o+z)
    have hv : v i ≠ 0 := (rep_self i _).trans_ne one_ne_zero
    have hc : chart i (point v) - o = z := by
      rw [point_eq (rep_ne i (o+z))]
      change chart i ((chart i).symm (o+z)) - o = z
      rw [(chart i).right_inv (mem_univ _),add_sub_cancel_left]
    refine ⟨v,⟨rep_ne _ _,hu⟩,Eventually.frequently ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hn' : t * v i ≠ 0 := mul_ne_zero ht hv
    rw [eG v hv,hc,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ hn') (mul_ne_zero (pow_ne_zero _ hn') hnz)

end Levi.CP2.Ten
