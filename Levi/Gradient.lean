import Levi.ProjectiveClosure
import Levi.Ratio

/-!
# Homogeneous differentiation on the projective cone

The gradient here is complex linear, with no conjugation.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology

def grad (g : Vec → ℂ) (v : Vec) : Vec := fun j => fderiv ℂ g v (Pi.single j 1)

theorem grad_apply (g : Vec → ℂ) (v w : Vec) :
    fderiv ℂ g v w = ∑ j, grad g v j * w j := by
  have h : w = ∑ j, w j • (Pi.single j 1 : Vec) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl)

theorem grad_analytic {g : Vec → ℂ} {v : Vec} (ha : AnalyticAt ℂ g v) (j : Fin 3) :
    AnalyticAt ℂ (fun x => grad g x j) v :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1 : Vec)).analyticAt _).comp
    (f := fderiv ℂ g) ha.fderiv

theorem grad_diff {g : Vec → ℂ} (ha : ∀ v, AnalyticAt ℂ g v) : Differentiable ℂ (grad g) :=
  differentiable_pi.mpr fun j v => (grad_analytic (ha v) j).differentiableAt

theorem grad_hom {g : Vec → ℂ} {q : ℕ} (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (q+1) * g v) (c : ℂ) (v : Vec) :
    grad g (c • v) = c ^ q • grad g v := by
  have haux (a : ℂ) (ha' : a ≠ 0) : grad g (a • v) = a ^ q • grad g v := by
    funext j
    let e : Vec := Pi.single j 1
    let f : ℂ → Vec := fun t => v + t • e
    have h0 : f 0 = v := by simp [f]
    have hf : HasDerivAt f e 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const e).const_add v
    have h1 := ((ha (f 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hf).const_mul (a^(q+1))
    have h2 := (ha (a • f 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 (hf.const_smul a)
    have hi : (fun t => g (a • f t)) = fun t => a ^ (q+1) * (g ∘ f) t :=
      funext fun t => hom a (f t)
    have hc := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall (congrFun hi)))
    rw [h0, map_smul, smul_eq_mul] at hc
    apply mul_left_cancel₀ ha'
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← pow_succ']
    exact hc
  by_cases hc : c = 0
  · subst c
    have hl : Continuous (fun a : ℂ => grad g (a • v)) :=
      (grad_diff ha).continuous.comp (continuous_id.smul continuous_const)
    have hr : Continuous (fun a : ℂ => a ^ q • grad g v) :=
      (continuous_id.pow q).smul continuous_const
    have he : (fun a : ℂ => grad g (a • v)) =ᶠ[𝓝[≠] 0] (fun a => a ^ q • grad g v) :=
      eventually_mem_nhdsWithin.mono (fun a h => haux a h)
    exact tendsto_nhds_unique ((hl.continuousWithinAt (s := ({0} : Set ℂ)ᶜ) (x := 0)).tendsto.congr' he)
      (hr.continuousWithinAt.tendsto)
  exact haux c hc

theorem grad_euler {g : Vec → ℂ} {q : ℕ} (ha : ∀ v, AnalyticAt ℂ g v)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ q * g v) (v : Vec) :
    ∑ j, grad g v j * v j = (q : ℂ) * g v := by
  rw [← grad_apply]
  have hd := (ha ((1 : ℂ) • v)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    1 ((hasDerivAt_id (1 : ℂ)).smul_const v)
  have hd' := ((hasDerivAt_id (1 : ℂ)).pow q).mul_const (g v)
  have h := hd.unique (hd'.congr_of_eventuallyEq (Eventually.of_forall (fun a => hom a v)))
  simpa using h

theorem cone_nonempty {K : Set P} (hn : K.Nonempty) : (cone K).Nonempty := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  exact ⟨v,hv,hp⟩

end Levi.CP2
