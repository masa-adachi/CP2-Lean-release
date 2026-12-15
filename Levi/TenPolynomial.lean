import Levi.TenDefs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # A polynomial grid and polynomial Taylor coefficients in the dilation variable -/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

open DiscCover
variable {n : ℕ} {I : Type} {r : ℝ}

theorem Poly.dilate {f : D₂ → ℂ} (p : Poly f) (a : ℂ) :
    Poly (fun z => f (a • z)) := by
  induction p with
  | const c => exact .const c
  | fst => exact (Poly.const a).mul .fst
  | snd => exact (Poly.const a).mul .snd
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

theorem Poly.prod {g : I → D₂ → ℂ} (s : Finset I) (hg : ∀ i, Poly (g i)) :
    Poly (fun z => ∏ i ∈ s, g i z) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact Poly.const _
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hg i).mul ih

def grid (k : Grid n) (x : D₂) := basis k ![x.1,x.2,1]

theorem grid_poly (k : Grid n) : Poly (grid k) := by
  apply Poly.mul
  · exact Poly.prod (g := fun j x => x.1 - (j.val : ℂ) * 1) (Finset.univ.erase k.1)
      (fun _ => Poly.fst.sub (Poly.const _))
  · exact Poly.prod (g := fun j x => x.2 - (j.val : ℂ) * 1) (Finset.univ.erase k.2)
      (fun _ => Poly.snd.sub (Poly.const _))

theorem grid_nontrivial (hr : 0 < r) {a : Grid n → ℂ} (ha : ∃ k, a k ≠ 0) :
    ∃ z ∈ ball (0:D₂) r, ∑ k, a k * grid k z ≠ 0 := by
  obtain ⟨k,hk⟩ := ha
  let z : D₂ := ((k.1.val:ℂ),(k.2.val:ℂ))
  have hn : ∑ j, a j * grid j z ≠ 0 := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · exact mul_ne_zero hk (mul_ne_zero (lag_diag _) (lag_diag _))
    · intro j _ h
      change a j * (lag j.1 (k.1.val:ℂ) 1 * lag j.2 (k.2.val:ℂ) 1) = 0
      by_cases h1 : j.1 = k.1
      · have h2 : j.2 ≠ k.2 := fun e => h (Prod.ext h1 e)
        rw [lag_off h2,mul_zero,mul_zero]
      · rw [lag_off h1,zero_mul,mul_zero]
  by_contra! hz
  let g (t : ℂ) := ∑ j, a j * grid j (t • z)
  have hg : AnalyticOnNhd ℂ g univ := by
    intro t _
    have ha' : AnalyticAt ℂ (fun t : ℂ => ![(t • z).1,(t • z).2,(1:ℂ)]) t := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      apply Eventually.of_forall
      intro u
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i
      · exact differentiableAt_id.mul (differentiableAt_const z.1)
      · exact differentiableAt_id.mul (differentiableAt_const z.2)
      · exact differentiableAt_const (1:ℂ)
    exact (sum_analytic a _).comp (f := fun t : ℂ => ![(t • z).1,(t • z).2,(1:ℂ)]) ha'
  have he : g =ᶠ[𝓝 (0:ℂ)] (fun _ => 0) := by
    have ht : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul continuous_const : Continuous (fun t : ℂ => t • z)).tendsto 0
    exact (ht.eventually (ball_mem_nhds _ hr)).mono fun _ h => hz _ h
  have h := hg.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_univ (mem_univ _) he (mem_univ (1:ℂ))
  exact hn (by simpa only [g,one_smul] using h)

def polySpace (r : ℝ) : Submodule ℂ (↥(ball (0:D₂) r) → ℂ) where
  carrier := {g | ∃ f, Poly f ∧ ∀ z, f z.val = g z}
  add_mem' := by
    rintro _ _ ⟨f,hf,he⟩ ⟨g,hg,hk⟩
    exact ⟨_,hf.add hg,fun z => congrArg₂ (· + ·) (he z) (hk z)⟩
  zero_mem' := ⟨_,Poly.const 0,fun _ => rfl⟩
  smul_mem' := by
    rintro c _ ⟨f,hf,he⟩
    exact ⟨_,(Poly.const c).mul hf,fun z => congrArg (c * ·) (he z)⟩

structure TaylorPoly (f : D₂ → ℂ → ℂ) : Prop where
  hol : ∀ x, AnalyticAt ℂ (f x) 0
  coeff : ∀ n, Poly (fun x => iteratedDeriv n (f x) 0)

namespace TaylorPoly
variable {f g : D₂ → ℂ → ℂ}

theorem diff (h : TaylorPoly f) : TaylorPoly (fun x => deriv (f x)) :=
  ⟨fun x => (h.hol x).deriv,fun n => by simpa only [iteratedDeriv_succ'] using h.coeff (n+1)⟩

theorem add (h : TaylorPoly f) (k : TaylorPoly g) :
    TaylorPoly (fun x t => f x t + g x t) := by
  refine ⟨fun x => (h.hol x).add (k.hol x),fun n => ?_⟩
  convert (h.coeff n).add (k.coeff n) using 1
  funext x
  exact iteratedDeriv_add (h.hol x).contDiffAt (k.hol x).contDiffAt

theorem mul (h : TaylorPoly f) (k : TaylorPoly g) :
    TaylorPoly (fun x t => f x t * g x t) := by
  refine ⟨fun x => (h.hol x).mul (k.hol x),?_⟩
  intro n
  induction n generalizing f g with
  | zero => simpa only [iteratedDeriv_zero] using (h.coeff 0).mul (k.coeff 0)
  | succ n ih =>
    convert (ih h.diff k).add (ih h k.diff) using 1
    funext x
    rw [iteratedDeriv_succ']
    have he : deriv (fun t => f x t * g x t) =ᶠ[𝓝 0]
        ((fun t => deriv (f x) t * g x t) + (fun t => f x t * deriv (g x) t)) := by
      filter_upwards [(h.hol x).eventually_analyticAt,(k.hol x).eventually_analyticAt] with t ht hu
      exact (ht.differentiableAt.hasDerivAt.mul hu.differentiableAt.hasDerivAt).deriv
    exact (he.iteratedDeriv_eq n).trans (iteratedDeriv_add
      ((h.diff.hol x).mul (k.hol x)).contDiffAt ((h.hol x).mul (k.diff.hol x)).contDiffAt)

theorem scalar {a : ℂ → ℂ} (h : AnalyticAt ℂ a 0) :
    TaylorPoly (fun _ => a) := ⟨fun _ => h,fun _ => .const _⟩

theorem fixed {u : D₂ → ℂ} (h : Poly u) : TaylorPoly (fun x _ => u x) := by
  refine ⟨fun _ => analyticAt_const,?_⟩
  intro n
  convert h.mul ((scalar (analyticAt_const (v := (1:ℂ)))).coeff n) using 1
  funext x
  simpa only [mul_one] using (iteratedDeriv_const_mul (n := n) (x := (0:ℂ))
    (contDiffAt_const (c := (1:ℂ))) (u x))

theorem sum {v : I → D₂ → ℂ → ℂ} (s : Finset I) (h : ∀ i, TaylorPoly (v i)) :
    TaylorPoly (fun x t => ∑ i ∈ s, v i x t) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact fixed (.const 0)
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih
end TaylorPoly

end Levi.CP2.Ten
