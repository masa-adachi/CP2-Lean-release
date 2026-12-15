import Levi.HomogeneousRatio
import Levi.DenseDenominator
import Levi.ReduceForm
import Levi.DirectionAgreement

/-!
# Clearing the slope in §8

Write the coordinates in the order X, Y, Z. The slope A/B in the
chart X ≠ 0 gives the form B(X dZ − Z dX) − A(X dY − Y dX).
This is defined before any common factor is removed.
-/
noncomputable section
namespace Levi.CP2
open Filter Set Topology MvPolynomial

variable {n : ℕ} {A B : MvPolynomial (Fin 3) ℂ} {S : Set P} {L : P → P}

def clearedSlope (τ : Equiv.Perm (Fin 3)) (ha : A.IsHomogeneous n) (hb : B.IsHomogeneous n) :
    Form n where
  A v i := ![v (τ 1) * eval v A - v (τ 2) * eval v B,
    -(v (τ 0) * eval v A),v (τ 0) * eval v B] (τ.symm i)
  entire := by
    intro i
    have h₁ : Differentiable ℂ (fun v : Vec => eval v A) :=
      fun v => (Levi.EntirePolynomial.eval_analyticAt A v).differentiableAt
    have h₂ : Differentiable ℂ (fun v : Vec => eval v B) :=
      fun v => (Levi.EntirePolynomial.eval_analyticAt B v).differentiableAt
    generalize τ.symm i = j
    fin_cases j
    · exact ((differentiable_apply (τ 1)).mul h₁).sub ((differentiable_apply (τ 2)).mul h₂)
    · exact ((differentiable_apply (τ 0)).mul h₁).neg
    · exact (differentiable_apply (τ 0)).mul h₂
  hom := by
    intro c v i
    rw [eval_scale ha,eval_scale hb,pow_succ]
    generalize τ.symm i = j
    fin_cases j <;> simp <;> ring
  radial := by
    intro v
    rw [← Equiv.sum_comp τ,Fin.sum_univ_three]
    simp
    ring

def normalizedDual (τ : Equiv.Perm (Fin 3)) (y : P) := rep (τ 2) (chart (τ 2) y)

def localRatio (τ : Equiv.Perm (Fin 3)) (L : P → P) (v : Vec) :=
  -(normalizedDual τ (L (point v)) (τ 1))

/-- The unproved meromorphic extension input is only needed for one
ratio on an open patch. The numerator and denominator need not be
polynomial or homogeneous. -/
def SlopeGerms (τ : Equiv.Perm (Fin 3)) (S : Set P) (L : P → P) : Prop :=
  ∃ f g : Vec → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
    (∀ v ∈ cone S, ∀ᶠ t : ℂ in 𝓝[≠] 0, f (t • v) = localRatio τ L v * g (t • v)) ∧
    ∃ v ∈ cone S, ∃ᶠ t : ℂ in 𝓝[≠] 0, g (t • v) ≠ 0

variable {τ : Equiv.Perm (Fin 3)}

theorem clearedSlope_at (ha : A.IsHomogeneous n) (hb : B.IsHomogeneous n)
    {v : Vec} (hv : v ≠ 0) (hi : point v ∈ (chart (τ 0)).source)
    (hj : L (point v) ∈ (chart (τ 2)).source) (h : Incident (point v) (L (point v)))
    (hn : eval v B ≠ 0) (he : eval v A = localRatio τ L v * eval v B) :
    (clearedSlope τ ha hb).A v ≠ 0 ∧ point ((clearedSlope τ ha hb).A v) = L (point v) := by
  let w := normalizedDual τ (L (point v))
  have hw : w ≠ 0 := rep_ne _ _
  have hw₂ : w (τ 2) = 1 := rep_self _ _
  have hp : point w = L (point v) := (point_eq hw).trans ((chart (τ 2)).left_inv hj)
  have hr := h v w hv hw rfl hp
  rw [← Equiv.sum_comp τ,Fin.sum_univ_three,hw₂,one_mul] at hr
  have hx : v (τ 0) ≠ 0 := (chart_mem_iff hv).mp (by rwa [← point_eq hv])
  change eval v A = -(w (τ 1)) * eval v B at he
  have hid : (clearedSlope τ ha hb).A v = (v (τ 0) * eval v B) • w := by
    funext i
    obtain ⟨k,rfl⟩ := τ.surjective i
    fin_cases k <;> simp [clearedSlope,he,hw₂]
    · linear_combination -eval v B * hr
    · ring
  have hn' := mul_ne_zero hx hn
  rw [hid]
  have hv' := smul_ne_zero hn' hw
  refine ⟨hv',?_⟩
  rw [point_eq hv',← hp,point_eq hw]
  exact ((mk_eq_iff hw hv').mpr ⟨_,hn',rfl⟩).symm

theorem SlopeGerms.reduced (hg : SlopeGerms τ S L) (ho : IsOpen S)
    (hp : ∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source)
    (hl : ∀ y ∈ S, LineAt L y) :
    ∃ (d : ℕ) (G : Form d), G.Reduced ∧ MatchesOn G L S := by
  obtain ⟨f,g,⟨p,hp'⟩,⟨q,hq'⟩,he,hne⟩ := hg
  obtain ⟨n,A,B,ha,hb,⟨v,hv,hv'⟩,h⟩ := exists_homogeneous_ratio hp' hq' he hne
  have hh (w : Vec) (hw : w ∈ cone S) (hb' : eval w B ≠ 0) :
      (clearedSlope τ ha hb).A w ≠ 0 ∧ point ((clearedSlope τ ha hb).A w) = L (point w) := by
    have hw' : point w ∈ S := by obtain ⟨h₀,h₁⟩ := hw; rwa [point_eq h₀]
    exact clearedSlope_at ha hb (Classical.choose hw) (hp _ hw').1 (hp _ hw').2
      (hl _ hw').1 hb' (h w hw)
  obtain ⟨d,G,hr,hm⟩ := (clearedSlope τ ha hb).reduce ⟨v,(hh _ hv hv').1⟩
  refine ⟨d,G,hr,MatchesOn.of_dense ?_
    (dense_denominator hb (fun e => hv' (by rw [e,map_zero])) ho) (fun y hy => (hl y hy).2.1)⟩
  intro y hy w hw e _
  have hz : w ∈ cone S := ⟨hw,by rw [← point_eq hw,e]; exact hy.1⟩
  have hc := hh w hz (hy.2 w hw e)
  exact (hm w hc.1).2.trans (hc.2.trans (congrArg L e))

end Levi.CP2
