import Levi.PencilBranches
import Levi.PencilSwitch

/-!
# The coefficient in the exceptional chart

Starting with the two reduced metric functions near the distinguished
fiber, construct the finite remainder in (13). The chart changes and
the sum over the actual divisor determine the relation between the two
expressions for the one-form, including the sign under inversion.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ}

/-- Reduced logarithms in the regular center frame and in the affine
chart on the distinguished line. On their overlaps the logarithms
represent the same metric as U in the other pencil chart. -/
structure Distinguished (F : Form d) (U : ℂ × ℂ → ℝ) where
  H : ℂ × ℂ → ℝ
  V : ℂ × ℂ → ℝ
  center : ContDiffAt ℝ 1 H 0
  smooth : ∀ w, (finiteFamily F V).p 0 w = 0 → ContDiffAt ℝ 1 V (0,w)
  nearCenter : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 → pencilP F.A p = 0 →
    SwitchMetric d (centerFamily F H).U U p centerW
  nearFinite : ∀ w, (finiteFamily F V).p 0 w = 0 → ∀ᶠ p in 𝓝 ((0,w) : ℂ × ℂ),
    p.1 ≠ 0 → (finiteFamily F V).P p = 0 → SwitchMetric d V U p finiteW

namespace Distinguished
variable (D : Distinguished F U)

variable (hsimple : ∀ w, (finiteFamily F D.V).p 0 w = 0 →
  deriv ((finiteFamily F D.V).p 0) w ≠ 0)
include hsimple in
private theorem derivative {w : ℂ} (h : (finiteFamily F D.V).p 0 w = 0) :
    fderiv ℂ (finiteFamily F D.V).P (0,w) (0,1) ≠ 0 := by
  have hp : AnalyticAt ℂ (finiteFamily F D.V).P (0,w) := finite_hol F _ 2
  have ha := hp.differentiableAt.hasFDerivAt.comp_hasDerivAt w
    ((hasDerivAt_const w (0 : ℂ)).prodMk (hasDerivAt_id' w))
  exact ha.deriv ▸ hsimple w h

include hsimple in
private theorem ordinary {w : ℂ} (h : (finiteFamily F D.V).p 0 w = 0) :
    ∃ s : ℂ → ℂ, s 0 = w ∧ ContinuousAt s 0 ∧
      ContinuousAt ((finiteFamily F D.V).root s).B 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → ChartTransition (finiteFamily F D.V) (affineFamily F U)
        (t,s t) (fun x => x⁻¹) finiteW (switchUnit d) := by
  let G := finiteFamily F D.V
  have hp : AnalyticAt ℂ G.P (0,w) := finite_hol F _ 2
  have hq : AnalyticAt ℂ G.Q (0,w) := finite_hol F _ 1
  have hv : ContDiffAt ℝ 1 G.U (0,w) := D.smooth w h
  have hn := D.derivative hsimple h
  obtain ⟨s,hs,h₀,hr,_⟩ := root_germ hp h hn
  have ht : Tendsto (fun t => (t,s t)) (𝓝 0) (𝓝 (0,w)) := by
    simpa [h₀] using (continuousAt_id.prodMk hs.continuousAt).tendsto
  refine ⟨s,h₀,hs.continuousAt,?_,?_⟩
  · have hc := frame_continuous (G := G) hp hq hv hn
    have he : (G.root s).B =ᶠ[𝓝 0] fun t => frameCoeff G.P G.Q G.U (t,s t) := by
      filter_upwards [ht.eventually hp.eventually_analyticAt,ht.eventually hq.eventually_analyticAt,
        ht.eventually (hv.eventually (by simp))] with t h₁ h₂ h₃
      exact moving_frame (p := (t,s t)) (F := G) rfl h₁.differentiableAt h₂.differentiableAt
        (h₃.differentiableAt le_rfl)
    rw [show (finiteFamily F D.V).root s = G.root s from rfl,continuousAt_congr he]
    exact (show ContinuousAt (fun p => frameCoeff G.P G.Q G.U p) (0,s 0) by rw [h₀]; exact hc).comp (f := fun t => (t,s t))
      (continuousAt_id.prodMk hs.continuousAt)
  · filter_upwards [ht.eventually (D.nearFinite w h),hr] with t ht' he
    exact fun ht₀ => finite_switch ht₀ he.1 he.2 (ht' ht₀ he.1)

private theorem separate {ι : Type*} [Finite ι] (s : ι → ℂ → ℂ)
    (hc : ∀ i, ContinuousAt (s i) 0) (hi : Function.Injective (fun i => s i 0)) :
    ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 →
      Function.Injective (fun a : Option ι =>
        a.elim (centerW p) (fun i => finiteW (p.1,s i p.1))) := by
  have hne : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), ∀ i, p.2 * s i p.1 ≠ 1 := by
    apply eventually_all.mpr
    intro i
    exact (continuousAt_snd.mul ((hc i).comp (f := Prod.fst) (x := (0:ℂ × ℂ)) continuousAt_fst)).eventually_ne
      (by simp)
  have hi' := eventually_injective_at (a := fun t i => s i t) hc hi
  filter_upwards [hne, (continuous_fst.tendsto (0 : ℂ × ℂ)).eventually hi'] with p hp hi₁
  intro hz hu
  have he (i : ι) : centerW p ≠ finiteW (p.1,s i p.1) := by
    intro he
    have h₁ : p.2⁻¹ = s i p.1 := (div_left_inj' hz).mp he
    exact hp i (by rw [← h₁,mul_inv_cancel₀ hu])
  intro i j hij
  cases i <;> cases j
  · rfl
  · exact False.elim (he _ hij)
  · exact False.elim (he _ hij.symm)
  · exact congrArg some (hi₁ ((div_left_inj' hz).mp hij))

include hsimple in
/-- An enumeration is only needed at t = 0. In particular the C¹
metrics at this fiber need no assumed trace for the other summands. -/
theorem data_of_roots (hF : AtCenter F) (a : Finset ℂ) (hd : a.card + 1 = d)
    (ha : ∀ w ∈ a, (finiteFamily F D.V).p 0 w = 0) :
    Nonempty (CenterData F (baseSum (affineFamily F U))) := by
  classical
  choose s hs hc hb he using (fun i : ↥a => D.ordinary hsimple (ha i.1 i.2))
  have hi : Function.Injective (fun i => s i 0) :=
    fun i j hij => Subtype.ext ((hs i).symm.trans (hij.trans (hs j)))
  let R (t : ℂ) := ∑ i, ((finiteFamily F D.V).root (s i)).B t
  have hR : ContinuousAt R 0 := tendsto_finset_sum _ fun i _ => (hb i).tendsto
  refine ⟨⟨hF.tangent,hF.regular,hF.simple,D.H,D.center,R,hR,?_⟩⟩
  have he' := eventually_all.mpr he
  filter_upwards [hF.simple_pencil,D.nearCenter,separate s hc hi,
    (continuous_fst.tendsto (0 : ℂ × ℂ)).eventually he'] with p h₀ h₁ h₂ h₃
  intro ht hu hp
  have hct := center_switch (F := F) (H := D.H) ht hu hp (h₀ hu hp) (h₁ ht hu hp)
  let b : Option ↥a → ℂ := fun o => o.elim (centerW p) (fun i => finiteW (p.1,s i p.1))
  have hcard : Fintype.card (Option ↥a) = d := by rw [Fintype.card_option,Fintype.card_coe,hd]
  have hz (j : Option ↥a) : (affineFamily F U).p p.1⁻¹ (b j) = 0 := by
    cases j with
    | none => exact hct.target_root
    | some i => exact (h₃ i ht).target_root
  have hsum := hF.sum_eq U _ b hcard (h₂ ht hu) hz
  rw [Fintype.sum_option] at hsum
  have hcent := hct.center (switchUnit_vertical d p) (s := fun _ => centerW p) rfl
  rw [hcent,invertForm,invertForm,hsum,neg_add,add_div]
  congr 1
  unfold R
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi' := (h₃ i ht).moving (switchUnit_vertical d _)
    (s := s i) (t := fun _ => b (some i)) rfl rfl
  rw [hi', (hasDerivAt_inv ht).deriv]
  unfold contribution
  simp only [div_eq_mul_inv,neg_mul,mul_neg,mul_comm]

end Distinguished
end Levi.ConePencil
