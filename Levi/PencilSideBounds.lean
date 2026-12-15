import Levi.PencilOmittedFamily
import Levi.PencilSides

/-!
# Boundary traces in arbitrary frames and the uniform lower estimate

The omitted points selected for the ordinary metrics may vary without
continuity. We first transport the prescribed trace to the whole affine
complement. This allows comparison on each side in a fixed bounded
chart, including on fibers near a change of topology.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric
open scoped Classical ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {t p a : ℂ} {f : ℂ → ℂ}

private theorem profile_change (F : Form d) (t a : ℂ) {g : ℂ → ℂ} {w : ℂ}
    (hw : w ≠ a) (hd : DifferentiableAt ℂ g (flipCoord a w))
    (hn : deriv g (flipCoord a w) ≠ 0)
    (hp : F.A ![t,1,w] 2 ≠ 0) (he : f =ᶠ[𝓝 w] g ∘ (flipCoord a)) :
    straightProfile f (fun v => F.A ![t,1,v] 2) w =
      straightProfile g (omittedP F t a) (flipCoord a w) - Real.log ‖flipUnit d a w‖ := by
  rw [omitted_transition F t hw] at hp
  have hu := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hq := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have hj := flipCoord_ne hw
  rw [straightProfile,straightProfile,he.deriv_eq,he.eq_of_nhds,Function.comp_apply,
    deriv_comp w hd (flipCoord_hol hw).differentiableAt,omitted_transition F t hw,
    norm_mul,norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr hn) (norm_ne_zero_iff.mpr hj),
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hq))
      (norm_ne_zero_iff.mpr hj),
    Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hq)]
  ring

namespace SolvedPencil
variable (S : SolvedPencil F M)

private theorem active_eventually (ht : t ∉ badParameters F M)
    {R : ℂ → Prop}
    (h : ∀ i, p ≠ (S t ht).domains.a i →
      ∀ᶠ w in 𝓝 p, (S t ht).active w i → R w) :
    ∀ᶠ w in 𝓝[{v | affinePoint (t,v) ∉ M}] p, R w := by
  have h' (i : Bool) : ∀ᶠ w in 𝓝 p, (S t ht).active w i → R w := by
    by_cases hi : p = (S t ht).domains.a i
    · have hv : Tendsto (fun w => w - p) (𝓝[≠] p) (𝓝[≠] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        refine ⟨?_,?_⟩
        · simpa using ((tendsto_id : Tendsto (fun w : ℂ => w) (𝓝 p) (𝓝 p)).sub_const p).mono_left (nhdsWithin_le_nhds (s := {p}ᶜ))
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact sub_ne_zero.mpr hw
      have hb := (tendsto_inv₀_nhdsWithin_ne_zero.comp hv)
        (Bornology.isBounded_def.mp ((S t ht).domains.bounded i))
      filter_upwards [eventually_nhdsWithin_iff.mp hb] with w hw ha
      exact (hw (show w ≠ p by rw [hi]; exact ha.1)
        (show (w-p)⁻¹ ∈ (S t ht).domains.D i by rw [hi]; exact ha.2)).elim
    exact h i hi
  filter_upwards [self_mem_nhdsWithin,
    (eventually_all.mpr h').filter_mono nhdsWithin_le_nhds] with w hw hall
  obtain ⟨i,hi⟩ := (S t ht).domains.covers w hw
  exact hall i hi

/-- The two side charts give the same trace in any affine straightening. -/
theorem affine_trace (ht : t ∉ badParameters F M) (hm : affinePoint (t,p) ∈ M)
    (hf : AnalyticAt ℂ f p) (hn : deriv f p ≠ 0)
    (he : ∀ᶠ w in 𝓝 p, affinePoint (t,w) ∈ M ↔ (f w).im = 0) :
    Tendsto (fun w => S.U (t,w) - straightProfile f (fun v => F.A ![t,1,v] 2) w)
      (𝓝[{v | affinePoint (t,v) ∉ M}] p) (𝓝 0) := by
  have hp : F.A ![t,1,p] 2 ≠ 0 := fun h => ht (.inr ⟨(t,p),⟨hm,h⟩,rfl⟩)
  intro N hN
  apply S.active_eventually (p := p) ht
  intro i hi
  let D := (S t ht).domains
  let b := D.a i
  let r := flipCoord b p
  let j (s : ℂ) := s⁻¹ + b
  have hr : r ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hi)
  have hj : j r = p := by simp [j,r,flipCoord]
  have hfr : r ∈ frontier (D.D i) := by
    rw [D.exactBoundary,mem_preimage,omittedPoint_inverse t _ hr]
    change affinePoint (t,j r) ∈ M
    rwa [hj]
  have ha : AnalyticAt ℂ j r := (analyticAt_id.inv hr).add analyticAt_const
  have hder : deriv j r ≠ 0 := by
    rw [(((hasDerivAt_id' r).inv hr).add_const b).deriv]
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) (pow_ne_zero _ hr)
  have hg : AnalyticAt ℂ (f ∘ j) r := (show AnalyticAt ℂ f (j r) by rwa [hj]).comp ha
  have hg' : deriv (f ∘ j) r ≠ 0 := by
    rw [deriv_comp r (show DifferentiableAt ℂ f (j r) by rw [hj]; exact hf.differentiableAt)
      ha.differentiableAt,hj]
    exact mul_ne_zero hn hder
  have he' : ∀ᶠ s in 𝓝 r, s ∈ frontier (D.D i) ↔ ((f ∘ j) s).im = 0 := by
    have hj' : Tendsto j (𝓝 r) (𝓝 p) := hj ▸ ha.continuousAt.tendsto
    filter_upwards [hj'.eventually he,continuousAt_id.eventually_ne hr] with s hs hs'
    rw [D.exactBoundary,mem_preimage,omittedPoint_inverse t _ (show s ≠ 0 from hs')]
    exact hs
  have hl := ((S t ht).solved i).trace r hfr _ hg hg' he'
  have hq : Tendsto (flipCoord b) (𝓝 p) (𝓝 r) := (flipCoord_hol hi).continuousAt.tendsto
  filter_upwards [hq.eventually (eventually_nhdsWithin_iff.mp (hl hN)),
    hq.eventually hg.eventually_analyticAt,hq.eventually (hg.deriv.continuousAt.eventually_ne hg'),
    (affine_hol F (p := (t,p)) 2).continuousAt.comp
      (f := fun w => (t,w)) (continuousAt_const.prodMk continuousAt_id) |>.eventually_ne hp]
    with w hw ha' hn' hp' hact
  have hcomp : f =ᶠ[𝓝 w] (f ∘ j) ∘ flipCoord b := by
    exact Eventually.of_forall fun z => by simp [j,flipCoord]
  have hpr := profile_change F t b hact.1 ha'.differentiableAt hn' hp' hcomp
  change S.U (t,w) - straightProfile f (fun v => F.A ![t,1,v] 2) w ∈ N
  have hv : S.U (t,w) = pullSolution d b ((S t ht).H i) w := by
    simp only [U,dif_pos ht]
    exact ((S t ht).germ hact).eq_of_nhds
  rw [hv,pullSolution,hpr,sub_sub_sub_cancel_right]
  exact hw hact.2

/-- Boundary trace after changing the omitted point. -/
theorem local_trace (a : ℂ) (hc : point ![0,0,1] ∉ M)
    (ht : t ∉ badParameters F M) (hm : omittedPoint t a p ∈ M)
    (hf : AnalyticAt ℂ f p) (hn : deriv f p ≠ 0)
    (he : ∀ᶠ s in 𝓝 p, omittedPoint t a s ∈ M ↔ (f s).im = 0) :
    Tendsto (fun s => S.localU a (t,s) - straightProfile f (omittedP F t a) s)
      (𝓝[{s | omittedPoint t a s ∉ M}] p) (𝓝 0) := by
  have hp : p ≠ 0 := fun h => hc (by simpa [omittedPoint,omittedLift,h] using hm)
  let b := p⁻¹+a
  have hb : b ≠ a := by simpa [b] using inv_ne_zero hp
  have hbp : flipCoord a b = p := by simp [b,flipCoord]
  rw [omittedPoint_inverse t a hp] at hm
  have hl : Tendsto (flipCoord a) (𝓝 b) (𝓝 p) := by
    rw [← hbp]
    exact (flipCoord_hol hb).continuousAt.tendsto
  have hg : AnalyticAt ℂ (f ∘ flipCoord a) b :=
    (show AnalyticAt ℂ f (flipCoord a b) by rwa [hbp]).comp (flipCoord_hol hb)
  have hgn : deriv (f ∘ flipCoord a) b ≠ 0 := by
    rw [deriv_comp b (show DifferentiableAt ℂ f (flipCoord a b) by rw [hbp]; exact hf.differentiableAt)
      (flipCoord_hol hb).differentiableAt,hbp]
    exact mul_ne_zero hn (flipCoord_ne hb)
  have hg' : ∀ᶠ w in 𝓝 b, affinePoint (t,w) ∈ M ↔ ((f ∘ flipCoord a) w).im = 0 := by
    filter_upwards [continuousAt_id.eventually_ne hb,hl.eventually he] with w hw hw'
    rwa [← omittedPoint_eq t (show w ≠ a from hw)]
  let j (s : ℂ) := s⁻¹+a
  have hj : Tendsto j (𝓝 p) (𝓝 b) :=
    ((continuousAt_id.inv₀ hp).add_const a)
  have ht' : Tendsto j (𝓝[{s | omittedPoint t a s ∉ M}] p)
      (𝓝[{v | affinePoint (t,v) ∉ M}] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_id.eventually_ne hp).filter_mono nhdsWithin_le_nhds] with s hs hs'
    change omittedPoint t a s ∉ M at hs
    rw [omittedPoint_inverse t a (show s ≠ 0 from hs')] at hs
    exact hs
  have hq : F.A ![t,1,b] 2 ≠ 0 := fun h => ht (.inr ⟨(t,b),⟨hm,h⟩,rfl⟩)
  have hq' : ∀ᶠ w in 𝓝 b, F.A ![t,1,w] 2 ≠ 0 :=
    ((affine_hol F (p := (t,b)) 2).continuousAt.comp
      (f := fun w => (t,w)) (continuousAt_const.prodMk continuousAt_id)).eventually_ne hq
  apply ((S.affine_trace ht hm hg hgn hg').comp ht').congr'
  filter_upwards [(hj.eventually ((continuousAt_id.eventually_ne hb).and
    ((hl.eventually hf.eventually_analyticAt).and ((hl.eventually
      (hf.deriv.continuousAt.eventually_ne hn)).and hq')))).filter_mono nhdsWithin_le_nhds,
    (continuousAt_id.eventually_ne hp).filter_mono nhdsWithin_le_nhds] with s h hs
  obtain ⟨hw,ha,hd,hq⟩ := h
  have heq := profile_change F t a (f := f ∘ flipCoord a) (g := f) (w := j s)
    hw ha.differentiableAt hd hq EventuallyEq.rfl
  change S.U (t,j s) - straightProfile (f ∘ flipCoord a) (fun v => F.A ![t,1,v] 2) (j s) = _
  rw [heq,show flipCoord a (j s) = s by simp [flipCoord,j], localU,
    if_neg (show s ≠ 0 from hs)]
  unfold j
  ring

private theorem H_blowup {D : Set ℂ} {P : ℂ → ℂ} {H : ℂ → ℝ}
    (sol : FiberSolution D P H) (ho : IsOpen D) (hs : StraightBoundary D)
    (ha : AnalyticAt ℂ P p) (hn : P p ≠ 0) (hp : p ∈ frontier D) :
    Tendsto H (𝓝[D] p) atTop := by
  obtain ⟨f,hf,hd,he⟩ := hs p hp
  have ht : Tendsto (fun z => 2 * height (f z)) (𝓝[D] p) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hv : ContinuousAt (fun z => 2 * height (f z)) p :=
        continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hf.continuousAt).abs
      simpa [height,he.self_of_nhds.mp hp] using hv.tendsto.mono_left
        (nhdsWithin_le_nhds (s := D))
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with z hz he'
    exact mul_pos (by norm_num : (0:ℝ) < 2) (abs_pos.mpr fun h =>
      (ho.frontier_eq ▸ he'.mpr h : z ∈ closure D \ D).2 hz)
  have hl : Tendsto (fun z => -logHeight (f z)) (𝓝[D] p) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ht)
  have hg := ((hf.deriv.continuousAt.norm.log (norm_ne_zero_iff.mpr hd)).sub
    (ha.continuousAt.norm.log (norm_ne_zero_iff.mpr hn))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := D))
  apply (hl.atTop_add (hg.add (sol.trace p hp f hf hd he))).congr'
  exact Eventually.of_forall fun z => by simp only [Pi.sub_apply,straightProfile]; ring

theorem affine_blowup (hc : point ![0,0,1] ∉ M) (ht : t ∉ badParameters F M)
    (hm : affinePoint (t,p) ∈ M) :
    Tendsto (fun w => S.U (t,w)) (𝓝[{v | affinePoint (t,v) ∉ M}] p) atTop := by
  intro N hN
  apply S.active_eventually (p := p) ht
  intro i hi
  let D := (S t ht).domains
  let b := D.a i
  let r := flipCoord b p
  have hm' : omittedPoint t b r ∈ M := (omittedPoint_eq t hi).symm ▸ hm
  have hfr : r ∈ frontier (D.D i) := by rw [D.exactBoundary]; exact hm'
  have hdiv := H_blowup ((S t ht).solved i) (D.opened i) ((S t ht).straight i)
    (omittedP_hol _ _ _ _) (omittedP_ne hc ht hm') hfr
  have hq : Tendsto (flipCoord b) (𝓝 p) (𝓝 r) := (flipCoord_hol hi).continuousAt.tendsto
  have hb : ContinuousAt (fun w => -Real.log ‖flipUnit d b w‖) p :=
    (((continuousAt_id.sub_const b).pow (d+2)).norm.log
      (norm_ne_zero_iff.mpr (pow_ne_zero _ (sub_ne_zero.mpr hi)))).neg
  have hv : Tendsto (pullSolution d b ((S t ht).H i)) (𝓝[flipCoord b ⁻¹' D.D i] p) atTop :=
    (hdiv.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hq.mono_left nhdsWithin_le_nhds,self_mem_nhdsWithin⟩)).atTop_add
        (hb.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [eventually_nhdsWithin_iff.mp (hv hN)] with w hw hact
  simp only [U,dif_pos ht]
  rw [((S t ht).germ hact).eq_of_nhds]
  exact hw hact.2

/-- Divergence is valid in any omitted-point chart, independently of
which of the two bounded domains is approached. -/
theorem local_blowup (a : ℂ) (hc : point ![0,0,1] ∉ M) (ht : t ∉ badParameters F M)
    (hm : omittedPoint t a p ∈ M) :
    Tendsto (fun s => S.localU a (t,s)) (𝓝[{v | omittedPoint t a v ∉ M}] p) atTop := by
  have hp : p ≠ 0 := fun h => hc (by simpa [omittedPoint,omittedLift,h] using hm)
  rw [omittedPoint_inverse t a hp] at hm
  let j (s : ℂ) := s⁻¹+a
  have hj : ContinuousAt j p := (continuousAt_id.inv₀ hp).add_const a
  have ht' : Tendsto j (𝓝[{s | omittedPoint t a s ∉ M}] p)
      (𝓝[{v | affinePoint (t,v) ∉ M}] (j p)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hj.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (continuousAt_id.eventually_ne hp).filter_mono nhdsWithin_le_nhds] with s hs hs'
    change omittedPoint t a s ∉ M at hs
    rw [omittedPoint_inverse t a (show s ≠ 0 from hs')] at hs
    exact hs
  have hu : ContinuousAt (fun z => Real.log ‖flipUnit d a (j z)‖) p :=
    (((hj.sub_const a).pow (d+2)).norm.log (by simp [j,hp]))
  apply (((S.affine_blowup hc ht hm).comp ht').atTop_add
    (hu.tendsto.mono_left nhdsWithin_le_nhds)).congr'
  filter_upwards [(continuousAt_id.eventually_ne hp).filter_mono nhdsWithin_le_nhds] with s hs
  exact (if_neg (show s ≠ 0 from hs)).symm


theorem smooth {w : ℂ} (ht : t ∉ badParameters F M) (hm : affinePoint (t,w) ∉ M) :
    ContDiffAt ℝ ∞ (fun x => S.U (t,x)) w := by
  obtain ⟨i,hi⟩ := (S t ht).domains.covers w hm
  let b := (S t ht).domains.a i
  have hh : ContDiffAt ℝ ∞ ((S t ht).H i ∘ flipCoord b) w :=
    (((S t ht).solved i).smooth _ hi.2).comp w ((flipCoord_hol hi.1).contDiffAt.restrict_scalars ℝ)
  have hn : flipUnit d b w ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hi.1)
  have hu : AnalyticAt ℂ (flipUnit d b) w := (analyticAt_id.sub analyticAt_const).pow _
  have hl : ContDiffAt ℝ ∞ (fun z => Real.log ‖flipUnit d b z‖) w :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  apply (hh.sub hl).congr_of_eventuallyEq
  simp only [U,dif_pos ht]
  exact (S t ht).germ hi

end SolvedPencil
end Levi.ConePencil
