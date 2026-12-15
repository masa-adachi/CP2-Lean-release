import Levi.PencilMotionVariation
import Levi.PencilParameter

/-!
# Chain rule for moving difference quotients

Freeze the parameter of the potential at the new value and vary only
the spatial coordinate and the metric correction. The mean value
theorem on the segment supplies a limit from the spatial gradient,
before differentiability in the parameter has been established.
-/

noncomputable section
namespace Levi.ConePencil.CollarMotion
open Filter Topology Set Metric
open scoped ContDiff

variable {z w : ℂ}

private abbrev Input := (ℂ × ℝ) × ℂ

private def shift (e : ℂ) (q : Input) := q.1.1 + q.1.2 • e

private def segment (e : ℂ) (q : Input) (s : ℝ) : ℂ × ℂ :=
  (q.1.1 + s • (q.1.2 • e),q.2)

private theorem segment_eventually (e : ℂ) {P : ℂ × ℂ × ℂ → Prop}
    (hp : ∀ᶠ x in 𝓝 (z,z,w), P x) :
    ∀ᶠ q in paramFilter z ×ˢ 𝓝 w, ∀ s ∈ Icc (0:ℝ) 1, P (shift e q,segment e q s) := by
  have hq : paramFilter z ×ˢ 𝓝 w ≤ 𝓝 ((z, (0:ℝ)),w) := by
    rw [nhds_prod_eq,nhds_prod_eq]
    exact prod_mono (prod_mono le_rfl nhdsWithin_le_nhds) le_rfl
  apply Eventually.filter_mono hq
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro s _
  let g (x : Input × ℝ) := (shift e x.1,segment e x.1 x.2)
  have hg : Continuous g := by unfold g segment shift; fun_prop
  have he : g (((z,0),w),s) = (z,z,w) := by simp [g,segment,shift]
  exact (show Tendsto g (𝓝 (((z,0),w),s)) (𝓝 (z,z,w)) from he ▸ hg.continuousAt.tendsto).eventually hp

private theorem along_segment (e : ℂ) {F : ℂ → ℂ × ℂ → ℝ}
    {L : ℂ × ℂ × ℂ → (ℂ × ℂ →L[ℝ] ℝ)}
    (hd : ∀ᶠ x in 𝓝 (z,z,w), HasFDerivAt (F x.1) (L x) x.2)
    (hc : ContinuousAt L (z,z,w)) :
    Tendsto (fun q : Input => q.1.2⁻¹ * (F (shift e q) (shift e q,q.2) -
      F (shift e q) (q.1.1,q.2))) (paramFilter z ×ˢ 𝓝 w) (𝓝 (L (z,z,w) (e,0))) := by
  intro N hN
  have he : ∀ᶠ x in 𝓝 (z,z,w), L x (e,0) ∈ N :=
    ((ContinuousLinearMap.apply ℝ ℝ ((e,0) : ℂ × ℂ)).continuous.continuousAt.comp hc).preimage_mem_nhds hN
  have hn : Tendsto (fun q : Input => q.1.2) (paramFilter z ×ˢ 𝓝 w) (𝓝[≠] (0:ℝ)) :=
    tendsto_snd.comp tendsto_fst
  rw [Filter.mem_map']
  filter_upwards [segment_eventually e (hd.and he),hn.eventually self_mem_nhdsWithin] with q hq hne
  let f (s : ℝ) := F (shift e q) (segment e q s)
  let d (s : ℝ) := q.1.2 * L (shift e q,segment e q s) (e,0)
  have hd' (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivAt f (d s) s := by
    have hS : HasDerivAt (segment e q) (q.1.2 • ((e,0) : ℂ × ℂ)) s := by
      simpa only [segment,one_smul,Prod.smul_mk,smul_zero] using
        ((((hasDerivAt_id' s).smul_const (q.1.2 • e)).const_add q.1.1).prodMk
          (hasDerivAt_const s q.2))
    simpa only [f,d,Function.comp_def,map_smul,smul_eq_mul] using
      (hq s hs).1.comp_hasDerivAt s hS
  obtain ⟨s,hs,heq⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun s hs => (hd' s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd' s (Ioo_subset_Icc_self hs))
  change q.1.2 ≠ 0 at hne
  have h₁ : q.1.2⁻¹ * (F (shift e q) (shift e q,q.2) - F (shift e q) (q.1.1,q.2)) =
      L (shift e q,segment e q s) (e,0) := by
    have he' : q.1.2 * L (shift e q,segment e q s) (e,0) =
        F (shift e q) (shift e q,q.2) - F (shift e q) (q.1.1,q.2) := by
      simpa only [d,f,segment,shift,one_smul,zero_smul,add_zero,sub_zero,div_one] using heq
    rw [← he',inv_mul_cancel_left₀ hne]
  exact h₁.symm ▸ (hq s (Ioo_subset_Icc_self hs)).2


variable {B : Set ℂ} {G : MetricFamily} {V : Set (ℂ × ℂ)} (A : CollarMotion G V z B)

/-- The difference between the transported and fixed-coordinate
quotients has a joint limit determined only by the spatial derivative. -/
theorem quotient_error (U : ℂ → ℂ → ℝ) (e : ℂ) (hw : w ∈ A.W)
    (hp : AnalyticAt ℂ G.P (z,w))
    (hu : ∀ᶠ q in 𝓝 (z,w), ContDiffAt ℝ ∞ (U q.1) q.2)
    (hgrad : ContinuousAt (MovingLimits.spatial U) (z,w)) :
    ∃ b : ℝ, Tendsto (fun q : (ℂ × ℝ) × ℂ =>
      fiberQuot (fun t x => U t (A.T (t,x)) + A.correction (t,x)) e q.1 q.2 -
        fiberQuot U e q.1 (A.T (q.1.1,q.2))) (paramFilter z ×ˢ 𝓝 w) (𝓝 b) := by
  let F (t : ℂ) (p : ℂ × ℂ) := U t (A.T p) + A.correction p
  let g (x : ℂ × ℂ × ℂ) := (x.1,A.T x.2)
  let L (x : ℂ × ℂ × ℂ) :=
    (MovingLimits.spatial U (g x)).comp (fderiv ℝ A.T x.2) + fderiv ℝ A.correction x.2
  have ht : ContDiffAt ℝ 1 A.T (z,w) :=
    (A.hol z (mem_ball_self A.pos) w hw).contDiffAt.restrict_scalars ℝ
  have hc : ContDiffAt ℝ 1 A.correction (z,w) :=
    (A.correction_smooth hw hp).of_le (by simp)
  have hs : Tendsto Prod.snd (𝓝 (z,z,w)) (𝓝 (z,w)) := continuousAt_snd.tendsto
  have hg : Tendsto g (𝓝 (z,z,w)) (𝓝 (z,w)) := by
    simpa only [g,Function.comp_apply,A.initial w hw] using
      ((show ContinuousAt Prod.fst (z,z,w) from continuousAt_fst).prodMk (ht.continuousAt.comp
        (f := Prod.snd) continuousAt_snd)).tendsto
  have hd : ∀ᶠ x in 𝓝 (z,z,w), HasFDerivAt (F x.1) (L x) x.2 := by
    filter_upwards [hg.eventually hu,hs.eventually (ht.eventually (by simp)),
      hs.eventually (hc.eventually (by simp))] with x hv ht' hc'
    exact (((hv.differentiableAt (by simp)).hasFDerivAt.comp x.2
      (ht'.differentiableAt le_rfl).hasFDerivAt)).add (hc'.differentiableAt le_rfl).hasFDerivAt
  have hL : ContinuousAt L (z,z,w) := by
    have h₁ : ContinuousAt (MovingLimits.spatial U ∘ g) (z,z,w) := by
      apply hgrad.tendsto.comp hg |>.mono_right
      simp only [Function.comp_apply,g,A.initial w hw]
      exact le_rfl
    have h₂ : ContinuousAt (fun x : ℂ × ℂ × ℂ => fderiv ℝ A.T x.2) (z,z,w) :=
      (ht.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := Prod.snd) continuousAt_snd
    have h₃ : ContinuousAt (fun x : ℂ × ℂ × ℂ => fderiv ℝ A.correction x.2) (z,z,w) :=
      (hc.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := Prod.snd) continuousAt_snd
    have h₄ : Continuous (fun p : (ℂ →L[ℝ] ℝ) × (ℂ × ℂ →L[ℝ] ℂ) => p.1.comp p.2) :=
      continuous_fst.clm_comp continuous_snd
    exact (h₄.continuousAt.comp (h₁.prodMk h₂)).add h₃
  refine ⟨_,(along_segment e hd hL).congr' (Eventually.of_forall fun q => ?_)⟩
  simp only [F,shift,fiberQuot,paramQuot]
  ring

end Levi.ConePencil.CollarMotion
