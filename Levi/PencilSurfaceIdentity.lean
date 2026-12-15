import Levi.PencilAnalyticBoxes
import Levi.ReducedExtension

/-!
# Uniqueness on a real bidisc and isolated zeros

On a complexified two-dimensional real surface the two components
of the projective form are proportional to a pair with a nonzero
component. The relation holds on the whole germ by two applications
of the identity theorem. A common zero would therefore accumulate.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox Filter Topology Set Metric

theorem real_bidisc_identity {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hr : ∀ᶠ t : ℝ × ℝ in 𝓝 0, g (t.1,t.2) = 0) :
    ∀ᶠ a in 𝓝 (0:ℂ × ℂ), g a = 0 := by
  have hh : ∀ᶠ q : ℂ × ℂ in 𝓝 0, q.1.im = 0 → q.2.im = 0 → g q = 0 := by
    have ht : Tendsto (fun q : ℂ × ℂ => (q.1.re,q.2.re)) (𝓝 0) (𝓝 0) :=
      (Complex.continuous_re.comp continuous_fst |>.prodMk
        (Complex.continuous_re.comp continuous_snd)).tendsto _
    filter_upwards [ht.eventually hr] with q hq h₁ h₂
    have h (z : ℂ) (hz : z.im = 0) : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hz]
    change g (q.1.re,q.2.re) = 0 at hq
    rw [h q.1 h₁,h q.2 h₂] at hq
    assumption
  apply extend_transverse hg
  obtain ⟨r,hr',hs⟩ := Metric.eventually_nhds_iff_ball.mp (hg.eventually_analyticAt.and hh)
  filter_upwards [ball_mem_nhds (0:ℂ × ℂ) hr'] with a ha ha'
  have hn (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : (a.1,z) ∈ ball (0:ℂ × ℂ) r := by
    rw [mem_ball,Prod.dist_eq]
    rw [mem_ball,Prod.dist_eq] at ha
    exact max_lt (max_lt_iff.mp ha).1 hz
  have h : AnalyticOnNhd ℂ (fun z => g (a.1,z)) (ball (0:ℂ) r) :=
    fun z hz => (hs _ (hn z hz)).1.comp (f := fun w => (a.1,w))
      (analyticAt_const.prod analyticAt_id)
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [← Complex.ofReal_zero]
    apply Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin
    exact fun _ hx he => hx (Complex.ofReal_injective he)
  have hf : ∃ᶠ z in 𝓝[≠] (0:ℂ), g (a.1,z) = 0 := by
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [ht.eventually
      (eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds (0:ℂ) hr'))] with z hz
    exact (hs _ (hn _ hz)).2 ha' rfl
  apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected (mem_ball_self hr') hf
  rw [mem_ball,Prod.dist_eq] at ha
  exact (max_lt_iff.mp ha).2

private theorem vanishing_pair {a b u v : ℂ × ℂ → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) (hn : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (h : ∀ᶠ t : ℝ × ℝ in 𝓝 0, a (t.1,t.2) * v (t.1,t.2) = b (t.1,t.2) * u (t.1,t.2))
    (hz : a 0 = 0 ∧ b 0 = 0) :
    ∃ᶠ w : ℂ × ℂ in 𝓝 0, w ≠ 0 ∧ a w = 0 ∧ b w = 0 := by
  have hh := real_bidisc_identity ((ha.mul hv).sub (hb.mul hu))
    (h.mono fun _ ht => sub_eq_zero.mpr ht)
  rcases hn with hn|hn
  · obtain h₀ := scalar_zero_accumulates (ha.eventually_analyticAt.mono
      fun _ hx => hx.differentiableAt) hz.1
    apply (h₀.and_eventually (hh.and (hu.continuousAt.eventually_ne hn))).mono
    rintro w ⟨⟨hne,hz⟩,he,hu'⟩
    have ht : a w * v w = b w * u w := sub_eq_zero.mp he
    rw [hz,zero_mul] at ht
    exact ⟨hne,hz,(mul_eq_zero.mp ht.symm).resolve_right hu'⟩
  · obtain h₀ := scalar_zero_accumulates (hb.eventually_analyticAt.mono
      fun _ hx => hx.differentiableAt) hz.2
    apply (h₀.and_eventually (hh.and (hv.continuousAt.eventually_ne hn))).mono
    rintro w ⟨⟨hne,hz⟩,he,hv'⟩
    have ht : a w * v w = b w * u w := sub_eq_zero.mp he
    rw [hz,zero_mul] at ht
    exact ⟨hne,(mul_eq_zero.mp ht).resolve_right hv',hz⟩

variable {d : ℕ} {F : Form d} {I : Type*} {B : Boxes P I} {i : Fin 3}

theorem regular_from_surface (hB : Presents F B) (hred : F.Reduced)
    {L : ℂ × ℂ → ℂ × ℂ} (hl : AnalyticAt ℂ L 0)
    (hi : ∀ᶠ w in 𝓝 (0:ℂ × ℂ), L w = L 0 → w = 0)
    {u v : ℂ × ℂ → ℂ} (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (hn : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (he : ∀ᶠ t : ℝ × ℝ in 𝓝 0,
      F.A (rep i (L (t.1,t.2))) (i+1) * v (t.1,t.2) =
        F.A (rep i (L (t.1,t.2))) (i+2) * u (t.1,t.2)) :
    B.atlas.regular ((chart i).symm (L 0)) := by
  apply (hB.regular _ (rep_ne i _)).mpr
  intro h
  have h₀ (k : Fin 3) : AnalyticAt ℂ (fun q => F.A (rep i (L q)) k) 0 :=
    (F.analytic k _).comp ((rep_analytic i _).comp hl)
  have hh := vanishing_pair (h₀ (i+1)) (h₀ (i+2)) hu hv hn he (by simp [h])
  have hf := ((hB.finite_singular hred).image (chart i)).diff (t := {L 0})
  have hout : ((chart i '' B.atlas.singular) \ {L 0})ᶜ ∈ 𝓝 (L 0) :=
    hf.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨q,⟨hne,ha,hb⟩,hi',ho⟩ := (hh.and_eventually
    (hi.and (hl.continuousAt.eventually (eventually_mem_set.mpr hout)))).exists
  apply ho
  refine ⟨⟨(chart i).symm (L q),?_,(chart i).right_inv (mem_univ _)⟩,fun h => hne (hi' h)⟩
  intro hr
  exact (hB.regular _ (rep_ne i _)).mp hr
    (Form.affinePair_zero_iff.mp (Prod.ext ha hb))

end Levi.ConePencil
