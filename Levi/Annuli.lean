import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Infinite transverse area from the twice-punctured plane comparison

This variant of Lemma 4.1 avoids a nullity argument on the deleted set.
At each scale supplied by two deleted points, maximize the radius of a
complementary disk subject to a constraint on its centre. If its radius
is very small, the maximality forces the presence of two other deleted
points whose separation is comparable to that radius. On a concentric
disk of half the radius the normalized variable stays in a fixed compact
subset of ℂ minus 0 and 1. The comparison then gives a uniform lower
bound on the area of arbitrarily small disks, contradicting absolute
continuity of the integral.

The input from uniformization is isolated as a comparison inequality.
-/

noncomputable section
namespace Levi.Transverse
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

variable {V T : Set ℂ} {p : ℂ}

private theorem largest_hole {D : Set ℂ} (ho : IsOpen D)
    (hp : p ∈ Dᶜ) (ha : p ∈ closure D) {d : ℝ} (hd : 0 < d) :
    ∃ x : ℂ, 0 < infDist x Dᶜ ∧ infDist x Dᶜ ≤ d ∧
      dist x p ≤ d + 4 * infDist x Dᶜ ∧
      ∀ y : ℂ, infDist y Dᶜ ≤ d → dist y p ≤ d + 4 * infDist y Dᶜ →
        infDist y Dᶜ ≤ infDist x Dᶜ := by
  let A := {x : ℂ | infDist x Dᶜ ≤ d ∧ dist x p ≤ d + 4 * infDist x Dᶜ}
  have hf := continuous_infDist_pt Dᶜ
  have hA : IsClosed A :=
    (isClosed_le hf continuous_const).inter
      (isClosed_le (continuous_id.dist continuous_const)
        (continuous_const.add (continuous_const.mul hf)))
  have hc : IsCompact A := by
    apply (isCompact_closedBall p (5*d)).of_isClosed_subset hA
    intro x hx
    exact mem_closedBall.mpr (by linarith only [hx.1,hx.2])
  obtain ⟨z,hz,hz'⟩ := Metric.mem_closure_iff.mp ha d hd
  rw [dist_comm] at hz'
  have hpos : 0 < infDist z Dᶜ :=
    (ho.isClosed_compl.not_mem_iff_infDist_pos ⟨p,hp⟩).mp (not_not.mpr hz)
  have hzA : z ∈ A := ⟨(infDist_le_dist_of_mem hp).trans hz'.le,by linarith⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨z,hzA⟩ hf.continuousOn
  exact ⟨x,hpos.trans_le (hm hzA),hx.1,hx.2,fun _ h₁ h₂ => hm ⟨h₁,h₂⟩⟩

/-- Two comparable punctures are visible from a disk inside any prescribed
neighbourhood, even if the deleted set has positive measure. -/
theorem two_puncture_ball (ho : IsOpen (V \ T)) (hp : p ∈ T)
    (hdel : p ∈ closure (T \ {p})) (ha : p ∈ closure (V \ T))
    {W : Set ℂ} (hW : W ∈ 𝓝 p) (hV : V ∈ 𝓝 p) :
    ∃ (x : ℂ) (r : ℝ) (a b : ℂ), 0 < r ∧ a ∈ T ∧ b ∈ T ∧
      r ≤ dist b a ∧ dist b a ≤ 8*r ∧ dist x a ≤ 20*r ∧
      r ≤ dist x a ∧ r ≤ dist x b ∧ ball x (r/2) ⊆ (V \ T) ∩ W := by
  let D := V \ T
  have hp' : p ∈ Dᶜ := fun h => h.2 hp
  obtain ⟨ε,hε,hU⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hW)
  obtain ⟨q,⟨hq,hne⟩,hq'⟩ := Metric.mem_closure_iff.mp hdel (ε/16) (by positivity)
  let d := dist q p
  have hd : 0 < d := dist_pos.mpr (show q ≠ p from hne)
  have hsmall : d < ε / 16 := by rwa [show d = dist q p from rfl, dist_comm]
  obtain ⟨x,hx,hr,hxp,hmax⟩ := largest_hole ho hp' ha hd
  let r := infDist x Dᶜ
  change 0 < r at hx
  change r ≤ d at hr
  change dist x p ≤ d + 4*r at hxp
  have hnear (y : ℂ) (hy : dist y x ≤ 6*r) : y ∈ V ∩ W :=
    hU (mem_ball.mpr (by linarith only [dist_triangle y x p,hy,hxp,hr,hsmall,hε]))
  have hsub : ball x (r/2) ⊆ D ∩ W := by
    intro z hz
    exact ⟨ball_infDist_compl_subset (ball_subset_ball (half_le_self hx.le) hz),
      (hnear z (by linarith only [mem_ball.mp hz,hx])).2⟩
  have hTd (y : ℂ) (hy : y ∈ T) : r ≤ dist x y :=
    infDist_le_dist_of_mem (show y ∈ Dᶜ from fun he => he.2 hy)
  by_cases hlarge : d ≤ 8*r
  · exact ⟨x,r,p,q,hx,hp,hq,hr,hlarge,by linarith,hTd p hp,hTd q hq,hsub⟩
  let y := x + ((4*r : ℝ) : ℂ)
  have hy : dist y x = 4*r := by
    rw [dist_eq_norm,show y = x + ((4*r : ℝ) : ℂ) from rfl,add_sub_cancel_left,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  obtain ⟨a,ha',hxa⟩ := ho.isClosed_compl.exists_infDist_eq_dist ⟨p,hp'⟩ x
  change r = dist x a at hxa
  have hys : infDist y Dᶜ ≤ d :=
    (infDist_le_dist_of_mem ha').trans (by linarith only [dist_triangle y x a,hy,hxa,hlarge,hx])
  have hys' : infDist y Dᶜ < 2*r := by
    by_contra! hh
    have hbound := hmax y hys (by linarith only [dist_triangle y x p,hy,hxp,hh])
    change infDist y Dᶜ ≤ r at hbound
    linarith
  obtain ⟨b,hb',hyb⟩ := ho.isClosed_compl.exists_infDist_eq_dist ⟨p,hp'⟩ y
  have hbx : dist b x < 6*r := by
    rw [dist_comm y b] at hyb
    linarith only [dist_triangle b y x, hyb, hy, hys']
  have haT : a ∈ T := by
    by_contra h
    exact ha' ⟨(hnear a (by rw [dist_comm]; linarith)).1,h⟩
  have hbT : b ∈ T := by
    by_contra h
    exact hb' ⟨(hnear b hbx.le).1,h⟩
  have hax := hxa.trans (dist_comm x a)
  refine ⟨x,r,a,b,hx,haT,hbT,?_,?_,by linarith,hTd a haT,hTd b hbT,hsub⟩
  · linarith only [dist_triangle y b x,dist_triangle b a x,hax,hyb,hy,hys']
  · linarith only [dist_triangle b x a,hxa,hbx,hx]

private def modelCompact : Set ℂ :=
  closedBall (0 : ℂ) 21 ∩ {z : ℂ | 1/16 ≤ ‖z‖ ∧ 1/16 ≤ ‖z-1‖}

private theorem positive_model_min {μ : ℂ → ℝ}
    (hc : ContinuousOn μ ({0,1} : Set ℂ)ᶜ) (hp : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → 0 < μ z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ modelCompact, c ≤ μ z := by
  have hk : IsCompact modelCompact :=
    (isCompact_closedBall _ _).inter_right ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  have hn : modelCompact.Nonempty := by
    refine ⟨2,?_⟩
    norm_num [modelCompact,mem_closedBall,dist_zero_right,show (2:ℂ) - 1 = 1 by norm_num]
  have hsub : modelCompact ⊆ ({0,1} : Set ℂ)ᶜ := by
    rintro z ⟨_,h₁,h₂⟩ (rfl|h)
    · norm_num at h₁
    · change z = 1 at h
      rw [h] at h₂
      norm_num at h₂
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hn (hc.mono hsub)
  exact ⟨μ z,hp z (fun e => hsub hz (Or.inl e)) (fun e => hsub hz (Or.inr e)),fun _ h => hmin h⟩

private theorem normalized_mem {x a b z : ℂ} {r : ℝ} (hr : 0 < r)
    (h₁ : r ≤ dist b a) (h₂ : dist b a ≤ 8*r) (hx : dist x a ≤ 20*r)
    (ha : r ≤ dist x a) (hb : r ≤ dist x b) (hz : z ∈ ball x (r/2)) :
    (z-a)/(b-a) ∈ modelCompact := by
  have hba : 0 < ‖b-a‖ := by rw [← dist_eq_norm]; exact hr.trans_le h₁
  have hza := mem_ball.mp hz
  have hxz := hza
  rw [dist_comm] at hxz
  have he : (z-a)/(b-a) - 1 = (z-b)/(b-a) := by
    rw [div_sub_one (norm_pos_iff.mp hba)]
    congr 1
    abel
  refine ⟨?_,?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_div,div_le_iff₀ hba,← dist_eq_norm,← dist_eq_norm]
    linarith only [hza,dist_triangle z x a,hx,h₁,hr]
  · rw [norm_div,le_div_iff₀ hba,← dist_eq_norm,← dist_eq_norm]
    linarith only [hxz,dist_triangle x z a,ha,h₂]
  · rw [he,norm_div,le_div_iff₀ hba,← dist_eq_norm,← dist_eq_norm]
    linarith only [hxz,dist_triangle x z b,hb,h₂]

/-- Lemma 4.1, under comparison with the twice-punctured plane. No area,
nullity or differentiability assumptions are imposed on the deleted set. -/
theorem infinite_area_of_two_punctures (ho : IsOpen (V \ T)) (hp : p ∈ T)
    (hdel : p ∈ closure (T \ {p})) (ha : p ∈ closure (V \ T)) (hV : V ∈ 𝓝 p)
    {μ ρ : ℂ → ℝ} (hc : ContinuousOn μ ({0,1} : Set ℂ)ᶜ)
    (hpos : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → 0 < μ z)
    (hcomp : ∀ a ∈ T, ∀ b ∈ T, b ≠ a → ∀ z ∈ V \ T, μ ((z-a)/(b-a)) / ‖b-a‖ ≤ ρ z) :
    (∫⁻ z in V \ T, ENNReal.ofReal (ρ z ^ 2) ∂volume) = ∞ := by
  obtain ⟨c,hc',hμ⟩ := positive_model_min hc hpos
  let e := ENNReal.ofReal ((c/16)^2) * volume (ball (0:ℂ) 1)
  have he : 0 < e := ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by positivity),
    Metric.measure_ball_pos volume _ one_pos⟩
  classical
  by_contra hfinite
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_setLIntegral_lt_of_measure_lt hfinite he.ne'
  have hnull : volume ({p} : Set ℂ) < δ := by simpa using hδ
  obtain ⟨W,hpW,hoW,hW⟩ := Set.exists_isOpen_lt_of_lt _ _ hnull
  obtain ⟨x,r,a,b,hr,hTa,hTb,h₁,h₂,hx,ha',hb',hsub⟩ :=
    two_puncture_ball ho hp hdel ha (hoW.mem_nhds (hpW (mem_singleton p))) hV
  have hdist : 0 < dist b a := hr.trans_le h₁
  have hlt : (volume.restrict (V \ T)) (ball x (r/2)) < δ :=
    ((Measure.restrict_le_self _).trans (measure_mono (hsub.trans inter_subset_right))).trans_lt hW
  have hlow := hsmall _ hlt
  rw [Measure.restrict_restrict_of_subset (hsub.trans inter_subset_left)] at hlow
  apply not_le_of_gt hlow
  calc
    e = ∫⁻ _ in ball x (r/2), ENNReal.ofReal ((c/(8*r))^2) ∂volume := by
      rw [setLIntegral_const,volume.addHaar_ball_of_pos _ (half_pos hr),
        Complex.finrank_real_complex,← mul_assoc,← ENNReal.ofReal_mul (sq_nonneg _)]
      have hh : (c / (8*r)) ^ 2 * (r / 2) ^ 2 = (c / 16) ^ 2 := by
        field_simp
        ring
      rw [hh]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_ball
      intro z hz
      have hb := hμ _ (normalized_mem hr h₁ h₂ hx ha' hb' hz)
      have hcmp := hcomp a hTa b hTb (dist_pos.mp hdist) z (hsub hz).1
      rw [← dist_eq_norm] at hcmp
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
        ((div_le_div₀ (hc'.le.trans hb) hb hdist h₂).trans hcmp) 2)


local notation "𝔻" => ball (0 : ℂ) 1

private theorem bloch_center {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻)
    (h0 : 4000 < ‖deriv h 0‖) :
    ∃ x : ℂ, ∃ r : ℝ, 0 < r ∧ ball x r ⊆ 𝔻 ∧ 1000 < ‖deriv h x‖ * r ∧
      MapsTo (deriv h) (ball x r) (ball (deriv h x) (4 * ‖deriv h x‖)) := by
  let K := closedBall (0:ℂ) (1/2)
  have hsub : K ⊆ 𝔻 := closedBall_subset_ball (by norm_num)
  let F := fun x : ℂ => (1/2 - ‖x‖) * ‖deriv h x‖
  have hc : ContinuousOn F K := (continuousOn_const.sub continuous_norm.continuousOn).mul
    (((hh.deriv isOpen_ball).continuousOn.mono hsub).norm)
  have hz : (0:ℂ) ∈ K := mem_closedBall_self (by norm_num)
  obtain ⟨x,hx,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn ⟨0,hz⟩ hc
  let r := (1/2 - ‖x‖)/2
  have hm : 1000 < ‖deriv h x‖ * r := by
    have hs : F 0 ≤ F x := hmax hz
    simp only [F,norm_zero,sub_zero] at hs
    unfold r
    linarith
  have hr : 0 < r := pos_of_mul_pos_right (by linarith : 0 < ‖deriv h x‖ * r) (norm_nonneg _)
  have hsmall (z : ℂ) (hz : z ∈ ball x r) : r < 1/2 - ‖z‖ := by
    have he : 2*r = 1/2 - ‖x‖ := by unfold r; ring
    have ht := dist_triangle z x 0
    rw [dist_zero_right,dist_zero_right] at ht
    linarith only [he,mem_ball.mp hz,ht]
  have hin : ball x r ⊆ K :=
    fun z hz => mem_closedBall_zero_iff.mpr (by linarith only [hsmall z hz,hr])
  refine ⟨x,r,hr,hin.trans hsub,hm,?_⟩
  intro z hz'
  have hbound : ‖deriv h z‖ ≤ 2 * ‖deriv h x‖ := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ ≤ F z := mul_le_mul_of_nonneg_right (hsmall z hz').le (norm_nonneg _)
      _ ≤ F x := hmax (hin hz')
      _ = _ := by unfold F r; ring
  rw [mem_ball,dist_eq_norm]
  have hpos : 0 < ‖deriv h x‖ :=
    pos_of_mul_pos_left (by linarith : 0 < ‖deriv h x‖ * r) hr.le
  exact (norm_sub_le _ _).trans_lt (by linarith)

private theorem bloch_boundary {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻)
    {x : ℂ} {r : ℝ} (hr : 0 < r) (hin : ball x r ⊆ 𝔻)
    (hm : 1000 < ‖deriv h x‖ * r)
    (hder : MapsTo (deriv h) (ball x r) (ball (deriv h x) (4 * ‖deriv h x‖)))
    {z : ℂ} (hz : z ∈ sphere x (r/8)) : 50 < ‖h z - h x‖ := by
  let K := closedBall x (r/8)
  have hs : K ⊆ ball x r := closedBall_subset_ball (by linarith)
  have hvar (y : ℂ) (hy : y ∈ K) : ‖deriv h y - deriv h x‖ ≤ ‖deriv h x‖ / 2 := by
    rw [← dist_eq_norm]
    refine (Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((hh.deriv isOpen_ball).mono hin) hder (hs hy)).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) (by positivity))
    apply le_of_eq
    field_simp
    ring
  let f := fun y : ℂ => h y - (y-x) * deriv h x
  have hd (y : ℂ) (hy : y ∈ K) : HasDerivAt f (deriv h y - deriv h x) y := by
    simpa only [one_mul] using
      (hh.differentiableAt (isOpen_ball.mem_nhds (hin (hs hy)))).hasDerivAt.sub
        (((hasDerivAt_id' y).sub_const x).mul_const (deriv h x))
  have hbd := (convex_closedBall x (r/8)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hvar (mem_closedBall_self (by positivity))
    (sphere_subset_closedBall hz)
  have he : f z - f x = (h z - h x) - (z-x) * deriv h x := by unfold f; ring
  rw [he,← dist_eq_norm z x,mem_sphere.mp hz] at hbd
  have ht := norm_sub_norm_le ((z-x) * deriv h x) (h z - h x)
  rw [norm_sub_rev ((z-x) * deriv h x) (h z - h x),norm_mul,← dist_eq_norm z x,mem_sphere.mp hz] at ht
  linarith only [ht,hbd,hm]

/-- A holomorphic function on the unit disk avoiding a relatively dense set
of values has bounded derivative at the origin. Constants are deliberately loose. -/
theorem bloch_bound {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h 𝔻)
    (ha : ∀ w : ℂ, ∃ y : ℂ, ‖w-y‖ ≤ 20 ∧ ∀ z ∈ 𝔻, h z ≠ y) :
    ‖deriv h 0‖ ≤ 4000 := by
  by_contra! hgt
  obtain ⟨x,r,hr,hin,hm,hder⟩ := bloch_center hh hgt
  obtain ⟨y,hy,hn⟩ := ha (h x)
  let g := fun z => (h z - y)⁻¹
  have hg : DifferentiableOn ℂ g 𝔻 :=
    (hh.sub_const y).inv (fun z hz => sub_ne_zero.mpr (hn z hz))
  have h8 : 0 < r / 8 := by positivity
  have hfront : ∀ z ∈ frontier (ball x (r/8)), ‖g z‖ ≤ (30:ℝ)⁻¹ := by
    rw [frontier_ball x h8.ne']
    intro z hz
    have he := bloch_boundary hh hr hin hm hder hz
    have ht := dist_triangle (h z) y (h x)
    rw [dist_comm y (h x)] at ht
    simp only [dist_eq_norm] at ht
    unfold g
    rw [norm_inv]
    exact (inv_le_inv₀ (by linarith) (by norm_num)).mpr (by linarith)
  have hsub : closedBall x (r/8) ⊆ 𝔻 := (closedBall_subset_ball (by linarith)).trans hin
  have hh' := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball hsub) hfront (subset_closure (mem_ball_self h8))
  have hne := norm_pos_iff.mpr (sub_ne_zero.mpr (hn x (hin (mem_ball_self hr))))
  unfold g at hh'
  rw [norm_inv,inv_le_inv₀ hne (by norm_num)] at hh'
  linarith

end Levi.Transverse
