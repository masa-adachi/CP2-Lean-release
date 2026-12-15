import Levi.JBase
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-!
# From tangent arcs to a trajectory inside the closed cone

Local existence is given by Picard–Lindelöf. At each time choose a
nearest cone point and compare the solution with a tangent arc there.
This bounds the lower right slope of the distance to the cone, so
Grönwall forces the distance to vanish. There is no regularity or
uniqueness requirement on the nearest-point selection.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric
open scoped NNReal

variable {d : ℕ} {S : Set Vec} {x : Vec}

theorem contDiff_field (a : ℂ) (d : ℕ) : ContDiff ℝ 1 (fun x : Vec => a • J d x) := by
  apply contDiff_pi.mpr
  intro i
  change ContDiff ℝ 1 (fun x : Vec => a * x (i+1)^d)
  exact contDiff_const.mul ((contDiff_apply ℝ ℂ (i+1)).pow d)

/-- Translate an arc to a real tangent comparison at any chosen time. -/
theorem Trapped.arc_at (hs : Trapped d S) (hx : x ∈ S) (hx0 : x ≠ 0) (a : ℂ) (t : ℝ) :
    ∃ g : ℝ → Vec, g t = x ∧ HasDerivAt g (a • J d x) t ∧ ∀ᶠ z in 𝓝 t, g z ∈ S := by
  obtain ⟨u,hu,hd,hm⟩ := hs.arc hx hx0 a
  let b : ℝ → ℂ := fun z => ↑(z - t)
  have hb : b t = 0 := by simp [b]
  have hder : HasDerivAt b 1 t := by
    simpa only [Complex.ofReal_one] using ((hasDerivAt_id' t).sub_const t).ofReal_comp
  have hdu : HasDerivAt u (a • J d x) (b t) := by rwa [hb]
  refine ⟨u ∘ b,by simp [hb,hu],?_,?_⟩
  · simpa only [one_smul] using hdu.scomp t hder
  · exact hder.continuousAt.tendsto.eventually (by rw [hb]; exact hm)

/-- At a point close to the initial point, any nearest point remains
in the neighbourhood where the vector field is Lipschitz. -/
private theorem near_nearest {y z : Vec} {ρ : ℝ} (hx : x ∈ S)
    (hz : z ∈ ball x (ρ/2)) (hy : infDist z S = dist z y) : y ∈ ball x ρ := by
  have hh : dist z y ≤ dist z x := by rw [← hy]; exact infDist_le_dist_of_mem hx
  apply mem_ball.mpr
  refine (dist_triangle y z x).trans_lt ?_
  rw [dist_comm y z]
  linarith only [hh,mem_ball.mp hz]

theorem Trapped.distance_slope (hs : Trapped d S) (hx : x ∈ S)
    {a : ℂ} {L : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hsmall : ∀ y ∈ ball x ρ, y ≠ 0)
    (hlip : LipschitzOnWith L (fun v => a • J d v) (ball x ρ))
    {u : ℝ → Vec} {t : ℝ} (hu : HasDerivAt u (a • J d (u t)) t)
    (ht : u t ∈ ball x (ρ/2)) (r : ℝ) (hr : L * infDist (u t) S < r) :
    ∃ᶠ z in 𝓝[>] t, (z-t)⁻¹ * (infDist (u z) S - infDist (u t) S) < r := by
  obtain ⟨y,hy,he⟩ := hs.closed.exists_infDist_eq_dist ⟨x,hx⟩ (u t)
  have hyx := near_nearest hx ht he
  obtain ⟨g,hg,hd,hm⟩ := hs.arc_at hy (hsmall _ hyx) a t
  have hu' : u t ∈ ball x ρ := ball_subset_ball (half_le_self hρ.le) ht
  have hb := hlip.dist_le_mul _ hu' _ hyx
  rw [he] at hr
  rw [dist_eq_norm] at hb
  have hfreq := ((hu.sub hd).hasDerivWithinAt (s := Ici t)).liminf_right_slope_norm_le
    (lt_of_le_of_lt hb hr)
  have hp : ∀ᶠ z in 𝓝[>] t, t < z := self_mem_nhdsWithin
  refine (hfreq.and_eventually ((hm.filter_mono nhdsWithin_le_nhds).and hp)).mono ?_
  rintro z ⟨hz,hzS,hzt⟩
  rw [he]
  simp only [Pi.sub_apply,hg,← dist_eq_norm] at hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_sub (infDist_le_dist_of_mem hzS) le_rfl)
    (inv_nonneg.mpr (sub_nonneg.mpr hzt.le))) hz

/-- Every solution from x follows S for a short positive time. -/
theorem Trapped.follows (hs : Trapped d S) (hx : x ∈ S) (hx0 : x ≠ 0)
    {a : ℂ} {u : ℝ → Vec} (h0 : u 0 = x)
    (hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (a • J d (u t)) t) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ S := by
  obtain ⟨L,U,hU,hlip⟩ := ((contDiff_field a d).contDiffAt (x := x)).exists_lipschitzOnWith
  have hne : ∀ᶠ y in 𝓝 x, y ≠ 0 := continuousAt_id.eventually_ne hx0
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hne)
  have hsmall : ∀ y ∈ ball x ρ, y ≠ 0 := fun _ hy => (hsub hy).2
  have hL : LipschitzOnWith L (fun y => a • J d y) (ball x ρ) :=
    hlip.mono (fun _ hy => (hsub hy).1)
  have ht : ∀ᶠ t in 𝓝 (0 : ℝ), u t ∈ ball x (ρ/2) :=
    hu.self_of_nhds.continuousAt.tendsto.eventually
      (by rw [h0]; exact ball_mem_nhds _ (half_pos hρ))
  obtain ⟨b,hb,hsub'⟩ := exists_Ico_subset_of_mem_nhds (hu.and ht) ⟨1,zero_lt_one⟩
  filter_upwards [Ioo_mem_nhdsGT hb] with t htm
  have hmem (z : ℝ) (hz : z ∈ Icc 0 t) :
      HasDerivAt u (a • J d (u z)) z ∧ u z ∈ ball x (ρ/2) :=
    hsub' ⟨hz.1,hz.2.trans_lt htm.2⟩
  have hcont : ContinuousOn (fun z => infDist (u z) S) (Icc 0 t) :=
    (continuous_infDist_pt S).comp_continuousOn (fun z hz =>
      (hmem z hz).1.continuousAt.continuousWithinAt)
  have hstart : infDist (u 0) S ≤ 0 := by rw [h0,infDist_zero_of_mem hx]
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun z => L * infDist (u z) S) (K := L) (ε := 0) hcont
    (fun z hz => hs.distance_slope hx hρ hsmall hL
      (hmem z (Ico_subset_Icc_self hz)).1 (hmem z (Ico_subset_Icc_self hz)).2)
    hstart (by intros; simp) t ⟨htm.1.le,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hbound
  exact (hs.closed.mem_iff_infDist_zero ⟨x,hx⟩).mpr (le_antisymm hbound infDist_nonneg)

theorem Trapped.viable (hs : Trapped d S) (hx : x ∈ S) (hx0 : x ≠ 0) (a : ℂ) :
    ∃ u : ℝ → Vec, u 0 = x ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (a • J d (u t)) t) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), u t ∈ S := by
  obtain ⟨u,h0,ε,hε,hd⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiff
    (x₀ := x) 0 (contDiff_field a d)
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt u (a • J d (u t)) t :=
    Filter.mem_of_superset (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε)) hd
  exact ⟨u,h0,hu,hs.follows hx hx0 h0 hu⟩

end Levi.CP2.Jouanolou
