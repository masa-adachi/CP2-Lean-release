import Levi.InfiniteArea

/-!
# Continuity of the extremal disk density on a bounded open set

Harnack applied to a reciprocal half-plane map gives a uniform distance
from the omitted set for every smaller concentric subdisk with centre
in a fixed compact neighbourhood. This allows simultaneous translation
of the subdisks without any normal families or uniformization theorem.
-/

noncomputable section
namespace Levi.Transverse

open Set Filter Metric Topology

local notation "𝔻" => ball (0 : ℂ) 1

private theorem harnack_upper {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : H 0 = (r:ℂ)) (h : DifferentiableOn ℂ H 𝔻)
    (hp : ∀ z ∈ 𝔻, 0 < (H z).re) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) s) :
    (H z).re ≤ 4 / (1-s^2) * r := by
  have hn (w : ℂ) (hw : w ∈ 𝔻) : H w ≠ 0 := by
    intro e
    have hh := hp w hw
    simp [e] at hh
  have hpos (w : ℂ) (hw : w ∈ 𝔻) : 0 < ((H w)⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos (hp _ hw) (Complex.normSq_pos.mpr (hn _ hw))
  have hh := (half_plane (H := fun w => (H w)⁻¹) (inv_pos.mpr hr)
    (by simp [h0]) (h.inv hn) hpos).2 s hs hs' z hz
  have ht := hh.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm (H z)⁻¹) (by norm_num))
  have hzn := norm_pos_iff.mpr (hn z (ball_subset_ball hs'.le hz))
  rw [norm_inv,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hr hzn] at ht
  apply (Complex.re_le_norm _).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by nlinarith),mul_comm ‖H z‖]
  exact ht

private theorem omitted_separation {M d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs' : s < 1) :
    ∃ ε > 0, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g 𝔻 → (∀ t ∈ 𝔻, g t ≠ 0) →
      (∀ t ∈ 𝔻, ‖g t‖ < M) → d ≤ ‖g 0‖ → ∀ z ∈ ball (0:ℂ) s, ε ≤ ‖g z‖ := by
  refine ⟨Real.exp (Real.log M - 4 / (1-s^2) * (Real.log M - Real.log d)),
    Real.exp_pos _,?_⟩
  intro g hg hn hb hbase z hz
  obtain ⟨u,hu,_,he⟩ := disk_log hg hn
  have h00 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  let r := Real.log M - Real.log ‖g 0‖
  let H := fun w => (r:ℂ) - (u w - u 0)
  have hv (w : ℂ) (hw : w ∈ 𝔻) : (H w).re = Real.log M - Real.log ‖g w‖ := by
    simp only [H,r,Complex.sub_re,Complex.ofReal_re,← he w hw,← he 0 h00,
      Complex.norm_exp,Real.log_exp]
    ring
  have hH : DifferentiableOn ℂ H 𝔻 := (hu.sub_const _).const_sub _
  have hp (w : ℂ) (hw : w ∈ 𝔻) : 0 < (H w).re := by
    rw [hv w hw]
    exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (hn w hw)) (hb w hw))
  have hr : 0 < r := by simpa only [hv 0 h00] using hp 0 h00
  have ht := harnack_upper hr (by simp [H]) hH hp hs hs' hz
  have hz' := ball_subset_ball hs'.le hz
  rw [hv z hz'] at ht
  apply (Real.le_log_iff_exp_le (norm_pos_iff.mpr (hn z hz'))).mp
  have hle : r ≤ Real.log M - Real.log d :=
    sub_le_sub_left (Real.log_le_log hd hbase) _
  linarith only [ht, mul_le_mul_of_nonneg_left hle
    (show 0 ≤ 4 / (1-s^2) from div_nonneg (by norm_num) (by nlinarith))]

variable {Ω : Set ℂ} {p x : ℂ} {D s : ℝ}

/-- Every disk based at a nearby point can be shrunk by the prescribed
factor and translated to x without leaving the domain. -/
theorem eventually_translate_subdisk (ho : IsOpen Ω) (hb : Ω ⊆ ball p D)
    (hx : x ∈ Ω) (hs : 0 < s) (hs' : s < 1) :
    ∀ᶠ y in 𝓝 x, ∀ f, DiskAt Ω y f → ∀ z ∈ ball (0:ℂ) s, f z + (x-y) ∈ Ω := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  obtain ⟨ε,hε,hsep⟩ := omitted_separation (M := 2*D+1) (half_pos hr) hs hs'
  filter_upwards [ball_mem_nhds x one_pos,ball_mem_nhds x (half_pos hr),
    ball_mem_nhds x hε] with y hy hyr hye f hf z hz
  by_contra hno
  let a := f z + (x-y)
  change a ∉ Ω at hno
  have ha : dist (f z) a = dist y x := by
    rw [dist_eq_norm,dist_eq_norm]
    congr 1
    unfold a
    abel
  have hax : r ≤ dist a x := le_of_not_gt (fun h => hno (hsub (mem_ball.mpr h)))
  have hbnd (w : ℂ) (hw : w ∈ 𝔻) : ‖f w - a‖ < 2*D+1 := by
    rw [← dist_eq_norm]
    have hz' := mem_ball.mp (hb (hf.image (ball_subset_ball hs'.le hz)))
    rw [dist_comm] at hz'
    linarith only [dist_triangle (f w) p (f z),dist_triangle (f w) (f z) a,
      hz',mem_ball.mp (hb (hf.image hw)),ha,mem_ball.mp hy]
  have hdy : r/2 ≤ ‖f 0 - a‖ := by
    rw [hf.center,← dist_eq_norm,dist_comm]
    linarith only [dist_triangle a y x,hax,mem_ball.mp hyr]
  have hn (w : ℂ) (hw : w ∈ 𝔻) : f w - a ≠ 0 :=
    sub_ne_zero.mpr (fun e => hno (e ▸ hf.image hw))
  have he := hsep _ (hf.hol.sub_const a) hn hbnd hdy z hz
  rw [← dist_eq_norm,ha] at he
  exact not_le.mpr (mem_ball.mp hye) he

theorem radius_upperSemicontinuousAt (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hx : x ∈ Ω) : UpperSemicontinuousAt (radius Ω) x := by
  intro u hu
  have hpos := radius_pos hp hb (ho.mem_nhds hx)
  have hbd : BddAbove (derivatives Ω x) := by
    by_contra h
    exact hpos.ne' (Real.sSup_of_not_bddAbove h)
  have hup := hpos.trans hu
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hup).mpr hu)
  have hs0 := (div_pos hpos hup).trans hs
  have hsub : ball (0:ℂ) s ⊆ 𝔻 := ball_subset_ball hs'.le
  let a := fun w : ℂ => w * (s:ℂ)
  have h0 : a 0 = 0 := zero_mul _
  have ha : MapsTo a 𝔻 (ball (0:ℂ) s) := by
    intro w hw
    rw [mem_ball_zero_iff,show a w = w * (s:ℂ) from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs0]
    exact mul_lt_of_lt_one_left hs0 (mem_ball_zero_iff.mp hw)
  filter_upwards [ho.mem_nhds hx,eventually_translate_subdisk ho hb hx hs0 hs'] with y hy htr
  have hd : DiskAt Ω y (fun _ => y) := ⟨rfl,differentiableOn_const _,fun _ _ => hy⟩
  refine lt_of_le_of_lt (b := radius Ω x / s) ?_ ((div_lt_iff₀ hs0).mpr
    ((div_lt_iff₀' hup).mp hs))
  refine csSup_le (show (derivatives Ω y).Nonempty from ⟨_,_,hd,rfl⟩) ?_
  rintro _ ⟨f,hf,rfl⟩
  let G := fun w => f (a w) + (x-y)
  have hG : DiskAt Ω x G := ⟨by simp [G,h0,hf.center],
    (hf.hol.comp (differentiableOn_id.mul_const _) (ha.mono_right hsub)).add_const _,
    fun _ hw => htr f hf _ (ha hw)⟩
  have hD := le_csSup hbd (show ‖deriv G 0‖ ∈ derivatives Ω x from ⟨G,hG,rfl⟩)
  have hf0 := hf.hol.differentiableAt (isOpen_ball.mem_nhds (hsub (ha (mem_ball_self one_pos))))
  have hd' : HasDerivAt a (s:ℂ) 0 := hasDerivAt_mul_const _
  have hg0 : HasDerivAt G (deriv f (a 0) * (s:ℂ)) 0 :=
    (hf0.hasDerivAt.comp 0 hd').add_const _
  rw [hg0.deriv,h0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0] at hD
  exact (le_div_iff₀ hs0).mpr hD

theorem radius_continuousAt (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hx : x ∈ Ω) : ContinuousAt (radius Ω) x :=
  tendsto_order.2 ⟨radius_lowerSemicontinuous ho hp hb x,
    radius_upperSemicontinuousAt ho hp hb hx⟩

theorem diskDensity_continuousOn (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) :
    ContinuousOn (diskDensity Ω) Ω := by
  intro z hz
  exact (continuousAt_const.div (radius_continuousAt ho hp hb hz)
    (radius_pos hp hb (ho.mem_nhds hz)).ne').continuousWithinAt

end Levi.Transverse
