import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Levi.Annuli
import Levi.Lattice
import Levi.Localization

/-!
# A disk-density proof of Lemma 4.1

We derive the needed two-puncture comparison directly. On the unit disk,
a holomorphic function f omitting 0 and 1 lifts through the exponential
to g = log(f)/(2πi), which avoids all integers. A further lift satisfying
exp(h) + exp(-h) = 2g avoids a relatively dense set by the lattice lemma.
The bound for its derivative at 0 gives a Schottky estimate for f. Thus
the comparison uses neither a uniformization assumption nor a prescribed
model metric.
-/

noncomputable section
namespace Levi.Transverse
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

local notation "𝔻" => ball (0 : ℂ) 1

private theorem lift_cosh {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g 𝔻)
    (hn : ∀ z ∈ 𝔻, g z ^ 2 ≠ 1) :
    ∃ h s : ℂ → ℂ, DifferentiableOn ℂ h 𝔻 ∧
      ∀ z ∈ 𝔻, s z ^ 2 = g z ^ 2 - 1 ∧
        Complex.exp (h z) = g z + s z ∧ Complex.exp (-h z) = g z - s z := by
  obtain ⟨u,hu,_,he⟩ := disk_log ((hg.pow 2).sub_const 1)
    (fun z hz => sub_ne_zero.mpr (hn z hz))
  let s := fun z => Complex.exp (u z / 2)
  have hs : DifferentiableOn ℂ s 𝔻 := (hu.div_const _).cexp
  have hsq (z : ℂ) (hz : z ∈ 𝔻) : s z ^ 2 = g z ^ 2 - 1 := by
    unfold s
    rw [pow_two,← Complex.exp_add,add_halves]
    exact he z hz
  have hm (z : ℂ) (hz : z ∈ 𝔻) : (g z + s z) * (g z - s z) = 1 := by
    rw [← sq_sub_sq,hsq z hz]
    ring
  obtain ⟨h,hh,_,he'⟩ := disk_log (hg.add hs)
    (fun z hz => left_ne_zero_of_mul_eq_one (hm z hz))
  refine ⟨h,s,hh,fun z hz => ⟨hsq z hz,he' z hz,?_⟩⟩
  rw [Complex.exp_neg,he' z hz]
  exact inv_eq_of_mul_eq_one_right (hm z hz)

private theorem cosh_bound {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g 𝔻)
    (hn : ∀ z ∈ 𝔻, g z ^ 2 ≠ 1) (hint : ∀ z ∈ 𝔻, ∀ n : ℕ, g z ≠ n) :
    ‖deriv g 0‖ ≤ (‖g 0‖ + 1) * 4000 := by
  obtain ⟨h,s,hh,he⟩ := lift_cosh hg hn
  have he' (z : ℂ) (hz : z ∈ 𝔻) : Complex.exp (h z) + Complex.exp (-h z) = 2 * g z := by
    rw [(he z hz).2.1,(he z hz).2.2]
    ring
  have hbound : ‖deriv h 0‖ ≤ 4000 := by
    apply bloch_bound hh
    intro w
    obtain ⟨y,hy,n,hl⟩ := lattice w
    refine ⟨y,hy,?_⟩
    intro z hz heq
    rw [← heq,he' z hz] at hl
    exact hint z hz n (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) hl)
  have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hN : 𝔻 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos
  have hd := (hh.differentiableAt hN).hasDerivAt
  have hD := (hd.cexp.add hd.neg.cexp).congr_of_eventuallyEq
    (f₁ := fun z => 2 * g z) (by filter_upwards [hN] with z hz using (he' z hz).symm)
  have hdeq := ((hg.differentiableAt hN).hasDerivAt.const_mul (2:ℂ)).unique hD
  rw [(he 0 h0).2.1,(he 0 h0).2.2] at hdeq
  have hder : deriv g 0 = s 0 * deriv h 0 := by
    apply mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0)
    rw [hdeq]
    ring
  have hs : ‖s 0‖ ≤ ‖g 0‖ + 1 := by
    have hsq := norm_sub_le (g 0 ^ 2) 1
    rw [← (he 0 h0).1,norm_pow,norm_pow,norm_one] at hsq
    nlinarith [norm_nonneg (g 0)]
  rw [hder,norm_mul]
  exact mul_le_mul hs hbound (norm_nonneg _) (by positivity)

private def period : ℂ := 2 * (π:ℂ) * Complex.I

private theorem period_ne : period ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
    Complex.I_ne_zero

/-- An explicit derivative majorant on the twice-punctured plane. -/
def schottky (z : ℂ) : ℝ :=
  ‖z‖ * (((|Real.log ‖z‖| + π) / ‖period‖ + 1) * 4000 * ‖period‖)

private theorem schottky_pos {z : ℂ} (hz : z ≠ 0) : 0 < schottky z := by
  have hp := norm_pos_iff.mpr period_ne
  have := norm_pos_iff.mpr hz
  unfold schottky
  positivity

theorem schottky_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f 𝔻)
    (h0 : ∀ z ∈ 𝔻, f z ≠ 0) (h1 : ∀ z ∈ 𝔻, f z ≠ 1) :
    ‖deriv f 0‖ ≤ schottky (f 0) := by
  obtain ⟨u,hu,hu0,he⟩ := disk_log hf h0
  let g := fun z => u z / period
  have hg : DifferentiableOn ℂ g 𝔻 := hu.div_const _
  have hrel (z : ℂ) (hz : z ∈ 𝔻) : Complex.exp (g z * period) = f z := by
    rw [show g z = u z / period by rfl, div_mul_cancel₀ _ period_ne,he z hz]
  have hint (z : ℂ) (hz : z ∈ 𝔻) (n : ℕ) : g z ≠ n := by
    intro heq
    apply h1 z hz
    rw [← hrel z hz,heq]
    exact Complex.exp_nat_mul_two_pi_mul_I n
  have hn (z : ℂ) (hz : z ∈ 𝔻) : g z ^ 2 ≠ 1 := by
    intro hs
    rcases sq_eq_one_iff.mp hs with h|h
    · exact hint z hz 1 (by simpa)
    apply h1 z hz
    rw [← hrel z hz,h,neg_one_mul,Complex.exp_neg,show Complex.exp period = 1 from
      Complex.exp_two_pi_mul_I,inv_one]
  have hN : 𝔻 ∈ 𝓝 (0:ℂ) := ball_mem_nhds _ one_pos
  have hd := (((hg.differentiableAt hN).hasDerivAt.mul_const period).cexp).congr_of_eventuallyEq
    (f₁ := f) (by filter_upwards [hN] with z hz using (hrel z hz).symm)
  have hb : ‖g 0‖ ≤ (|Real.log ‖f 0‖| + π) / ‖period‖ := by
    unfold g
    rw [hu0,norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.log_re,Complex.log_im]
    exact add_le_add le_rfl (Complex.abs_arg_le_pi _)
  unfold schottky
  rw [hd.deriv,hrel 0 (mem_ball_self one_pos),norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ((cosh_bound hg hn hint).trans
      (mul_le_mul_of_nonneg_right (add_le_add hb le_rfl) (by norm_num))) (norm_nonneg _))
    (norm_nonneg _)

variable {Ω V U T : Set ℂ} {p a b x : ℂ} {D : ℝ}

private theorem model_continuous :
    ContinuousOn (fun z => 2 / schottky z) ({0,1} : Set ℂ)ᶜ := by
  have hn : ∀ z ∈ ({0,1} : Set ℂ)ᶜ, z ≠ 0 := fun _ hz e => hz (Or.inl e)
  have hlog := (continuous_norm.continuousOn (s := ({0,1} : Set ℂ)ᶜ)).log
    (fun z hz => norm_ne_zero_iff.mpr (hn z hz))
  apply continuousOn_const.div _ (fun z hz => (schottky_pos (hn z hz)).ne')
  unfold schottky
  exact continuous_norm.continuousOn.mul
    (((((hlog.abs.add continuousOn_const).div_const _).add continuousOn_const).mul
      continuousOn_const).mul continuousOn_const)

/-- A lower bound on the disk density from a pair of omitted points.
The model is constructed using the derivative majorant, with no uniformization input. -/
theorem two_puncture_lower (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) (hx : Ω ∈ 𝓝 x)
    (ha : a ∉ Ω) (hb' : b ∉ Ω) (hne : b ≠ a) :
    (2 / schottky ((x-a)/(b-a))) / ‖b-a‖ ≤ diskDensity Ω x := by
  have hba := sub_ne_zero.mpr hne
  have hban := norm_pos_iff.mpr hba
  have hr := radius_pos hp hb hx
  rw [div_div,diskDensity]
  apply div_le_div_of_nonneg_left zero_le_two hr
  have hx' := mem_of_mem_nhds hx
  have hd : DiskAt Ω x (fun _ => x) := ⟨rfl,differentiableOn_const _,fun _ _ => hx'⟩
  refine csSup_le (show (derivatives Ω x).Nonempty from ⟨_,_,hd,rfl⟩) ?_
  rintro _ ⟨f,hf,rfl⟩
  let F := fun z => (f z - a) / (b-a)
  have h0 : ∀ z ∈ 𝔻, F z ≠ 0 := fun z hz =>
    div_ne_zero (sub_ne_zero.mpr fun e => ha (e ▸ hf.image hz)) hba
  have h1 : ∀ z ∈ 𝔻, F z ≠ 1 := by
    intro z hz he
    unfold F at he
    have he' := (div_eq_iff hba).mp he
    rw [one_mul] at he'
    have hfb : f z = b := sub_left_inj.mp he'
    exact hb' (hfb ▸ hf.image hz)
  have hh := schottky_bound ((hf.hol.sub_const a).div_const (b-a)) h0 h1
  simp only [deriv_div_const,deriv_sub_const,norm_div,hf.center] at hh
  exact (div_le_iff₀ hban).mp hh

/-- Infinite transverse area in any neighbourhood of a non-isolated
boundary puncture of a bounded open set, for the extremal disk density. -/
theorem diskDensity_infinite_area (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (ha : p ∈ closure Ω) (hd : p ∈ closure (Ωᶜ \ {p})) (hV : V ∈ 𝓝 p) :
    (∫⁻ z in V ∩ Ω, ENNReal.ofReal (diskDensity Ω z ^ 2) ∂volume) = ∞ := by
  have he : interior V \ Ωᶜ = interior V ∩ Ω := by simp [sdiff_eq]
  have hc : p ∈ closure (interior V \ Ωᶜ) := by
    rw [he,mem_closure_iff_frequently]
    exact ((mem_closure_iff_frequently.mp ha).and_eventually (interior_mem_nhds.mpr hV)).mono
      (fun _ h => ⟨h.2,h.1⟩)
  refine top_unique (le_trans ?_ (lintegral_mono_set
    (show interior V \ Ωᶜ ⊆ V ∩ Ω by rw [he]; exact inter_subset_inter interior_subset (Subset.refl Ω))))
  refine le_of_eq (infinite_area_of_two_punctures (T := Ωᶜ) (p := p)
    (by rw [he]; exact isOpen_interior.inter ho) hp hd hc (interior_mem_nhds.mpr hV)
    model_continuous (fun _ hn _ => div_pos zero_lt_two (schottky_pos hn)) ?_).symm
  intro a ha' b hb' hne z hz
  exact two_puncture_lower hp hb (ho.mem_nhds (not_not.mp hz.2)) ha' hb' hne

/-- Lemma 4.1 in the notation of the manuscript. A relatively closed deleted
set with empty interior can have positive planar measure. -/
theorem transverse_area (ho : IsOpen (U \ T)) (hp : p ∈ T) (hd : p ∈ closure (T \ {p}))
    (ht : interior T = ∅) (hb : U ⊆ ball p D) (hV : V ∈ 𝓝 p) (hs : V ⊆ U) :
    (∫⁻ z in V \ T, ENNReal.ofReal (diskDensity (U \ T) z ^ 2) ∂volume) = ∞ := by
  have hcl : p ∈ closure (U \ T) := by
    rw [mem_closure_iff_frequently]
    have hf := mem_closure_iff_frequently.mp (interior_eq_empty_iff_dense_compl.mp ht p)
    exact (hf.and_eventually (mem_of_superset hV hs)).mono fun _ h => ⟨h.2,h.1⟩
  have hsub : T \ {p} ⊆ (U \ T)ᶜ \ {p} := fun _ h => ⟨fun e => e.2 h.1,h.2⟩
  rw [show V \ T = V ∩ (U \ T) by ext z; exact
    ⟨fun h => ⟨h.1,hs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩]
  exact diskDensity_infinite_area (p := p) (D := D) ho (fun h => h.2 hp) (fun _ h => hb h.1)
    hcl (closure_mono hsub hd) hV


private theorem radius_eq_zero_off (hx : x ∉ Ω) : radius Ω x = 0 := by
  have he : derivatives Ω x = ∅ := by
    refine eq_empty_of_forall_not_mem ?_
    rintro _ ⟨f,hf,_⟩
    exact hx (hf.center ▸ hf.image (mem_ball_self one_pos))
  rw [radius,he,Real.sSup_empty]

private theorem derivatives_bounded (hb : Ω ⊆ ball p D) (z : ℂ) : BddAbove (derivatives Ω z) := by
  refine ⟨2*D,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  have hm : MapsTo f 𝔻 (ball (f 0) (2*D)) := by
    intro w hw
    apply mem_ball.mpr
    have h1 := mem_ball.mp (hb (hf.image hw))
    have h2 := mem_ball.mp (hb (hf.image (mem_ball_self one_pos)))
    rw [dist_comm] at h2
    linarith only [h1,h2,dist_triangle (f w) p (f 0)]
  simpa using Complex.norm_deriv_le_div_of_mapsTo_ball hf.hol hm one_pos

/-- The extremal radius is lower semicontinuous, with the value zero
off the domain. Shrink a test disk before translating its centre. -/
theorem radius_lowerSemicontinuous (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) :
    LowerSemicontinuous (radius Ω) := by
  intro z u hu
  by_cases hn : u < 0
  · refine Eventually.of_forall fun y => hn.trans_le ?_
    by_cases h : y ∈ Ω
    · exact (radius_pos hp hb (ho.mem_nhds h)).le
    rw [radius_eq_zero_off h]
  have hz : z ∈ Ω := by
    by_contra hh
    rw [radius_eq_zero_off hh] at hu
    exact hn hu
  have hd : DiskAt Ω z (fun _ => z) := ⟨rfl,differentiableOn_const _,fun _ _ => hz⟩
  obtain ⟨_,⟨f,hf,rfl⟩,he⟩ := exists_lt_of_lt_csSup
    (show (derivatives Ω z).Nonempty from ⟨_,_,hd,rfl⟩) hu
  have hpos : 0 < ‖deriv f 0‖ := (not_lt.mp hn).trans_lt he
  obtain ⟨s,hs,hs'⟩ := exists_between ((div_lt_one hpos).mpr he)
  have hs0 : 0 < s := (div_nonneg (not_lt.mp hn) hpos.le).trans_lt hs
  have hsub : closedBall (0 : ℂ) s ⊆ 𝔻 := closedBall_subset_ball hs'
  have hk := (isCompact_closedBall (0:ℂ) s).image_of_continuousOn (hf.hol.continuousOn.mono hsub)
  obtain ⟨ε,hε,hth⟩ := hk.exists_thickening_subset_open ho
    (image_subset_iff.mpr (fun _ h => hf.image (hsub h)))
  let a := fun w : ℂ => w * (s:ℂ)
  have h0 : a 0 = 0 := zero_mul _
  have ha : MapsTo a 𝔻 (closedBall (0:ℂ) s) := by
    intro w hw
    rw [mem_closedBall_zero_iff,show a w = w * (s:ℂ) from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hs0]
    exact (mul_lt_of_lt_one_left hs0 (mem_ball_zero_iff.mp hw)).le
  filter_upwards [ball_mem_nhds z hε] with y hy
  let G := fun w => f (a w) + (y-z)
  have hG : DiskAt Ω y G := by
    refine ⟨by simp [G,h0,hf.center],
      (hf.hol.comp (differentiableOn_id.mul_const _) (ha.mono_right hsub)).add_const _,?_⟩
    intro w hw
    refine hth (mem_thickening_iff.mpr ⟨f (a w),⟨a w,ha hw,rfl⟩,?_⟩)
    rw [dist_eq_norm, show G w = _ from rfl,add_sub_cancel_left,← dist_eq_norm]
    exact mem_ball.mp hy
  have hD := le_csSup (derivatives_bounded hb y)
    (show ‖deriv G 0‖ ∈ derivatives Ω y from ⟨G,hG,rfl⟩)
  have hf0 := hf.hol.differentiableAt (isOpen_ball.mem_nhds (hsub (ha (mem_ball_self one_pos))))
  have hd' : HasDerivAt a (s:ℂ) 0 := hasDerivAt_mul_const _
  refine lt_of_lt_of_le ?_ hD
  have hg0 : HasDerivAt G (deriv f (a 0) * (s:ℂ)) 0 :=
    (hf0.hasDerivAt.comp 0 hd').add_const _
  rw [hg0.deriv,h0,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs0]
  exact (div_lt_iff₀' hpos).mp hs

theorem diskDensity_measurable (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) :
    Measurable (diskDensity Ω) :=
  measurable_const.div (radius_lowerSemicontinuous ho hp hb).measurable

/-- Product-box consequence of Lemma 4.1. The coefficient Q can incorporate
the volume Jacobian. No measurability hypothesis on Q is needed for
this lower bound on its positive part. -/
theorem infinite_area_product (ho : IsOpen (U \ T)) (hp : p ∈ T) (hd : p ∈ closure (T \ {p}))
    (ht : interior T = ∅) (hb : U ⊆ ball p D) (hV : V ∈ 𝓝 p) (hs : V ⊆ U)
    (hm : MeasurableSet V) {A : Set ℂ} (hA : MeasurableSet A) (hA' : 0 < volume A)
    {c : ℝ} (hc : 0 < c) {Q : ℂ × ℂ → ℝ}
    (hq : ∀ z ∈ A ×ˢ (V \ T), c * diskDensity (U \ T) z.2 ^ 2 ≤ Q z) :
    (∫⁻ z in A ×ˢ (V \ T), ENNReal.ofReal (Q z) ∂volume) = ∞ := by
  have hD := diskDensity_measurable (p := p) (D := D) ho (fun h => h.2 hp) (fun _ h => hb h.1)
  have hv : MeasurableSet (V \ T) := by
    rw [show V \ T = V ∩ (U \ T) by ext z; exact
      ⟨fun h => ⟨h.1,hs h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩]
    exact hm.inter ho.measurableSet
  let G := fun z : ℂ => ENNReal.ofReal (diskDensity (U \ T) z ^ 2)
  have hg : Measurable G := (hD.pow_const 2).ennreal_ofReal
  have hinf : (∫⁻ z in V \ T, G z ∂volume) = ∞ := transverse_area ho hp hd ht hb hV hs
  refine top_unique (le_trans ?_ (setLIntegral_mono' (f := fun z : ℂ × ℂ => ENNReal.ofReal c * G z.2)
    (hA.prod hv) ?_))
  · rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    have hi := lintegral_prod_mul
      (μ := volume.restrict A) (ν := volume.restrict (V \ T))
      (f := fun _ => ENNReal.ofReal c) aemeasurable_const hg.aemeasurable
    rw [hi,hinf,setLIntegral_const,ENNReal.mul_top]
    exact (ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr hc,hA'⟩).ne'
  · intro z hz
    simpa only [G,ENNReal.ofReal_mul hc.le] using ENNReal.ofReal_le_ofReal (hq z hz)

end Levi.Transverse
