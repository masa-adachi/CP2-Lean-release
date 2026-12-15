import Levi.Transverse
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Localization at a deleted point, using the extremal disk definition

The normalization of the density is twice the reciprocal of the largest
possible derivative norm of a holomorphic disk with prescribed center.
We use the supremum, so no extremizer or choice of a component is needed.
A disk omitting p admits a logarithm after subtraction of p. Applying
Schwarz to a half-plane transform gives both the puncture bound and
uniform shrinking of the images of concentric subdisks.
-/
noncomputable section
namespace Levi.Transverse

open Set Filter Metric Topology

local notation "𝔻" => ball (0 : ℂ) 1

theorem unit_primitive {f : ℂ → ℂ} (h : DifferentiableOn ℂ f 𝔻) :
    ∃ F : ℂ → ℂ, F 0 = 0 ∧ ∀ z ∈ 𝔻, HasDerivAt F (f z) z := by
  let c := fun n : ℕ => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let g := fun n : ℕ => fun z : ℂ => c n / (n+1 : ℂ) * z^(n+1)
  let de := fun n : ℕ => fun z : ℂ => c n * z^n
  have hg (n : ℕ) (z : ℂ) : HasDerivAt (g n) (de n z) z := by
    have hn : (n+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    convert (((hasDerivAt_id' z).pow (n+1)).const_mul (c n / (n+1 : ℂ))) using 1
    simp only [de,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one]
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
  have hs (z : ℂ) (hz : z ∈ 𝔻) : HasSum (fun n => de n z) (f z) := by
    convert Complex.hasSum_taylorSeries_on_ball h hz using 1
    funext n
    simp only [de,c,sub_zero,smul_eq_mul]
    ring
  refine ⟨fun z => ∑' n, g n z,by simp [g],?_⟩
  intro z hz
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball_zero_iff.mp hz)
  have hr0 := (norm_nonneg _).trans_lt hr
  have hrmem : (r : ℂ) ∈ 𝔻 := mem_ball_zero_iff.mpr (by simpa [abs_of_pos hr0] using hr')
  have hb (n : ℕ) (y : ℂ) (hy : y ∈ ball (0:ℂ) r) : ‖de n y‖ ≤ ‖de n r‖ := by
    simp only [de,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr0]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hy).le _) (norm_nonneg _)
  rw [← (hs z hz).tsum_eq]
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := de) (hs _ hrmem).summable.norm
    isOpen_ball (convex_ball _ _).isPreconnected (fun n y _ => hg n y) hb
    (mem_ball_self hr0) (by simp [g]; exact summable_zero) (mem_ball_zero_iff.mpr hr)

private theorem norm_difference (w : ℂ) (r : ℝ) :
    ‖w + (r:ℂ)‖^2 - ‖w - (r:ℂ)‖^2 = 4*r*w.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- A quantitative half-plane version of Schwarz. -/
theorem half_plane {H : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (h0 : H 0 = (r:ℂ)) (h : DifferentiableOn ℂ H 𝔻)
    (hp : ∀ z ∈ 𝔻, 0 < (H z).re) :
    ‖deriv H 0‖ ≤ 2*r ∧ ∀ s : ℝ, 0 < s → s < 1 →
      ∀ z ∈ ball (0:ℂ) s, (1-s^2)*r ≤ 4 * (H z).re := by
  let G := fun z => (H z - (r : ℂ)) / (H z + (r : ℂ))
  have hne (z : ℂ) (hz : z ∈ 𝔻) : r ≤ ‖H z + (r:ℂ)‖ := by
    have hh := Complex.re_le_norm (H z + (r:ℂ))
    simp only [Complex.add_re,Complex.ofReal_re] at hh
    exact (le_add_of_nonneg_left (hp z hz).le).trans hh
  have hn (z : ℂ) (hz : z ∈ 𝔻) : H z + (r:ℂ) ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hne z hz))
  have hg : DifferentiableOn ℂ G 𝔻 :=
    (h.sub_const _).div (h.add_const _) hn
  have hg0 : G 0 = 0 := by simp [G,h0]
  have hm : MapsTo G 𝔻 𝔻 := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [show G z = _ from rfl,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (hn _ hz)),one_mul]
    have hd := norm_difference (H z) r
    have hpos : 0 < 4*r*(H z).re := by have := hp z hz; positivity
    nlinarith [norm_nonneg (H z + (r:ℂ))]
  constructor
  · have h00 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
    have dh := (h.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    have dt : HasDerivAt G (deriv H 0 / ((2:ℂ) * r)) 0 := by
      convert (dh.sub_const (r:ℂ)).div (dh.add_const (r:ℂ)) (hn _ h00) using 1
      rw [h0]
      have hn' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      simp only [sub_self,zero_mul,sub_zero,← two_mul]
      field_simp; ring
    have hh := Complex.norm_deriv_le_one_of_mapsTo_ball hg hm hg0 one_pos
    rw [dt.deriv,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
      Complex.norm_ofNat,div_le_iff₀ (by positivity),one_mul] at hh
    exact hh
  · intro s hs hs' z hz
    have hz' := mem_ball_zero_iff.mp hz
    have hz1 : z ∈ 𝔻 := mem_ball_zero_iff.mpr (hz'.trans hs')
    have hgz := (Complex.norm_le_norm_of_mapsTo_ball_self hg hm hg0 (hz'.trans hs')).trans hz'.le
    have hgz' : ‖H z - (r:ℂ)‖ ≤ s * ‖H z + (r:ℂ)‖ := by
      unfold G at hgz
      rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn _ hz1))] at hgz
    have hb := pow_le_pow_left₀ (norm_nonneg _) hgz' 2
    rw [mul_pow] at hb
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (1 - s^2) * r^2 := by ring
      _ ≤ (1 - s^2) * ‖H z + (r:ℂ)‖^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hr.le (hne z hz1) _) (by nlinarith)
      _ ≤ ‖H z + (r:ℂ)‖^2 - ‖H z - (r:ℂ)‖^2 := by linarith
      _ = _ := by rw [norm_difference]; ring

private theorem disk_log_aux {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f 𝔻) (hn : ∀ z ∈ 𝔻, f z ≠ 0) :
    ∃ W : ℂ → ℂ, W 0 = 0 ∧ (∀ z ∈ 𝔻, HasDerivAt W (deriv f z / f z) z) ∧
      ∀ z ∈ 𝔻, f z * Complex.exp (-W z) = f 0 := by
  have hh := (hf.deriv isOpen_ball).div hf hn
  obtain ⟨W,hw0,hw⟩ := unit_primitive hh
  have h00 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  let g := fun z => f z * Complex.exp (-W z)
  have hg (z : ℂ) (hz : z ∈ 𝔻) : HasDerivAt g 0 z := by
    have hd := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert hd.mul (hw z hz).neg.cexp using 1
    have := hn z hz
    field_simp
    ring
  refine ⟨W,hw0,hw,?_⟩
  intro z hz
  have hg' : DifferentiableOn ℂ g 𝔻 :=
    fun y hy => (hg y hy).differentiableAt.differentiableWithinAt
  have he : g z = g 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball _ _).isPreconnected hg' (fun _ hy => (hg _ hy).deriv) hz h00
  simpa only [g,hw0,neg_zero,Complex.exp_zero,mul_one] using he

/-- The logarithm is normalized using the principal value at the center only. -/
theorem disk_log {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f 𝔻) (hn : ∀ z ∈ 𝔻, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g 𝔻 ∧ g 0 = Complex.log (f 0) ∧
      ∀ z ∈ 𝔻, Complex.exp (g z) = f z := by
  obtain ⟨W,hw0,hw,he⟩ := disk_log_aux hf hn
  refine ⟨fun z => Complex.log (f 0) + W z,
    fun z hz => ((hw z hz).const_add _).differentiableAt.differentiableWithinAt,
    by simp [hw0],?_⟩
  intro z hz
  rw [Complex.exp_add,Complex.exp_log (hn 0 (mem_ball_self one_pos)),← he z hz,mul_assoc,
    ← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one]

/-- Sharp derivative estimate for a disk into a punctured disk, and a
uniform estimate on every subdisk. -/
theorem puncture_estimate {f : ℂ → ℂ} {D : ℝ}
    (hf : DifferentiableOn ℂ f 𝔻)
    (hn : ∀ z ∈ 𝔻, f z ≠ 0) (hb : ∀ z ∈ 𝔻, ‖f z‖ < D) :
    ‖deriv f 0‖ ≤ 2 * (Real.log D - Real.log ‖f 0‖) * ‖f 0‖ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ z ∈ ball (0:ℂ) s,
      (1 - s^2) * (Real.log D - Real.log ‖f 0‖) ≤ 4 * (Real.log D - Real.log ‖f z‖) := by
  obtain ⟨W,hw0,hw,he⟩ := disk_log_aux hf hn
  have h00 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hlog (z : ℂ) (hz : z ∈ 𝔻) : Real.log ‖f z‖ - (W z).re = Real.log ‖f 0‖ := by
    have he' := congrArg (fun w : ℂ => Real.log ‖w‖) (he z hz)
    simpa only [norm_mul,Complex.norm_exp,
      Complex.neg_re,Real.log_mul (norm_ne_zero_iff.mpr (hn z hz)) (Real.exp_pos _).ne',
      Real.log_exp,sub_eq_add_neg] using he'
  let r := Real.log D - Real.log ‖f 0‖
  let H := fun z => (r:ℂ) - W z
  have hr (z : ℂ) (hz : z ∈ 𝔻) : 0 < Real.log D - Real.log ‖f z‖ :=
    sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (hn z hz)) (hb z hz))
  have hH (z : ℂ) (hz : z ∈ 𝔻) : HasDerivAt H (-(deriv f z / f z)) z :=
    (hw z hz).const_sub _
  have he (z : ℂ) (hz : z ∈ 𝔻) : (H z).re = Real.log D - Real.log ‖f z‖ := by
    simp only [H,r,Complex.sub_re,Complex.ofReal_re]
    linarith only [hlog z hz]
  obtain ⟨hd,hs⟩ := half_plane (H := H) (hr 0 h00) (by simp [H,hw0,r])
    (fun z hz => (hH z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => by rw [he z hz]; exact hr z hz)
  rw [(hH _ h00).deriv,norm_neg,norm_div] at hd
  refine ⟨(div_le_iff₀ (norm_pos_iff.mpr (hn 0 h00))).mp hd,?_⟩
  intro s hs0 hs1 z hz
  rw [← he z (ball_subset_ball hs1.le hz)]
  exact hs s hs0 hs1 z hz

/-- Holomorphic test disks defining the infinitesimal metric. -/
structure DiskAt (Ω : Set ℂ) (x : ℂ) (f : ℂ → ℂ) : Prop where
  center : f 0 = x
  hol : DifferentiableOn ℂ f 𝔻
  image : MapsTo f 𝔻 Ω

def derivatives (Ω : Set ℂ) (x : ℂ) : Set ℝ :=
  {t | ∃ f, DiskAt Ω x f ∧ t = ‖deriv f 0‖}

def radius (Ω : Set ℂ) (x : ℂ) : ℝ := sSup (derivatives Ω x)

def diskDensity (Ω : Set ℂ) (x : ℂ) : ℝ := 2 / radius Ω x

variable {Ω V : Set ℂ} {D s : ℝ} {x p : ℂ}

private theorem has_disk (hx : Ω ∈ 𝓝 x) :
    ∃ t ∈ derivatives Ω x, 0 < t := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hx
  let f := fun z : ℂ => (r:ℂ)*z + x
  have hd (z : ℂ) : HasDerivAt f (r:ℂ) z := by
    simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (r:ℂ)).add_const x)
  refine ⟨_,⟨f,⟨by simp [f],fun z _ => (hd z).differentiableAt.differentiableWithinAt,
    ?_⟩,rfl⟩,?_⟩
  · intro z hz
    apply hs
    rw [mem_ball,dist_eq_norm,show f z = _ from rfl,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hz)
  · rw [(hd 0).deriv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact hr

private theorem shifted {f : ℂ → ℂ} (hf : DiskAt Ω x f) (hp : p ∉ Ω)
    (hb : Ω ⊆ ball p D) :
    ‖deriv f 0‖ ≤ 2 * (Real.log D - Real.log ‖x - p‖) * ‖x - p‖ ∧
      ∀ s : ℝ, 0 < s → s < 1 → ∀ z ∈ ball (0:ℂ) s,
      (1 - s^2) * (Real.log D - Real.log ‖x - p‖) ≤ 4 * (Real.log D - Real.log ‖f z - p‖) := by
  have hd := puncture_estimate (D := D) (hf.hol.sub_const p)
    (fun z hz he => hp (sub_eq_zero.mp he ▸ hf.image hz))
    (fun z hz => by rw [← dist_eq_norm]; exact mem_ball.mp (hb (hf.image hz)))
  simpa only [hf.center,deriv_sub_const] using hd

private theorem bounded (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) (x : ℂ) :
    BddAbove (derivatives Ω x) := by
  refine ⟨2 * (Real.log D - Real.log ‖x - p‖) * ‖x - p‖,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact (shifted hf hp hb).1

theorem radius_pos (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) (hx : Ω ∈ 𝓝 x) : 0 < radius Ω x := by
  obtain ⟨t,ht,ht'⟩ := has_disk hx
  exact ht'.trans_le (le_csSup (bounded hp hb x) ht)

theorem diskDensity_pos (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) (hx : Ω ∈ 𝓝 x) :
    0 < diskDensity Ω x :=
  div_pos zero_lt_two (radius_pos hp hb hx)

theorem puncture_lower (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) (hx : Ω ∈ 𝓝 x) :
    1 / (‖x - p‖ * Real.log (D / ‖x - p‖)) ≤ diskDensity Ω x := by
  obtain ⟨t,ht,_⟩ := has_disk hx
  have hm := mem_of_mem_nhds hx
  have hD : ‖x-p‖ < D := by rw [← dist_eq_norm]; exact mem_ball.mp (hb hm)
  have hn : 0 < ‖x-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  rw [Real.log_div (hn.trans hD).ne' hn.ne']
  have hl := sub_pos.mpr (Real.log_lt_log hn hD)
  apply (div_le_div_iff₀ (mul_pos hn hl) (radius_pos hp hb hx)).mpr
  rw [one_mul]
  refine csSup_le ⟨t,ht⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  exact (shifted hf hp hb).1.trans_eq (by ring)

private theorem deleted_norm (hp : p ∉ Ω) :
    Tendsto (fun x => ‖x - p‖) (𝓝[Ω] p) (𝓝[>] (0:ℝ)) :=
  (tendsto_norm_sub_self_nhdsNE p).mono_left
    (nhdsWithin_mono _ (fun _ hx he => hp ((mem_singleton_iff.mp he) ▸ hx)))

theorem diskDensity_blowup (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D) :
    Tendsto (diskDensity Ω) (𝓝[Ω] p) atTop := by
  have h := deleted_norm hp
  have h' : Tendsto (fun x => Real.log ‖x - p‖ * ‖x - p‖) (𝓝[Ω] p) (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one] using
      (tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp h
  have hlim : Tendsto (fun x => Real.log D * ‖x - p‖ - Real.log ‖x - p‖ * ‖x - p‖)
      (𝓝[Ω] p) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (((tendsto_nhdsWithin_iff.mp h).1.const_mul (Real.log D)).sub h')
    · filter_upwards [eventually_mem_nhdsWithin,(tendsto_nhdsWithin_iff.mp h).2] with y hy hy'
      have hn : 0 < ‖y-p‖ := hy'
      have hD : ‖y-p‖ < D := by rw [← dist_eq_norm]; exact mem_ball.mp (hb hy)
      rw [mem_Ioi,← sub_mul]
      exact mul_pos (sub_pos.mpr (Real.log_lt_log hn hD)) hn
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp hlim)
  filter_upwards [eventually_mem_nhdsWithin,(tendsto_nhdsWithin_iff.mp h).2] with y hy hy'
  have hn : 0 < ‖y-p‖ := hy'
  have hD : ‖y-p‖ < D := by rw [← dist_eq_norm]; exact mem_ball.mp (hb hy)
  have hl := puncture_lower hp hb (ho.mem_nhds hy)
  rw [Real.log_div (hn.trans hD).ne' hn.ne',mul_comm ‖y-p‖,sub_mul,one_div] at hl
  exact hl

/-- A uniform version of the covering disk shrinking step.
The disk can vary arbitrarily with its center. -/
theorem eventually_maps_subdisk (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hv : V ∈ 𝓝 p) (hs : 0 < s) (hs' : s < 1) :
    ∀ᶠ x in 𝓝[Ω] p, ∀ f, DiskAt Ω x f → MapsTo f (ball (0:ℂ) s) V := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hv
  have h := Real.tendsto_log_nhdsGT_zero.comp (deleted_norm hp)
  have hpos : 0 < 1-s^2 := by nlinarith
  filter_upwards [h.eventually_lt_atBot
    (Real.log D - 4*(Real.log D-Real.log ε)/(1-s^2))] with x hx f hf z hz
  change Real.log ‖x-p‖ < _ at hx
  have hh : 4*(Real.log D - Real.log ε) < (1-s^2)*(Real.log D - Real.log ‖x-p‖) :=
    (div_lt_iff₀' hpos).mp (by linarith only [hx])
  apply he
  rw [mem_ball,dist_eq_norm]
  by_contra! hle
  have hlog := Real.log_le_log hε hle
  linarith only [hlog,hh,(shifted hf hp hb).2 s hs hs' z hz]

theorem diskDensity_mono (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hv : V ⊆ Ω) (hx : V ∈ 𝓝 x) : diskDensity Ω x ≤ diskDensity V x := by
  obtain ⟨t,ht,_⟩ := has_disk hx
  apply div_le_div_of_nonneg_left zero_le_two (radius_pos (fun h => hp (hv h)) (hv.trans hb) hx)
  refine csSup_le ⟨t,ht⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  exact le_csSup (bounded hp hb _) ⟨f,⟨hf.center,hf.hol,hf.image.mono_right hv⟩,rfl⟩

private theorem restrict_radius (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hx : Ω ∈ 𝓝 x) (hs : 0 < s) (hs' : s < 1)
    (hv : ∀ f, DiskAt Ω x f → MapsTo f (ball (0:ℂ) s) V) :
    radius Ω x ≤ radius (Ω ∩ V) x / s := by
  obtain ⟨t,ht,_⟩ := has_disk hx
  refine csSup_le ⟨t,ht⟩ ?_
  rintro _ ⟨f,hf,rfl⟩
  let u := fun z : ℂ => z * (s:ℂ)
  have hu : MapsTo u 𝔻 (ball (0:ℂ) s) := by
    intro z hz
    rw [mem_ball_zero_iff,show u z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hs]
    exact mul_lt_of_lt_one_left hs (mem_ball_zero_iff.mp hz)
  have hu' := hu.mono_right (ball_subset_ball hs'.le)
  have h0 : u 0 = 0 := zero_mul _
  have hd : DiskAt (Ω ∩ V) x (f ∘ u) :=
    ⟨by rw [Function.comp_apply,h0,hf.center],
      hf.hol.comp (differentiableOn_id.mul_const _) hu',
      fun _ hz => ⟨hf.image (hu' hz),hv f hf (hu hz)⟩⟩
  have hbound := le_csSup (bounded (Ω := Ω ∩ V) (fun h => hp h.1) (inter_subset_left.trans hb) x)
    (show ‖deriv (f ∘ u) 0‖ ∈ derivatives (Ω ∩ V) x from ⟨_,hd,rfl⟩)
  have hff := hf.hol.differentiableAt (isOpen_ball.mem_nhds (hu' (mem_ball_self one_pos)))
  have hder : HasDerivAt u (s:ℂ) 0 := hasDerivAt_mul_const _
  rw [(hff.hasDerivAt.comp 0 hder).deriv,norm_mul,h0,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs] at hbound
  exact (le_div_iff₀ hs).mpr hbound

/-- Lemma 3.1. The domain is any bounded open set omitting p.
No connectedness or regularity assumption on its boundary is used. -/
theorem disk_localization (ho : IsOpen Ω) (hp : p ∉ Ω)
    (hb : Ω ⊆ ball p D) (hv : V ∈ 𝓝 p) :
    Tendsto (diskDensity Ω) (𝓝[Ω] p) atTop ∧
    Tendsto (fun x => diskDensity (Ω ∩ V) x / diskDensity Ω x) (𝓝[Ω] p) (𝓝 1) := by
  refine ⟨diskDensity_blowup ho hp hb,?_⟩
  have hm : ∀ᶠ x in 𝓝[Ω] p, Ω ∩ V ∈ 𝓝 x := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_mem_nhds_iff.mpr hv).filter_mono nhdsWithin_le_nhds] with x hx hx'
    exact inter_mem (ho.mem_nhds hx) hx'
  apply localization
  · exact eventually_mem_nhdsWithin.mono fun _ hx => diskDensity_pos hp hb (ho.mem_nhds hx)
  · exact hm.mono fun _ hx => diskDensity_mono hp hb inter_subset_left hx
  · intro s hs hs'
    filter_upwards [hm,eventually_maps_subdisk hp hb hv hs hs'] with x hx hx'
    have hΩ : Ω ∈ 𝓝 x := mem_of_superset hx inter_subset_left
    have he := (le_div_iff₀ hs).mp (restrict_radius hp hb hΩ hs hs' hx')
    rw [diskDensity,diskDensity,div_div]
    exact div_le_div_of_nonneg_left zero_le_two (mul_pos (radius_pos hp hb hΩ) hs) he

variable {W U : Set ℂ} {D' : ℝ} {q : ℂ} {G H : ℂ → ℂ}

/-- Schwarz contraction for the extremal density. -/
theorem diskDensity_contraction (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hq : q ∉ W) (hb' : W ⊆ ball q D') (hx : Ω ∈ 𝓝 x) (hy : W ∈ 𝓝 (G x))
    (hg : DifferentiableOn ℂ G Ω) (hm : MapsTo G Ω W) :
    diskDensity W (G x) * ‖deriv G x‖ ≤ diskDensity Ω x := by
  by_cases hn : deriv G x = 0
  · rw [hn,norm_zero,mul_zero]
    exact (diskDensity_pos hp hb hx).le
  have hd : 0 < ‖deriv G x‖ := norm_pos_iff.mpr hn
  have hf : radius Ω x ≤ radius W (G x) / ‖deriv G x‖ := by
    obtain ⟨t,ht,_⟩ := has_disk hx
    refine csSup_le ⟨t,ht⟩ ?_
    rintro _ ⟨f,hf,rfl⟩
    have hcomp : DiskAt W (G x) (G ∘ f) :=
      ⟨by simp [hf.center],hg.comp hf.hol hf.image,hm.comp hf.image⟩
    have h1 := le_csSup (bounded hq hb' _) (show ‖deriv (G ∘ f) 0‖ ∈ derivatives W (G x) from
      ⟨_,hcomp,rfl⟩)
    have hg' := hg.differentiableAt (show Ω ∈ 𝓝 (f 0) from hf.center.symm ▸ hx)
    have hf' := hf.hol.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
    rw [deriv_comp _ hg' hf',norm_mul,hf.center] at h1
    exact (le_div_iff₀' hd).mpr h1
  rw [diskDensity,diskDensity,div_mul_eq_mul_div]
  apply (div_le_div_iff₀ (radius_pos hq hb' hy) (radius_pos hp hb hx)).mpr
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀' hd).mp hf) zero_le_two

/-- Pullback of the density through an invertible holomorphic change of
coordinates on the two punctured domains. -/
theorem diskDensity_pullback (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hq : q ∉ W) (hb' : W ⊆ ball q D') (hx : Ω ∈ 𝓝 x) (hy : W ∈ 𝓝 (G x))
    (hg : DifferentiableOn ℂ G Ω) (hm : MapsTo G Ω W)
    (hh : DifferentiableOn ℂ H W) (hn : MapsTo H W Ω) (hi : LeftInvOn H G Ω) :
    diskDensity W (G x) * ‖deriv G x‖ = diskDensity Ω x := by
  refine le_antisymm (diskDensity_contraction hp hb hq hb' hx hy hg hm) ?_
  have he := hi (mem_of_mem_nhds hx)
  have hinv := diskDensity_contraction hq hb' hp hb hy
    (show Ω ∈ 𝓝 (H (G x)) from he.symm ▸ hx) hh hn
  rw [he] at hinv
  have hcomp := (hh.differentiableAt hy).hasDerivAt.comp x (hg.differentiableAt hx).hasDerivAt
  have heq : id =ᶠ[𝓝 x] H ∘ G := by
    filter_upwards [hx] with z hz
    exact (hi hz).symm
  have hmul : deriv H (G x) * deriv G x = 1 :=
    (hcomp.congr_of_eventuallyEq heq).unique (hasDerivAt_id x)
  have h := mul_le_mul_of_nonneg_right hinv (norm_nonneg (deriv G x))
  rwa [mul_assoc,← norm_mul,hmul,norm_one,mul_one] at h

/-- Lemma 3.2, the limit of the logarithmic error at an overlap.
A change of variables is needed only on the common subdomains. -/
theorem disk_overlap_log (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (ho' : IsOpen W) (hq : G p ∉ W) (hb' : W ⊆ ball (G p) D')
    (hu : U ∈ 𝓝 p) (hv : V ∈ 𝓝 (G p)) (hc : ContinuousAt G p)
    (hg : DifferentiableOn ℂ G (Ω ∩ U)) (hm : MapsTo G (Ω ∩ U) (W ∩ V))
    (hh : DifferentiableOn ℂ H (W ∩ V)) (hn : MapsTo H (W ∩ V) (Ω ∩ U))
    (hi : LeftInvOn H G (Ω ∩ U)) :
    Tendsto (fun x => Real.log (diskDensity W (G x) * ‖deriv G x‖ / diskDensity Ω x))
      (𝓝[Ω] p) (𝓝 0) := by
  have ht : Tendsto G (𝓝[Ω] p) (𝓝[W] G p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc.continuousWithinAt,?_⟩
    filter_upwards [eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with x hx hx'
    exact (hm ⟨hx,hx'⟩).1
  have h1 := (disk_localization ho hp hb hu).2
  have h2 := (disk_localization ho' hq hb' hv).2.comp ht
  have ht' := (h1.div h2 one_ne_zero).log (by simp)
  rw [div_one,Real.log_one] at ht'
  apply ht'.congr'
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_mem_nhds_iff.mpr hu).filter_mono nhdsWithin_le_nhds,
    (hc.tendsto.eventually (eventually_mem_nhds_iff.mpr hv)).filter_mono nhdsWithin_le_nhds]
    with x hx hx' hy
  have hxU := inter_mem (ho.mem_nhds hx) hx'
  have hyW := ho'.mem_nhds (hm ⟨hx,mem_of_mem_nhds hx'⟩).1
  have hyV := inter_mem hyW hy
  have ha := diskDensity_pullback (Ω := Ω ∩ U) (fun h => hp h.1) (inter_subset_left.trans hb)
    (W := W ∩ V) (fun h => hq h.1) (inter_subset_left.trans hb') hxU hyV hg hm hh hn hi
  have hpos := diskDensity_pos hp hb (ho.mem_nhds hx)
  have hpos' := diskDensity_pos hq hb' hyW
  have hpos'' := diskDensity_pos (Ω := W ∩ V) (fun h => hq h.1) (inter_subset_left.trans hb') hyV
  simp only [Pi.div_apply,Function.comp_apply,← ha]
  congr 1
  field_simp
  ring

/-- Centered disk-lifting property enjoyed by a normalized universal covering.
Surjectivity outside the component of the center is never required. -/
def LiftsDisks (Ω : Set ℂ) (x : ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ g, DiskAt Ω x g → ∃ φ, DiskAt 𝔻 0 φ ∧ EqOn (f ∘ φ) g 𝔻

theorem DiskAt.density {f : ℂ → ℂ} (hf : DiskAt Ω x f) (hl : LiftsDisks Ω x f) :
    diskDensity Ω x = 2 / ‖deriv f 0‖ := by
  have hm : ‖deriv f 0‖ ∈ derivatives Ω x := ⟨f,hf,rfl⟩
  have ht : IsGreatest (derivatives Ω x) ‖deriv f 0‖ := by
    refine ⟨hm,?_⟩
    rintro _ ⟨g,hg,rfl⟩
    obtain ⟨φ,hφ,he⟩ := hl g hg
    have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
    have hd := hf.hol.differentiableAt (isOpen_ball.mem_nhds (hφ.image h0))
    have hd' := hφ.hol.differentiableAt (isOpen_ball.mem_nhds h0)
    have heq : f ∘ φ =ᶠ[𝓝 0] g := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
    rw [← heq.deriv_eq,deriv_comp _ hd hd',hφ.center,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Complex.norm_deriv_le_one_of_mapsTo_ball hφ.hol hφ.image hφ.center one_pos)
  rw [diskDensity,radius,ht.csSup_eq]

end Levi.Transverse
