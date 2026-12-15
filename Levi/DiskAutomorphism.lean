import Levi.OverlapGradient

/-!
# Möbius automorphisms and lifting at every center of the disk
-/
noncomputable section
namespace Levi.Transverse
open Set Filter Metric Topology
open scoped ComplexConjugate
local notation "𝔻" => ball (0 : ℂ) 1

def shift (a z : ℂ) := (z+a) / (z * conj a + 1)

theorem shift_difference (a z : ℂ) :
    ‖z * conj a + 1‖^2 - ‖z+a‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem shift_gap {u : ℂ} (hu : u ∈ 𝔻) : 0 < 1-‖u‖^2 := by
  nlinarith [mem_ball_zero_iff.mp hu, norm_nonneg u]

theorem shift_lt {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖z+a‖ < ‖z * conj a + 1‖ := by
  nlinarith [shift_difference a z, mul_pos (shift_gap ha) (shift_gap hz),
    norm_nonneg (z+a), norm_nonneg (z * conj a + 1)]

theorem shift_ne {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    z * conj a + 1 ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (shift_lt ha hz))

theorem shift_disk {a : ℂ} (ha : a ∈ 𝔻) : DiskAt 𝔻 a (shift a) := by
  refine ⟨by simp [shift], ?_, ?_⟩
  · exact (differentiableOn_id.add_const a).div
      ((differentiableOn_id.mul_const (conj a)).add_const 1) (fun _ hz => shift_ne ha hz)
  · intro z hz
    rw [mem_ball_zero_iff,shift,norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (shift_ne ha hz))).mpr (shift_lt ha hz)

theorem shift_symm {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    shift a (shift (-a) z) = z := by
  have hma : -a ∈ 𝔻 := by simpa using ha
  have hn := shift_ne ha ((shift_disk hma).image hz)
  have hn' := shift_ne hma hz
  rw [shift,div_eq_iff hn]
  simp only [shift, map_neg,mul_neg,neg_add_eq_sub] at hn' ⊢
  field_simp [hn']
  ring

theorem shift_left {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    shift (-a) (shift a z) = z := by
  simpa only [neg_neg] using shift_symm (show -a ∈ 𝔻 by simpa using ha) hz

theorem shift_lifts {a : ℂ} (ha : a ∈ 𝔻) : LiftsAtAllCenters 𝔻 (shift a) := by
  intro z hz g hg
  have hi := shift_disk (show -a ∈ 𝔻 by simpa using ha)
  refine ⟨shift (-a) ∘ g,⟨?_,hi.hol.comp hg.hol hg.image,hi.image.comp hg.image⟩,?_⟩
  · rw [Function.comp_apply,hg.center,shift_left ha hz]
  · exact fun w hw => shift_symm ha (hg.image hw)

theorem disk_automorphism {x : ℂ} (hx : x ∈ 𝔻) :
    ∃ F, DiskAt 𝔻 x F ∧ LiftsAtAllCenters 𝔻 F :=
  ⟨_,shift_disk hx,shift_lifts hx⟩

theorem shift_deriv_norm {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖deriv (shift a) z‖ = (1-‖a‖^2) / ‖z * conj a + 1‖^2 := by
  have h := (((hasDerivAt_id' z).add_const a).div
    (((hasDerivAt_id' z).mul_const (conj a)).add_const 1) (shift_ne ha hz)).deriv
  have he : deriv (shift a) z = ((1-‖a‖^2:ℝ):ℂ) / (z * conj a + 1)^2 := by
    change deriv (fun z => (z+a) / (z*conj a + 1)) z = _
    rw [h]
    simp only [Complex.ofReal_sub,Complex.ofReal_one,Complex.sq_norm,← Complex.mul_conj]
    ring
  rw [he,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (shift_gap ha)]

theorem shift_deriv {a : ℂ} (ha : a ∈ 𝔻) :
    ‖deriv (shift a) 0‖ = 1-‖a‖^2 := by
  simpa using shift_deriv_norm ha (show (0:ℂ) ∈ 𝔻 from mem_ball_self one_pos)

theorem shift_deriv_eq {a z : ℂ} (ha : a ∈ 𝔻) (hz : z ∈ 𝔻) :
    ‖deriv (shift a) z‖ = (1-‖shift a z‖^2)/(1-‖z‖^2) := by
  have hp := norm_pos_iff.mpr (shift_ne ha hz)
  have hq := shift_gap hz
  rw [shift_deriv_norm ha hz,shift,norm_div,div_pow]
  field_simp
  nlinarith [shift_difference a z]

theorem shift_deriv_neg {a : ℂ} (ha : a ∈ 𝔻) :
    ‖deriv (shift a) (-a)‖ = (1-‖a‖^2)⁻¹ := by
  rw [shift_deriv_eq ha (show -a ∈ 𝔻 by simpa using ha)]
  simp [shift,one_div]

end Levi.Transverse
