import Levi.TenTubeBase
import Levi.Hyperplane
import Levi.Smooth

/-!
# Compact neighborhoods with inward holomorphic discs

Extend the displacement at the center by multiplying it with the pairing
of a fixed homogeneous vector and a holomorphic disc lift. Isolated zeros
in an affine chart ensure strict Cauchy–Schwarz away from the center,
even for ramified discs.
The punctured germ then lies in the interior even when the starting
point belongs to the boundary of the tube.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Metric Topology Filter Nine

variable {v b : Vec} {K U : Set P} {r : ℝ}

private theorem disc_lift (h : HasDiscs K) (hv : v ≠ 0) (hk : point v ∈ K) :
    ∃ u : ℂ → Vec, u 0 = v ∧ AnalyticAt ℂ u 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), u z ≠ 0 ∧ point (u z) ∈ K ∧ point v ≠ point (u z) := by
  obtain ⟨g,hg,he,ha,hin,hnc⟩ := h _ hk
  obtain ⟨a,ha',hav⟩ := (mk_eq_iff hg hv).mp (he.trans (point_eq hv))
  obtain ⟨i,hi⟩ := nonzero_coord hg
  have hvi : v i ≠ 0 := by rw [hav, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha' hi
  let u : ℂ → Vec := fun z => (v i / g z i) • g z
  have hu : u 0 = v := by
    dsimp only [u]
    rw [hav, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  have hgi : AnalyticAt ℂ (fun z => g z i) 0 :=
    ((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).analyticAt _).comp ha
  have han : AnalyticAt ℂ u 0 := (analyticAt_const.div hgi hi).smul ha
  have hnear : ∀ᶠ z in 𝓝 (0:ℂ), u z ≠ 0 ∧ point (u z) ∈ K ∧
      point (u z) = point (g z) ∧ u z i = v i := by
    filter_upwards [hin,hgi.continuousAt.eventually_ne hi] with z hz hzi
    obtain ⟨hn,hk'⟩ := hz
    have he' : point (u z) = point (g z) := point_scalar hn (div_ne_zero hvi hzi)
    refine ⟨smul_ne_zero (div_ne_zero hvi hzi) hn,?_,he',?_⟩
    · rwa [he',point_eq hn]
    · dsimp only [u]; rw [Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hzi]
  have hne : ∀ᶠ z in 𝓝[≠] (0:ℂ), u z - v ≠ 0 := by
    apply (han.sub (analyticAt_const (v := v))).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro hz
    apply hnc
    filter_upwards [hin,hnear,hz] with z hgz hn he'
    refine ⟨hgz.choose,?_⟩
    rw [← point_eq hgz.choose,← hn.2.2.1,sub_eq_zero.mp he']
  refine ⟨u,hu,han,?_⟩
  filter_upwards [hne,hnear.filter_mono nhdsWithin_le_nhds] with z hz hn
  refine ⟨hn.1,hn.2.1,?_⟩
  intro hpoint
  rw [point_eq hv,point_eq hn.1] at hpoint
  obtain ⟨c,_,hc⟩ := (mk_eq_iff hv hn.1).mp hpoint
  have hci := hn.2.2.2
  rw [hc,Pi.smul_apply,smul_eq_mul] at hci
  have hc1 : c = 1 := mul_right_cancel₀ hvi (hci.trans (one_mul _).symm)
  exact hz (by rw [hc,hc1,one_smul,sub_self])

private theorem inward (h : HasDiscs K) (hv : v ≠ 0) (hk : point v ∈ K)
    (hr : 0 < r) (hb : ‖b‖ ≤ r) (hn : displaced v b ≠ 0) :
    ∃ w : ℂ → Vec, w 0 ≠ 0 ∧ point (w 0) = point (displaced v b) ∧ AnalyticAt ℂ w 0 ∧
      ∀ᶠ z in 𝓝[≠] (0:ℂ), point (w z) ∈ interior (thick K r) := by
  obtain ⟨u,hu,ha,hg⟩ := disc_lift h hv hk
  let d (z : ℂ) := factor (row v) (row (u z))
  let w (z : ℂ) := u z + d z • b
  have hd : AnalyticAt ℂ d 0 := (analyticAt_factor _ _).comp ((row_analytic _).comp ha)
  have hw : AnalyticAt ℂ w 0 := ha.add (hd.smul analyticAt_const)
  have he : w 0 = displaced v b := by
    simp only [w,d,hu,factor_self (row_ne hv),displaced]
  have hw0 : w 0 ≠ 0 := he.symm ▸ hn
  refine ⟨w,hw0,congrArg point he,hw,?_⟩
  filter_upwards [hg,eventually_nhdsWithin_of_eventually_nhds
    (hw.continuousAt.eventually_ne hw0)] with z hz hzn
  obtain ⟨hz0,hzk,hne⟩ := hz
  have hlt : ‖d z‖ < len (row (u z)) :=
    norm_factor_lt (row_ne hv)
      (tensor_not_proportional hv hz0 (nonzero_of_coord (i := 0) (by simp)) hne)
  let L : ℂ := len (row (u z))
  have hL := len_pos (row_ne hz0)
  have hLn : L ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hfrac : ‖d z / L‖ < 1 := by
    rw [norm_div,show L = (len (row (u z)) : ℂ) from rfl,Complex.norm_real,
      Real.norm_of_nonneg hL.le,div_lt_one hL]
    exact hlt
  have hb' : ‖(d z / L) • b‖ < r := by
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hr hfrac)
  have he' : displaced (u z) ((d z / L) • b) = w z := by
    change u z + L • (d z / L) • b = w z
    rw [smul_smul,mul_div_cancel₀ _ hLn]
  rw [← he']
  exact displaced_interior hz0 hzk hb' (by rwa [he'])

/-- Every neighborhood of a compact set carrying discs contains a compact neighborhood
with a punctured inward disc at every point, including all boundary points. -/
theorem tube_of_discs (h : HasDiscs K) (hcK : IsCompact K)
    (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ C : Set P, IsCompact C ∧ K ⊆ interior C ∧ C ⊆ U ∧
      ∀ x ∈ C, ∃ w : ℂ → Vec, w 0 ≠ 0 ∧ point (w 0) = x ∧ AnalyticAt ℂ w 0 ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ), point (w z) ∈ interior C := by
  obtain ⟨r,hr,hc,ht,hn⟩ := thick_small hcK ho hs
  refine ⟨thick K r,hc,?_,ht,?_⟩
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := mk_surjective x
    have h0 : displaced v 0 = v := by simp [displaced]
    have hk : point v ∈ K := by rwa [point_eq hv]
    have hi := displaced_interior hv hk (show ‖(0:Vec)‖ < r by rwa [norm_zero])
      (by rwa [h0])
    rwa [h0,point_eq hv] at hi
  · rintro x ⟨⟨v,b⟩,⟨hv,hb⟩,rfl⟩
    have hv' := sphere_ne v.property
    have hk : point v.val ∈ K := by rw [point_eq hv']; exact hv
    have hb' := mem_closedBall_zero_iff.mp hb
    exact inward h hv' hk hr hb' (hn v hv b hb')

/-- Every neighborhood of the hypersurface contains a compact neighborhood
with a punctured inward disc at every point, including all boundary points. -/
theorem tube (h : SmoothLeviFlat K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ C : Set P, IsCompact C ∧ K ⊆ interior C ∧ C ⊆ U ∧
      ∀ x ∈ C, ∃ w : ℂ → Vec, w 0 ≠ 0 ∧ point (w 0) = x ∧ AnalyticAt ℂ w 0 ∧
        ∀ᶠ z in 𝓝[≠] (0:ℂ), point (w z) ∈ interior C :=
  tube_of_discs h.discs h.compact ho hs

end Levi.CP2.Ten
