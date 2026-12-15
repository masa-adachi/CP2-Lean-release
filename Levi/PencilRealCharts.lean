import Levi.PencilRecenter

/-!
# From lifted plaque charts to real straightening

Adjoin the scalar coordinate before inverting the plaque chart.
The first component of the inverse is the transverse first integral.
This construction works in the original homogeneous coordinates, and
only at the end do we restrict the integral to the centered affine plane.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec} {a p : ℂ × ℂ}
  {L : ℂ × ℂ → Vec}

private def basePair : Vec →L[ℂ] ℂ × ℂ :=
  (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)

private def coneChart (L : ℂ × ℂ → Vec) (z : Vec) := z 2 • L (basePair z)

private theorem coneChart_analytic {z : Vec} (ha : AnalyticAt ℂ L (basePair z)) :
    AnalyticAt ℂ (coneChart L) z :=
  ((ContinuousLinearMap.proj 2 : Vec →L[ℂ] ℂ).analyticAt z).smul
    (ha.comp (basePair.analyticAt z))

private theorem coneChart_deriv {z : Vec} (ha : AnalyticAt ℂ L (basePair z)) (e : Vec) :
    fderiv ℂ (coneChart L) z e =
      z 2 • fderiv ℂ L (basePair z) (basePair e) + e 2 • L (basePair z) :=
  DFunLike.congr_fun ((hasFDerivAt_apply 2 z).smul
    (ha.differentiableAt.hasFDerivAt.comp z basePair.hasFDerivAt)).fderiv e

private theorem coneChart_inj {z : Vec} (ha : AnalyticAt ℂ L (basePair z))
    (hn : L (basePair z) ≠ 0) (hs : z 2 ≠ 0)
    (hi : ∀ e, ∀ c : ℂ, fderiv ℂ L (basePair z) e = c • L (basePair z) → e = 0) :
    Function.Injective (fderiv ℂ (coneChart L) z).toLinearMap := by
  suffices ∀ e, fderiv ℂ (coneChart L) z e = 0 → e = 0 by
    intro x y h
    exact sub_eq_zero.mp (this _ (by rw [map_sub]; exact sub_eq_zero.mpr h))
  intro e he
  rw [coneChart_deriv ha] at he
  have hp : basePair e = 0 := by
    apply hi _ ((z 2)⁻¹ * -e 2)
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left he,inv_smul_smul₀ hs]
  rw [hp,map_zero,smul_zero,zero_add] at he
  funext i
  match i with
  | 0 => exact congrArg Prod.fst hp
  | 1 => exact congrArg Prod.snd hp
  | 2 => exact (smul_eq_zero.mp he).resolve_right hn

/-- A germ on the cone whose differential has precisely the given
foliation as kernel. -/
private theorem plaque_integral_rel (R : Prop → Prop → Prop) {x : Vec} (hx : x ≠ 0) (hreg : F.A (L a) ≠ 0)
    (hL : AnalyticAt ℂ L a) (hn : L a ≠ 0) (hpL : point (L a) = point x)
    (hi : ∀ e, ∀ c : ℂ, fderiv ℂ L a e = c • L a → e = 0)
    (hreal : ∀ᶠ q in 𝓝 a, R (point (L q) ∈ K) (q.1.im = 0))
    (ht : ∀ᶠ q in 𝓝 a, pairing F (L q) (fderiv ℂ L q (0,1)) = 0) :
    ∃ H : Vec → ℂ, AnalyticAt ℂ H x ∧ F.A x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, R (point y ∈ K) ((H y).im = 0) ∧
        ∀ e : Vec, fderiv ℂ H y e = 0 ↔ pairing F y e = 0 := by
  obtain ⟨s,hs,hx'⟩ := (mk_eq_iff hn hx).mp
    (by rwa [← point_eq hn,← point_eq hx])
  let z : Vec := ![a.1,a.2,s]
  have hz : basePair z = a := rfl
  have hD : coneChart L z = x := hx'.symm
  have ha : AnalyticAt ℂ L (basePair z) := hL
  have hA := coneChart_analytic ha
  have hI := coneChart_inj ha hn hs hi
  let A := (LinearEquiv.ofBijective (fderiv ℂ (coneChart L) z).toLinearMap
    ⟨hI,LinearMap.surjective_of_injective hI⟩).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (coneChart L) (A : Vec →L[ℂ] Vec) z :=
    hA.hasStrictFDerivAt
  let E := hstrict.toPartialHomeomorph (coneChart L)
  have hsrc : z ∈ E.source := hstrict.mem_toPartialHomeomorph_source
  have he : E z = x := hD
  have htar : x ∈ E.target := he ▸ E.map_source hsrc
  have hg : AnalyticAt ℂ (⇑E.symm) x := by
    rw [← hD]
    exact E.analyticAt_symm' (i := A) hsrc hA rfl
  have hG : E.symm x = z := by rw [← he]; exact E.left_inv hsrc
  let H := fun y => E.symm y 0
  have hfa : F.A x ≠ 0 := by
    obtain ⟨i,hi'⟩ := nonzero_coord hreg
    apply nonzero_of_coord (i := i)
    rw [hx',F.hom]
    exact mul_ne_zero (pow_ne_zero _ hs) hi'
  refine ⟨H,((ContinuousLinearMap.proj 0 : Vec →L[ℂ] ℂ).analyticAt _).comp hg,hfa,?_⟩
  have hq : Tendsto E.symm (𝓝 x) (𝓝 z) := hG ▸ hg.continuousAt.tendsto
  have hb : Tendsto (basePair ∘ E.symm) (𝓝 x) (𝓝 a) := (basePair.continuous.tendsto z).comp hq
  filter_upwards [hg.eventually_analyticAt,E.open_target.eventually_mem htar,
    hb.eventually ht,hb.eventually hreal,hb.eventually hL.eventually_analyticAt,
    hb.eventually (hL.continuousAt.eventually_ne hn),
    hq.eventually ((continuous_apply 2).continuousAt.eventually_ne (show z 2 ≠ 0 from hs)),
    (F.diff x).continuousAt.eventually_ne hfa,continuousAt_id.eventually_ne hx]
    with y hy hy' ht' hr ha' hn' hs' hf hy₀
  let q := E.symm y
  change y ≠ 0 at hy₀
  change L (basePair q) ≠ 0 at hn'
  change q 2 ≠ 0 at hs'
  change AnalyticAt ℂ L (basePair q) at ha'
  change pairing F (L (basePair q)) (fderiv ℂ L (basePair q) (0,1)) = 0 at ht'
  have hval : coneChart L q = y := E.right_inv hy'
  constructor
  · have he' : point y = point (L (basePair q)) := by
      rw [← hval,coneChart,point_smul hn' hs']
    rw [he']
    exact hr
  have hcomp : coneChart L ∘ E.symm =ᶠ[𝓝 y] id := E.eventually_right_inverse hy'
  have hd (e : Vec) : fderiv ℂ (coneChart L) q (fderiv ℂ (⇑E.symm) y e) = e := by
    have h' := hcomp.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp (f := ⇑E.symm) y (coneChart_analytic ha').differentiableAt hy.differentiableAt,
      fderiv_id] at h'
    exact DFunLike.congr_fun h' e
  let b := q 2 ^ (d+1) * (q 2 * pairing F (L (basePair q))
    (fderiv ℂ L (basePair q) (1,0)))
  have hmul (e : Vec) : pairing F y e = b * fderiv ℂ H y e := by
    let r := fderiv ℂ (⇑E.symm) y e
    have hh : fderiv ℂ H y e = r 0 :=
      DFunLike.congr_fun ((ContinuousLinearMap.proj 0 : Vec →L[ℂ] ℂ).hasFDerivAt.comp y hy.differentiableAt.hasFDerivAt).fderiv e
    have hde : basePair r = r 0 • ((1,0) : ℂ × ℂ) + r 1 • ((0,1) : ℂ × ℂ) := by
      change (r 0,r 1) = _
      simp
    rw [hh]
    conv_lhs => arg 3; rw [← hd e,coneChart_deriv ha']
    conv_lhs => arg 2; rw [← hval,coneChart]
    change pairing F (q 2 • L (basePair q)) (q 2 • fderiv ℂ L (basePair q) (basePair r) + r 2 • L (basePair q)) = _
    simp only [pairing_hom,pairing_add,pairing_smul,show pairing F (L (basePair q))
      (L (basePair q)) = 0 from F.radial _,hde,map_add,map_smul,ht']
    unfold b
    ring
  obtain ⟨_,_,_,h₀⟩ := regular_frame hy₀ hf
  intro e
  rw [hmul]
  exact ⟨fun he' => by rw [he',mul_zero],fun h => (mul_eq_zero.mp h).resolve_left
    (fun hb' => h₀ (by rw [hmul,hb',zero_mul]))⟩

/-- A germ on the cone whose differential has precisely the given
foliation as kernel. -/
theorem plaque_first_integral {x : Vec} (hx : x ≠ 0) (hreg : F.A (L a) ≠ 0)
    (hL : AnalyticAt ℂ L a) (hn : L a ≠ 0) (hpL : point (L a) = point x)
    (hi : ∀ e, ∀ c : ℂ, fderiv ℂ L a e = c • L a → e = 0)
    (hreal : ∀ᶠ q in 𝓝 a, point (L q) ∈ K → q.1.im = 0)
    (ht : ∀ᶠ q in 𝓝 a, pairing F (L q) (fderiv ℂ L q (0,1)) = 0) :
    ∃ H : Vec → ℂ, AnalyticAt ℂ H x ∧ F.A x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (point y ∈ K → (H y).im = 0) ∧
        ∀ e : Vec, fderiv ℂ H y e = 0 ↔ pairing F y e = 0 := by
  exact plaque_integral_rel (fun A B => A → B) hx hreg hL hn hpL hi hreal ht

/-- The two-sided version identifies the real set with the entire real
slice of the first integral near the chart point. -/
theorem plaque_first_integral_iff {x : Vec} (hx : x ≠ 0) (hreg : F.A (L a) ≠ 0)
    (hL : AnalyticAt ℂ L a) (hn : L a ≠ 0) (hpL : point (L a) = point x)
    (hi : ∀ e, ∀ c : ℂ, fderiv ℂ L a e = c • L a → e = 0)
    (hreal : ∀ᶠ q in 𝓝 a, point (L q) ∈ K ↔ q.1.im = 0)
    (ht : ∀ᶠ q in 𝓝 a, pairing F (L q) (fderiv ℂ L q (0,1)) = 0) :
    ∃ H : Vec → ℂ, AnalyticAt ℂ H x ∧ F.A x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (point y ∈ K ↔ (H y).im = 0) ∧
        ∀ e : Vec, fderiv ℂ H y e = 0 ↔ pairing F y e = 0 := by
  exact plaque_integral_rel Iff hx hreg hL hn hpL hi hreal ht

/-- Restrict the transverse first integral to the affine slice in centered
coordinates. Real contacts have nonzero horizontal derivative there. -/
theorem NormalizedCenter.realStraightening (h : NormalizedCenter F v w u)
    (hp : p ∈ contactLocus (centeredForm F v w u) (recenter K v w u))
    (hreg : F.A (L a) ≠ 0) (hL : AnalyticAt ℂ L a) (hn : L a ≠ 0)
    (hpL : point (L a) = point (centeredMap v w u ![p.1,1,p.2]))
    (hi : ∀ e, ∀ c : ℂ, fderiv ℂ L a e = c • L a → e = 0)
    (hreal : ∀ᶠ q in 𝓝 a, point (L q) ∈ K → q.1.im = 0)
    (ht : ∀ᶠ q in 𝓝 a, pairing F (L q) (fderiv ℂ L q (0,1)) = 0) :
    RealStraightening (centeredForm F v w u) (recenter K v w u) p := by
  let x := centeredMap v w u ![p.1,1,p.2]
  have hx : x ≠ 0 := fun he =>
    nonzero_of_coord (v := (![p.1,1,p.2] : Vec)) (i := 1) one_ne_zero
      (h.invertible.1 (he.trans (map_zero _).symm))
  obtain ⟨H,hH,hf,he⟩ := plaque_first_integral hx hreg hL hn hpL hi hreal ht
  have hw : pairing F x w ≠ 0 := by
    intro hw'
    have hv : pairing F x v = 0 := hp.2
    have hu : pairing F x u = 0 := by
      have hr : pairing F x x = 0 := F.radial _
      conv at hr => lhs; arg 3; rw [show x = p.1 • w + u + p.2 • v by simp [x,centeredMap_apply]]
      simpa [pairing_add,pairing_smul,hw',hv] using hr
    obtain ⟨_,j,_,hj⟩ := regular_frame hx hf
    obtain ⟨b,hb⟩ := h.invertible.2 j
    apply hj
    rw [← hb,centeredMap_apply]
    simp [pairing_add,pairing_smul,hw',hv,hu]
  let D : (ℂ × ℂ) →L[ℂ] Vec := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight w +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  let Y := fun b => D b + x
  have hY (b) : Y b = centeredMap v w u ![(b+p).1,1,(b+p).2] := by
    change b.1 • w + b.2 • v + x = _
    simp [x,centeredMap_apply,add_smul]
    abel
  have hY₀ : Y 0 = x := by simp [Y]
  have hYa : AnalyticAt ℂ Y 0 := (D.analyticAt 0).add analyticAt_const
  have hYa' : AnalyticAt ℂ H (Y 0) := by rwa [hY₀]
  have hd (b) (hb : AnalyticAt ℂ H (Y b)) (e) :
      fderiv ℂ (H ∘ Y) b e = fderiv ℂ H (Y b) (e.1 • w + e.2 • v) :=
    DFunLike.congr_fun (hb.differentiableAt.hasFDerivAt.comp b
      (D.hasFDerivAt.add_const x)).fderiv e
  have hT : Tendsto Y (𝓝 0) (𝓝 x) := hY₀ ▸ hYa.continuousAt.tendsto
  refine RealStraightening.of_firstIntegral hp
    (nonzero_of_coord (i := 0) hw) (hYa'.comp hYa) ?_ ?_ ?_
  · intro h0
    apply hw
    apply (he.self_of_nhds.2 w).mp
    have hh := hd 0 hYa' (1,0)
    rw [h0,hY₀] at hh
    simpa using hh.symm
  · filter_upwards [hT.eventually he,hT.eventually hH.eventually_analyticAt] with b hb ha
    rw [hd b ha]
    apply (hb.2 _).mpr
    rw [pairing_add,pairing_smul,pairing_smul,hY]
    change pairing F _ v * pairing F _ w + -pairing F _ w * pairing F _ v = 0
    ring
  · filter_upwards [hT.eventually he] with b hb
    intro hk
    apply hb.1
    rw [hY]
    exact (h.mem_recenter (nonzero_of_coord (i := 1) one_ne_zero)).mp hk

end Levi.ConePencil
