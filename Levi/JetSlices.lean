import Levi.MovingJet
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Holomorphic dependence of the moving jets on the plaque variable

The transverse derivative of a smooth family of holomorphic functions
is holomorphic in the plaque variable. Differentiate the complex
linearity of its horizontal derivative in the transverse direction and
exchange directions by symmetry of the second real derivative.
-/
noncomputable section
namespace Levi.Jets
open Set Filter Topology
open scoped ContDiff

variable {U : Set ℂ} {s : Set ℝ} {f u : ℂ × ℝ → ℂ} {z : ℂ} {t : ℝ}

private theorem deriv_vertical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℂ × ℝ → E} (h : DifferentiableAt ℝ g (z,t)) :
    HasDerivAt (fun r => g (z,r)) (fderiv ℝ g (z,t) (0,1)) t := by
  have hp := (hasFDerivAt_const (𝕜 := ℝ) z t).prodMk (hasFDerivAt_id t)
  exact (h.hasFDerivAt.comp t hp).hasDerivAt

private theorem deriv_horizontal (hf : DifferentiableAt ℝ f (z,t))
    (hc : DifferentiableAt ℂ (fun w => f (w,t)) z) (v : ℂ) :
    fderiv ℝ f (z,t) (v,0) = v * fderiv ℝ f (z,t) (1,0) := by
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z)
  have h := (hf.hasFDerivAt.comp z hp).unique (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h₀ : ∀ a : ℂ, fderiv ℝ f (z,t) (a,0) = a * deriv (fun w => f (w,t)) z :=
    fun a => DFunLike.congr_fun h a
  rw [h₀,h₀,one_mul]

def transversePartial (f : ℂ × ℝ → ℂ) (x : ℂ × ℝ) : ℂ := deriv (fun r => f (x.1,r)) x.2

theorem transversePartial_smooth (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s)) :
    ContDiffOn ℝ ∞ (transversePartial f) (U ×ˢ s) := by
  have hd := hf.fderiv_of_isOpen (ho.prod hs) (m := ∞) le_rfl
  apply (hd.clm_apply (contDiffOn_const (c := ((0:ℂ),(1:ℝ))))).congr
  rintro ⟨z,t⟩ h
  exact (deriv_vertical ((hf.contDiffAt ((ho.prod hs).mem_nhds h)).differentiableAt (by simp))).deriv

theorem transversePartial_holomorphic (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (ht : t ∈ s) : DifferentiableOn ℂ (fun z => transversePartial f (z,t)) U := by
  intro z hz
  have hj := hf.contDiffAt ((ho.prod hs).mem_nhds (show (z,t) ∈ U ×ˢ s from ⟨hz,ht⟩))
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (z,t) :=
    (hj.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hsym := hj.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have hm (w : ℂ) :
      HasDerivAt (fun r => fderiv ℝ f (z,r) (w,0))
        (fderiv ℝ (fderiv ℝ f) (z,t) (0,1) (w,0)) t := by
    simpa only [map_zero, add_zero] using
      (deriv_vertical hd).clm_apply (hasDerivAt_const t (w,(0:ℝ)))
  have hlinear (w : ℂ) : fderiv ℝ (fderiv ℝ f) (z,t) (w,0) (0,1) =
      w * fderiv ℝ (fderiv ℝ f) (z,t) (0,1) (1,0) := by
    rw [hsym (w,0) (0,1)]
    apply (hm w).unique
    apply ((hm 1).const_mul w).congr_of_eventuallyEq
    filter_upwards [hs.mem_nhds ht] with r hr
    have ha := hf.contDiffAt ((ho.prod hs).mem_nhds (show (z,r) ∈ U ×ˢ s from ⟨hz,hr⟩))
    exact deriv_horizontal (ha.differentiableAt (by simp))
      ((hfc r hr).differentiableAt (ho.mem_nhds hz)) w
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z)
  have htot := (hd.hasFDerivAt.comp z hp).clm_apply
    (hasFDerivAt_const ((0:ℂ),(1:ℝ)) z)
  have he : HasDerivAt (fun w => transversePartial f (w,t))
      (fderiv ℝ (fderiv ℝ f) (z,t) (0,1) (1,0)) z := by
    apply hasDerivAt_iff_hasFDerivAt.mpr
    apply hasFDerivAt_of_restrictScalars ℝ (htot.congr_of_eventuallyEq ?_)
    · apply ContinuousLinearMap.ext
      intro w
      simpa using (hlinear w).symm
    · filter_upwards [ho.mem_nhds hz] with w hw
      have ha := hf.contDiffAt ((ho.prod hs).mem_nhds (show (w,t) ∈ U ×ˢ s from ⟨hw,ht⟩))
      exact (deriv_vertical (ha.differentiableAt (by simp))).deriv
  exact he.differentiableAt.differentiableWithinAt

private def rawSlice (f u : ℂ × ℝ → ℂ) (j : ℕ) (p : ℂ × ℝ) : ℂ :=
  transverseDeriv (fun r => f (p.1,r)) (fun r => u (p.1,r)) j p.2

private theorem rawSlice_regular (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s)) (hu : ContDiffOn ℝ ∞ u (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (huc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => u (z,t)) U)
    (hn : ∀ z ∈ U, ∀ t ∈ s, deriv (fun r => f (z,r)) t ≠ 0) (j : ℕ) :
    ContDiffOn ℝ ∞ (rawSlice f u j) (U ×ˢ s) ∧
      ∀ t ∈ s, DifferentiableOn ℂ (fun z => rawSlice f u j (z,t)) U := by
  induction j with
  | zero => exact ⟨hu,huc⟩
  | succ j ih =>
    have hn' : ∀ p ∈ U ×ˢ s, transversePartial f p ≠ 0 :=
      fun p hp => hn p.1 hp.1 p.2 hp.2
    have he : rawSlice f u (j+1) = fun p =>
        (transversePartial f p)⁻¹ * transversePartial (rawSlice f u j) p := by
      funext p
      rfl
    rw [he]
    refine ⟨((transversePartial_smooth ho hs hf).inv hn').mul
      (transversePartial_smooth ho hs ih.1),?_⟩
    intro r hr
    exact ((transversePartial_holomorphic ho hs hf hfc hr).inv (fun z hz => hn z hz r hr)).mul
      (transversePartial_holomorphic ho hs ih.1 ih.2 hr)

theorem movingJet_joint_smooth (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s)) (hu : ContDiffOn ℝ ∞ u (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (huc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => u (z,t)) U)
    (hn : ∀ z ∈ U, ∀ t ∈ s, deriv (fun r => f (z,r)) t ≠ 0) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℝ =>
      movingJet (fun r => f (p.1,r)) (fun r => u (p.1,r)) j p.2) (U ×ˢ s) :=
  (rawSlice_regular ho hs hf hu hfc huc hn j).1.div_const _

theorem movingJet_holomorphic (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s)) (hu : ContDiffOn ℝ ∞ u (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (huc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => u (z,t)) U)
    (hn : ∀ z ∈ U, ∀ t ∈ s, deriv (fun r => f (z,r)) t ≠ 0) (j : ℕ) (ht : t ∈ s) :
    DifferentiableOn ℂ (fun z => movingJet (fun r => f (z,r)) (fun r => u (z,r)) j t) U :=
  ((rawSlice_regular ho hs hf hu hfc huc hn j).2 t ht).div_const _

/-- The actual plaque slope ∂z f, before extension in the vertical coordinate. -/
def plaqueSlope (f : ℂ × ℝ → ℂ) (p : ℂ × ℝ) : ℂ := deriv (fun w => f (w,p.2)) p.1

theorem plaqueSlope_smooth (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U) :
    ContDiffOn ℝ ∞ (plaqueSlope f) (U ×ˢ s) := by
  have hd := hf.fderiv_of_isOpen (ho.prod hs) (m := ∞) le_rfl
  apply (hd.clm_apply (contDiffOn_const (c := ((1:ℂ),(0:ℝ))))).congr
  rintro ⟨z,t⟩ h
  have hfr := (hf.contDiffAt ((ho.prod hs).mem_nhds h)).differentiableAt (by simp)
  have hc := (hfc t h.2).differentiableAt (ho.mem_nhds h.1)
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z)
  have he := (hfr.hasFDerivAt.comp z hp).unique (hc.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have he1 : fderiv ℝ f (z,t) (1,0) = (1:ℂ) * deriv (fun w => f (w,t)) z :=
    DFunLike.congr_fun he 1
  rw [one_mul] at he1
  exact he1.symm

theorem plaqueSlope_holomorphic (ho : IsOpen U)
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U) (ht : t ∈ s) :
    DifferentiableOn ℂ (fun z => plaqueSlope f (z,t)) U :=
  (hfc t ht).deriv ho

/-- At every center, the coefficients in (7.3) are holomorphic in z. -/
theorem graphJet_holomorphic (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (hn : ∀ z ∈ U, ∀ t ∈ s, deriv (fun r => f (z,r)) t ≠ 0) (j : ℕ) (ht : t ∈ s) :
    DifferentiableOn ℂ (fun z =>
      movingJet (fun r => f (z,r)) (fun r => plaqueSlope f (z,r)) j t) U :=
  movingJet_holomorphic ho hs hf (plaqueSlope_smooth ho hs hf hfc) hfc
    (fun _ hr => plaqueSlope_holomorphic ho hfc hr) hn j ht

theorem graphJet_transport (ho : IsOpen U) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f (U ×ˢ s))
    (hfc : ∀ t ∈ s, DifferentiableOn ℂ (fun z => f (z,t)) U)
    (hn : ∀ z ∈ U, ∀ t ∈ s, deriv (fun r => f (z,r)) t ≠ 0) (hz : z ∈ U) :
    Transport s (fun r => f (z,r)) (deriv (fun r => f (z,r)))
      (movingJet (fun r => f (z,r)) (fun r => plaqueSlope f (z,r))) := by
  have hi : ContDiffOn ℝ ∞ (fun r : ℝ => (z,r)) s :=
    contDiffOn_const.prodMk contDiffOn_id
  have hm : MapsTo (fun r : ℝ => (z,r)) s (U ×ˢ s) := fun _ hr => ⟨hz,hr⟩
  exact movingJet_transport hs (hf.comp hi hm)
    ((plaqueSlope_smooth ho hs hf hfc).comp hi hm) (hn z hz)

theorem graphJet_zero_center (ho : IsOpen U) (hflat : ∀ z ∈ U, f (z,0) = 0) (hz : z ∈ U) :
    movingJet (fun r => f (z,r)) (fun r => plaqueSlope f (z,r)) 0 0 = 0 := by
  rw [movingJet_zero,plaqueSlope]
  have h : (fun w => f (w,0)) =ᶠ[𝓝 z] (fun _ => 0) :=
    (ho.eventually_mem hz).mono hflat
  simpa using h.deriv_eq

end Levi.Jets
