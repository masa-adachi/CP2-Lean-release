import Levi.PencilRegular

/-!
# Ordinary and exceptional branches at the distinguished parameter

The data at t = 0 are individual simple points. The holomorphic
continuations are produced by the implicit function theorem. The
exceptional branch is treated in the inverse fiber coordinate u.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology
open scoped ContDiff

variable {d : ℕ} {F : Form d} {V : ℂ × ℂ → ℝ}

theorem finite_hol (F : Form d) (p : ℂ × ℂ) (j : Fin 3) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => F.A ![1,x.1,x.2] j) p := by
  apply (F.analytic j _).comp (f := fun x : ℂ × ℂ => ![1,x.1,x.2])
  refine AnalyticAt.pi (f := fun i (x : ℂ × ℂ) => ![1,x.1,x.2] i) ?_
  intro i
  match i with
  | 0 => exact analyticAt_const
  | 1 => exact analyticAt_fst
  | 2 => exact analyticAt_snd

theorem centered_hol (F : Form d) (p : ℂ × ℂ) (j : Fin 3) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => F.A ![x.1,x.2,1] j) p := by
  apply (F.analytic j _).comp (f := fun x : ℂ × ℂ => ![x.1,x.2,1])
  refine AnalyticAt.pi (f := fun i (x : ℂ × ℂ) => ![x.1,x.2,1] i) ?_
  intro i
  match i with
  | 0 => exact analyticAt_fst
  | 1 => exact analyticAt_snd
  | 2 => exact analyticAt_const

theorem root_germ {P : ℂ × ℂ → ℂ} {z w : ℂ} (ha : AnalyticAt ℂ P (z,w))
    (he : P (z,w) = 0) (hn : fderiv ℂ P (z,w) (0,1) ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s z ∧ s z = w ∧
      (∀ᶠ t in 𝓝 z, P (t,s t) = 0 ∧ fderiv ℂ P (t,s t) (0,1) ≠ 0) ∧
      (∀ᶠ p in 𝓝 (z,w), P p = 0 → p.2 = s p.1) := by
  let a := (z,w)
  let T := fun p : ℂ × ℂ => p + a
  have ht : AnalyticAt ℂ T 0 := analyticAt_id.add analyticAt_const
  have hT : T 0 = (z,w) := zero_add _
  have hP : AnalyticAt ℂ (P ∘ T) 0 := (hT.symm ▸ ha : AnalyticAt ℂ P (T 0)).comp ht
  have hh : fderiv ℂ (P ∘ T) 0 (0,1) ≠ 0 := by
    rw [fderiv_comp _ (hT.symm ▸ ha.differentiableAt) ht.differentiableAt,
      hT,ContinuousLinearMap.comp_apply, show fderiv ℂ T 0 = _ from
      ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ × ℂ)).add_const a).fderiv]
    exact hn
  obtain ⟨b,hb,h₀,hr,hu⟩ := simple_branch hP (by rw [Function.comp_apply,hT,he]) hh
  let s := fun t => b (t-z) + w
  have hs : AnalyticAt ℂ s z :=
    ((show AnalyticAt ℂ b (z-z) by simpa using hb).comp
      (f := fun t => t-z) (analyticAt_id.sub analyticAt_const)).add analyticAt_const
  have hz : s z = w := by simp [s,h₀]
  refine ⟨s,hs,hz,?_,?_⟩
  · have ht' : Tendsto (fun t => t-z) (𝓝 z) (𝓝 0) := by
      simpa using ((tendsto_id : Tendsto (fun t => t) (𝓝 z) (𝓝 z)).sub_const z)
    have hg : Tendsto (fun t => (t,s t)) (𝓝 z) (𝓝 (z,w)) := by
      simpa [hz] using (continuousAt_id.prodMk hs.continuousAt).tendsto
    have hn' := (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
      ha.fderiv).continuousAt.eventually_ne hn
    filter_upwards [ht'.eventually hr,hg.eventually hn'] with t ht₀ ht₁
    exact ⟨by simpa [s,T,a,Function.comp_def] using ht₀,ht₁⟩
  · have hl : Tendsto (fun p => p - a) (𝓝 (z,w)) (𝓝 0) := by
      simpa [a] using ((tendsto_id : Tendsto (fun t => t) (𝓝 (z,w)) (𝓝 (z,w))).sub_const a)
    filter_upwards [hl.eventually hu] with p hp
    intro h
    have h' := hp (by simpa [T] using h)
    exact (sub_eq_iff_eq_add.mp h')

theorem AtCenter.simple_pencil (h : AtCenter F) :
    ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.2 ≠ 0 → pencilP F.A p = 0 →
      fderiv ℂ (pencilP F.A) p (0,1) ≠ 0 := by
  let A := centerA F.A
  let C := centerC F.A
  let P := vertical A C
  have hA : AnalyticAt ℂ A 0 := centered_hol F 0 0
  have hC : AnalyticAt ℂ C 0 := centered_hol F 0 1
  have ha : AnalyticAt ℂ P 0 :=
    vertical_analytic (by simpa using hA) (by simpa using hC)
  have hn : fderiv ℂ P 0 (0,1) ≠ 0 := by
    simpa [P,vertical_fderiv_zero hA hC,A] using h.simple
  have hn' := (((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp
    ha.fderiv).continuousAt.eventually_ne hn
  filter_upwards [hn',ha.eventually_analyticAt] with p hp hP
  intro hu he
  let g := fun q : ℂ × ℂ => q.2⁻¹ ^ (d+2)
  have hg : AnalyticAt ℂ g p := (analyticAt_snd.inv hu).pow _
  have hid : pencilP F.A =ᶠ[𝓝 p] fun q => g q * P q :=
    (continuousAt_snd.eventually_ne hu).mono fun _ hq =>
      (homogeneous_transition F.hom F.radial hq).1
  have hgn : g p ≠ 0 := pow_ne_zero _ (inv_ne_zero hu)
  have hz := (mul_eq_zero.mp (hid.self_of_nhds.symm.trans he)).resolve_left hgn
  rw [hid.fderiv_eq,fderiv_mul hg.differentiableAt hP.differentiableAt]
  simpa [hz] using mul_ne_zero hgn (show fderiv ℂ P p (0,1) ≠ 0 from hp)

/-- C¹ is enough for continuity of each ordinary contribution near
the exceptional parameter. No parameter derivative of the PDE is used. -/
theorem frame_continuous {G : MetricFamily} {p : ℂ × ℂ} (hp : AnalyticAt ℂ G.P p)
    (hq : AnalyticAt ℂ G.Q p) (hu : ContDiffAt ℝ 1 G.U p)
    (hn : fderiv ℂ G.P p (0,1) ≠ 0) : ContinuousAt (frameCoeff G.P G.Q G.U) p := by
  have dh {A : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ A p) (v : ℂ × ℂ) :
      ContinuousAt (fun t => fderiv ℂ A t v) p :=
    (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv).continuousAt
  have hd : ContDiffAt ℝ 0 (fderiv ℝ G.U) p := hu.fderiv_right (by simp)
  have hv (v : ℂ × ℂ) : ContinuousAt (fun q => (fderiv ℝ G.U q v : ℂ)) p :=
    Complex.continuous_ofReal.continuousAt.comp
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt).comp hd.continuousAt)
  have hm : ContinuousAt (metricDerivative G.U) p :=
    ((hv (0,1)).sub ((hv (0,Complex.I)).const_mul _)).div_const _
  exact (((hq.continuousAt.const_mul 2).mul (hm.pow 2)).sub
    ((((dh hp (1,0)).sub (dh hq (0,1))).const_mul 2).mul hm)).div (dh hp (0,1)) hn

end Levi.ConePencil
