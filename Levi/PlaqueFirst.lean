import Levi.PlaqueEquation
import Levi.DeletedInterior
import Levi.LengthLimit
import Levi.BoxEnergyTransfer

/-!
# First energy in an adapted box, equation (5.1)

The global energy of the correction and the planar energy of the
reference error are measured in different coordinates. On a common
smaller neighborhood use the local comparison of gradient norms and
the lower bound of the squared length in terms of the disk density.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {x : P} {i : I} {Δ N : Operator}
    {u : P → ℝ} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    {d : ℕ} {F : Form d}

/-- Local comparison of the norm of the differential in box coordinates
with the given gradient norm, for arbitrary smooth germs. -/
def ControlsGradient (B : Boxes P I) (N : Operator) : Prop :=
  ∀ i x, x ∈ (B.e i).source → ∃ C : ℝ, ∀ᶠ z in 𝓝 (B.e i x), ∀ f : P → ℝ,
    SmoothScalarAt f ((B.e i).symm z) →
    ‖fderiv ℝ (fun y => f ((B.e i).symm y)) z‖ ≤ C * N f ((B.e i).symm z)

private theorem energy_square_bound {X : Type*} [NormedAddCommGroup X] (x y : X) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2).trans (by
    nlinarith only [sq_nonneg (‖x‖ - ‖y‖)])

private theorem energy_potential_bound {c ρ E r : ℝ} (hc : 0 < c) (he : c * ρ ^ 2 ≤ E) :
    (ρ * r) ^ 2 ≤ c⁻¹ * ((1 + E) * r ^ 2) := by
  rw [le_inv_mul_iff₀ hc,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he.trans (le_add_of_nonneg_left zero_le_one)) (sq_nonneg _)

private theorem first_energy_sum {Ω : Set ℂ} {V : Set (ℂ × ℂ)}
    {f g R E : ℂ × ℂ → ℝ} {C c : ℝ}
    (hV : IsOpen V) (ho : IsOpen Ω) (hb : Ω ⊆ ball (0:ℂ) 1)
    (hs : ContDiffOn ℝ 2 (fun z => f z + g z) (domain Ω V))
    (hf : ∀ z ∈ domain Ω V, DifferentiableAt ℝ f z)
    (hu : IntegrableOn (fun z => R z ^ 2 + (1 + E z) * f z ^ 2) (domain Ω V) volume)
    (hg : IntegrableOn (fun z => ‖fderiv ℝ g z‖ ^ 2 + (densityOn Ω z * g z) ^ 2)
      (domain Ω V) volume)
    (hr : ∀ z ∈ domain Ω V, ‖fderiv ℝ f z‖ ≤ C * R z)
    (hc : 0 < c) (he : ∀ z ∈ domain Ω V, c * densityOn Ω z ^ 2 ≤ E z)
    (hm : ∃ M : ℝ, ∀ z ∈ domain Ω V, |f z + g z| ≤ M) :
    FirstEnergy Ω V (fun z => f z + g z) := by
  have hD := open_domain ho hV
  have hcd := (hs.continuousOn_fderiv_of_isOpen hD (by norm_num)).norm.pow 2
  have hρ : ContinuousOn (densityOn Ω) (domain Ω V) := by
    have h1 : Ω ⊆ ball (1:ℂ) 2 := by
      intro z hz
      apply mem_ball.mpr
      refine (dist_triangle z 0 1).trans_lt ?_
      simpa using (show dist z 0 + 1 < 2 by linarith [mem_ball.mp (hb hz)])
    exact (diskDensity_continuousOn ho (unit_outside hb) h1).comp
      continuous_snd.continuousOn (fun _ h => h.2)
  have hcp := (hρ.smul hs.continuousOn).norm.pow 2
  refine ⟨?_,?_,hm⟩
  · apply ((hu.integrable.const_mul (2 * C ^ 2)).add (hg.integrable.const_mul 2)).mono'
      (hcd.aestronglyMeasurable hD.measurableSet)
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    have hd := (hs.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
    have hdz : DifferentiableAt ℝ g z := by
      simpa only [Pi.add_apply,Pi.sub_apply,add_sub_cancel_left] using hd.sub (hf z hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),fderiv_add (hf z hz) hdz]
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (hr z hz) 2
    rw [mul_pow] at h₁
    have he' := (mul_nonneg hc.le (sq_nonneg _)).trans (he z hz)
    have h₂ : 0 ≤ (1 + E z) * f z ^ 2 := by positivity
    simp only [Pi.add_apply]
    apply (energy_square_bound _ _).trans
    linarith only [h₁,mul_nonneg (sq_nonneg C) h₂,sq_nonneg (densityOn Ω z * g z)]
  · apply ((hu.integrable.const_mul (2 * c⁻¹)).add (hg.integrable.const_mul 2)).mono'
      (hcp.aestronglyMeasurable hD.measurableSet)
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply,Real.norm_eq_abs,smul_eq_mul,sq_abs,mul_add]
    have h₀ := energy_potential_bound (r := f z) hc (he z hz)
    have h₁ := mul_nonneg (inv_pos.mpr hc).le (sq_nonneg (R z))
    linarith only [h₀,h₁,sq_nonneg ‖fderiv ℝ g z‖,sq_nonneg (densityOn Ω z * f z - densityOn Ω z * g z)]


namespace Background
variable (D : Background B Δ)

theorem first_energy (h : Presents F B) (hk : B.atlas.Witness K) (hl : DiskLifting B K)
    (A : BoxPartition B K j χ) (hu : Corrected (D.initial h hk hl A) Δ N u)
    (hN : ControlsGradient B N) (hx : x ∈ K) (hi : x ∈ (B.e i).source) :
    ∃ V ∈ 𝓝 (B.e i x), IsOpen V ∧ V ⊆ (B.e i).target ∧
      FirstEnergy (offTrace B K i) V (D.plaqueQ K j χ i u) := by
  let e := B.e i
  let Ω := offTrace B K i
  let v := D.localError K j χ i
  let m := D.E (D.offset K j χ)
  let c := D.a i x / 2
  have hc : 0 < c := half_pos (D.pos i _ hi)
  obtain ⟨R,hR⟩ := hu.2.1
  obtain ⟨U,hU,_,hUt,hInt⟩ := h.pull_integrable hk hu.2.2.2 hi
  obtain ⟨hv,Z,hZ,W,hW,_,_,_,hL⟩ := D.local_energy h hk hl A hx hi
  obtain ⟨C,hC⟩ := hN i x hi
  have hlb : ∀ᶠ y in 𝓝[Kᶜ] x, c * boxDensity B K i y ^ 2 ≤ m y :=
    lower_of_density_limit (D.pos i _ hi) hk hx hi (D.length_ratio hk A hx hi)
  have hsmall : ∀ᶠ y in 𝓝[Kᶜ] x, |v y| ≤ 1 := by
    have ht := hv.abs
    rw [abs_zero] at ht
    exact ht.eventually (ge_mem_nhds zero_lt_one)
  have hto : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have hm := (e.continuousAt_symm (e.map_source hi)).tendsto
    rwa [e.left_inv hi] at hm
  have hb : ∀ᶠ z in 𝓝 (e x), z ∈ U ∧ z ∈ Z ×ˢ W ∧
      (∀ f : P → ℝ, SmoothScalarAt f (e.symm z) →
        ‖fderiv ℝ (fun y => f (e.symm y)) z‖ ≤ C * N f (e.symm z)) ∧
      (e.symm z ∈ Kᶜ → c * boxDensity B K i (e.symm z) ^ 2 ≤ m (e.symm z) ∧
        |v (e.symm z)| ≤ 1) :=
    (eventually_mem_set.mpr hU).and ((eventually_mem_set.mpr (prod_mem_nhds hZ hW)).and
      (hC.and (hto.eventually (eventually_nhdsWithin_iff.mp (hlb.and hsmall)))))
  obtain ⟨V,hV,hVo,hxV⟩ := _root_.eventually_nhds_iff.mp hb
  have ht : V ⊆ e.target := fun _ hy => hUt (hV _ hy).1
  have hsub : domain Ω V ⊆ e.target ∩ (Prod.snd ⁻¹' Ω) := fun _ hy => ⟨ht hy.1,hy.2⟩
  have coord (z) (hz : z ∈ domain Ω V) : B.t i (e.symm z) = z.2 :=
    congrArg Prod.snd (e.right_inv (ht hz.1))
  have off (z) (hz : z ∈ domain Ω V) : e.symm z ∈ Kᶜ :=
    (offTrace_iff hk.saturated (e.map_target (ht hz.1))).mp (by rw [coord z hz]; exact hz.2)
  refine ⟨V,hVo.mem_nhds hxV,hVo,ht,?_⟩
  refine first_energy_sum (f := fun z => u (e.symm z)) (g := fun z => v (e.symm z))
    (R := fun z => N u (e.symm z)) (E := fun z => m (e.symm z)) (C := C)
    hVo (transverse_open_of_witness hk i) (fun _ h => h.1) (D.smooth_plaque h hk hl A hu hsub)
    ?_ ?_ ?_ ?_ hc ?_ ?_
  · intro z hz
    have hd := h.weight_pull_box (e.map_target (ht hz.1)) (hu.1 _ (off z hz))
    rw [show B.e i (e.symm z) = z from e.right_inv (ht hz.1)] at hd
    exact hd.differentiableAt (by simp)
  · exact hInt.mono_set (fun z hz => ⟨(hV z hz.1).1,hz.2⟩)
  · exact hL.mono_set (fun z hz => ⟨(hV z hz.1).2.1.1,(hV z hz.1).2.1.2,hz.2⟩)
  · exact fun z hz => (hV z hz.1).2.2.1 _ (hu.1 _ (off z hz))
  · intro z hz
    have hz' := ((hV z hz.1).2.2.2 (off z hz)).1
    unfold boxDensity at hz'
    rw [coord z hz] at hz'
    exact hz'
  · exact ⟨R + 1,fun z hz => (abs_add_le _ _).trans (add_le_add (hR _ (off z hz))
      ((hV z hz.1).2.2.2 (off z hz)).2)⟩

end Background
end Levi.CP2
