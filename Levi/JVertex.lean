import Levi.JViability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Entry from a vertex of the coordinate triangle

At (0, 0, 1) the middle coordinate of the trajectory is asymptotic to t.
The first coordinate has derivative equal to the d-th power of the
middle one. Componentwise l'Hôpital gives the leading term t^(d+1)/(d+1).
This yields entry into the open sector without any choice of a real-valued
solution or any analyticity hypothesis on the trajectory.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology
variable {d : ℕ} {S : Set Vec}

/-- Compare a complex function with a real scale at a common zero. -/
private theorem scaled_limit {f f' : ℝ → ℂ} {g g' : ℝ → ℝ}
    (hf : ∀ᶠ x in 𝓝 (0:ℝ), HasDerivAt f (f' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x)
    (hn : ∀ᶠ x in 𝓝[>] (0:ℝ), g' x ≠ 0) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hl : Tendsto (fun t => (g' t)⁻¹ • f' t) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun t => (g t)⁻¹ • f t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hfr : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0) :=
    hf0 ▸ hf.self_of_nhds.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgr : Tendsto g (𝓝[>] (0:ℝ)) (𝓝 0) :=
    by simpa only [hg0] using (hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have h (L : ℂ →L[ℝ] ℝ) :
      Tendsto (fun t => L ((g t)⁻¹ • f t)) (𝓝[>] (0:ℝ)) (𝓝 (L 1)) := by
    have hd : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (L ∘ f) (L (f' x)) x :=
      (hf.filter_mono nhdsWithin_le_nhds).mono fun x hx =>
        L.hasFDerivAt.comp_hasDerivAt x hx
    have h0 : Tendsto (L ∘ f) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [map_zero] using ((L.continuous.tendsto 0).comp hfr)
    have hlim : Tendsto (fun t => L (f' t) / g' t) (𝓝[>] (0:ℝ)) (𝓝 (L 1)) := by
      simpa only [Function.comp_def,map_smul,smul_eq_mul,div_eq_inv_mul]
        using ((L.continuous.tendsto 1).comp hl)
    simpa only [Function.comp_def,map_smul,smul_eq_mul,div_eq_inv_mul] using
      HasDerivAt.lhopital_zero_nhdsGT hd (Eventually.of_forall hg) hn h0 hgr hlim
  have hre := (Complex.continuous_ofReal.tendsto _).comp (h Complex.reCLM)
  have him := (Complex.continuous_ofReal.tendsto _).comp (h Complex.imCLM)
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im] using
    hre.add (him.mul_const Complex.I)

/-- Dividing by a positive real scale does not change the argument. -/
private theorem angle_limit {f : ℝ → ℂ} {g : ℝ → ℝ}
    (hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < g t)
    (hl : Tendsto (fun t => (g t)⁻¹ • f t) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun t => (f t).arg) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0 := by
  have ha := (Complex.continuousAt_arg Complex.one_mem_slitPlane).tendsto.comp hl
  rw [Complex.arg_one] at ha
  refine ⟨ha.congr' ?_,?_⟩
  · filter_upwards [hpos] with t ht
    simp only [Function.comp_apply,Complex.real_smul,Complex.arg_real_mul _ (inv_pos.mpr ht)]
  · filter_upwards [hl.eventually_ne one_ne_zero] with t ht
    exact fun he => ht (by rw [he,smul_zero])

theorem sector_of_vertex_trajectory (d : ℕ) {u : ℝ → Vec}
    (h0 : u 0 = ![0,0,1]) (hu : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt u (J d (u t)) t)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), u t ∈ S) :
    ∃ r θ : Tri, (∀ i, 0 < r i) ∧ (d:ℝ) * spread θ < Real.pi / 2 ∧ vec r θ ∈ S := by
  let x := fun t : ℝ => u t 0
  let y := fun t : ℝ => u t 1
  let z := fun t : ℝ => u t 2
  have hx0 : x 0 = 0 := by unfold x; rw [h0]; rfl
  have hy0 : y 0 = 0 := by unfold y; rw [h0]; rfl
  have hz0 : z 0 = 1 := by unfold z; rw [h0]; rfl
  have hx : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (y t ^ d) t :=
    hu.mono fun _ ht => hasDerivAt_pi.mp ht 0
  have hy : HasDerivAt y 1 0 := by
    have h : HasDerivAt y (z 0 ^ d) 0 := hasDerivAt_pi.mp hu.self_of_nhds 1
    rwa [hz0,one_pow] at h
  have hz : Tendsto z (𝓝[>] (0:ℝ)) (𝓝 1) :=
    hz0 ▸ (hasDerivAt_pi.mp hu.self_of_nhds 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hyl : Tendsto (fun t : ℝ => t⁻¹ • y t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [zero_add,hy0,sub_zero] using hy.tendsto_slope_zero_right
  let g := fun t : ℝ => t^(d+1) / (↑d+1)
  have hg (t : ℝ) : HasDerivAt g (t^d) t := by
    have ht := ((hasDerivAt_id' t).pow (d+1)).div_const ((d : ℝ)+1)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,mul_one,
      mul_div_cancel_left₀ _ (by positivity : (d:ℝ)+1 ≠ 0)] using ht
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hxl : Tendsto (fun t => (g t)⁻¹ • x t) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    apply scaled_limit (f' := fun t => y t ^ d) (g' := fun t => t ^ d)
      hx hg (hpos.mono fun _ ht => pow_ne_zero _ ht.ne') hx0 (by simp [g])
    simpa only [smul_pow,inv_pow,one_pow] using hyl.pow d
  obtain ⟨hxa,hxn⟩ := angle_limit (hpos.mono fun t ht =>
    show 0 < g t from div_pos (pow_pos ht _) (by positivity)) hxl
  obtain ⟨hya,hyn⟩ := angle_limit (g := id) hpos hyl
  obtain ⟨hza,hzn⟩ := angle_limit (g := fun _ => 1) (f := z)
    (Eventually.of_forall fun _ => one_pos) (by simpa using hz)
  let A := fun (t : ℝ) (i : Fin 3) => (u t i).arg
  have hlim : Tendsto (fun t => spread (A t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [max_self,min_self,sub_zero] using
      ((hxa.max hya).max hza).sub ((hxa.min hya).min hza)
  have hsmall : (d:ℝ) * 0 < Real.pi / 2 := by rw [mul_zero]; positivity
  obtain ⟨t,ht,hxt,hyt,hzt,hst⟩ := (hm.and (hxn.and (hyn.and (hzn.and
    ((hlim.const_mul (d:ℝ)).eventually_lt_const hsmall))))).exists
  refine ⟨fun i => ‖u t i‖,A t,?_,hst,?_⟩
  · intro i
    apply norm_pos_iff.mpr
    fin_cases i
    · exact hxt
    · exact hyt
    · exact hzt
  · have he : vec (fun i => ‖u t i‖) (A t) = u t :=
      funext fun _ => Complex.norm_mul_exp_arg_mul_I _
    rwa [he]

/-- The trapped cone contains points of the open sector if it contains
the third coordinate vector. -/
theorem vertex_entry (_hd : 2 ≤ d) (hs : Trapped d S) (hv : (![0,0,1] : Vec) ∈ S) :
    ∃ r θ : Tri, (∀ i, 0 < r i) ∧ (d:ℝ) * spread θ < Real.pi / 2 ∧ vec r θ ∈ S := by
  have hn : (![0,0,1] : Vec) ≠ 0 := nonzero_of_coord (i := 2) one_ne_zero
  obtain ⟨u,h0,hu,hm⟩ := hs.viable hv hn 1
  simp only [one_smul] at hu
  exact sector_of_vertex_trajectory d h0 hu hm

end Levi.CP2.Jouanolou
