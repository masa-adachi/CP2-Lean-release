import Levi.PencilVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# One parameter derivative suffices for the variation of a cone metric

The regularity in §3 gives a continuous first derivative in the base
coordinate, together with its spatial derivatives. Here the mixed
partials in (6) are computed without any second derivative in the base
coordinate. For each real base direction we differentiate the difference
quotients on a fiber, then pass to the limit. Strict differentiability of
the fiber gradient provides the required uniformity.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Complex Asymptotics
open scoped ComplexConjugate ContDiff

/-- Joint C¹ regularity of a function and its fiber gradient. -/
structure MixedRegular (f : ℂ × ℂ → ℂ) (z w : ℂ) : Prop where
  smooth : ContDiffAt ℝ 1 f (z,w)
  vertical : ContDiffAt ℝ 1 (fun x : ℂ × ℂ => fderiv ℝ (fun v => f (x.1,v)) x.2) (z,w)

variable {z w : ℂ} {p : ℂ × ℂ → ℂ} {u : ℂ × ℂ → ℝ}

private def vfield (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :=
  fderiv ℝ (fun v => f (x.1,v)) x.2

private abbrev quotFilter (w : ℂ) := (𝓝[≠] (0:ℝ)) ×ˢ (𝓝 w)

private theorem quot_points (z w a : ℂ) :
    Tendsto (fun i : ℝ × ℂ => (z + i.1 • a, i.2)) (quotFilter w) (𝓝 (z,w)) ∧
    Tendsto (fun i : ℝ × ℂ => (z, i.2)) (quotFilter w) (𝓝 (z,w)) := by
  have hfst : Tendsto Prod.fst (quotFilter w) (𝓝 (0:ℝ)) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hsnd : Tendsto Prod.snd (quotFilter w) (𝓝 w) := tendsto_snd
  exact ⟨by simpa using (tendsto_const_nhds (x := z) |>.add (hfst.smul_const a)).prodMk_nhds hsnd,
    tendsto_const_nhds.prodMk_nhds hsnd⟩

private theorem quotient_gradient (h : MixedRegular p z w) (a : ℂ) :
    TendstoUniformlyOnFilter
      (fun t : ℝ => fun v : ℂ => t⁻¹ • (vfield p (z + t • a, v) - vfield p (z,v)))
      (fun _ => fderiv ℝ (vfield p) (z,w) (a,0)) (𝓝[≠] (0:ℝ)) (𝓝 w) := by
  let x := fun i : ℝ × ℂ => (z + i.1 • a, i.2)
  let y := fun i : ℝ × ℂ => (z,i.2)
  have hxy : Tendsto (fun i => (x i, y i)) (quotFilter w) (𝓝 ((z,w),(z,w))) :=
    (quot_points z w a).1.prodMk_nhds (quot_points z w a).2
  have hd : HasStrictFDerivAt (vfield p) (fderiv ℝ (vfield p) (z,w)) (z,w) :=
    h.vertical.hasStrictFDerivAt le_rfl
  have he (i : ℝ × ℂ) : x i - y i = i.1 • (a,(0:ℂ)) := by
    ext <;> simp [x,y]
  have ho : (fun i => x i - y i) =O[quotFilter w] (fun i => i.1) := by
    apply IsBigO.of_bound ‖(a,(0:ℂ))‖
    filter_upwards with i
    rw [he, norm_smul, mul_comm]
  have ht := ((hd.isLittleO.comp_tendsto hxy).trans_isBigO ho).tendsto_inv_smul_nhds_zero
  apply Metric.tendstoUniformlyOnFilter_iff.mpr
  intro ε hε
  have hn : ∀ᶠ i in quotFilter w, i.1 ≠ 0 := tendsto_fst.eventually self_mem_nhdsWithin
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε, hn] with i hi hi0
  change dist (i.1⁻¹ • (vfield p (x i) - vfield p (y i) -
    fderiv ℝ (vfield p) (z,w) (x i - y i))) 0 < ε at hi
  rw [dist_zero_right, he, map_smul, smul_sub, inv_smul_smul₀ hi0] at hi
  rw [dist_comm, dist_eq_norm]
  exact hi

/-- Interchange a single base direction and the full fiber derivative. -/
private theorem interchange (h : MixedRegular p z w) (a : ℂ) :
    HasFDerivAt (fun v => fderiv ℝ (fun t => p (t,v)) z a)
      (fderiv ℝ (vfield p) (z,w) (a,0)) w := by
  let quotient := fun t : ℝ => fun v : ℂ => t⁻¹ • (p (z + t • a, v) - p (z,v))
  apply hasFDerivAt_of_tendstoUniformlyOnFilter (f := quotient) (quotient_gradient h a)
  · obtain ⟨hx,hy⟩ := quot_points z w a
    have hd := h.smooth.eventually (by simp)
    filter_upwards [hx.eventually hd, hy.eventually hd] with i hi hj
    have hv := (hasFDerivAt_const (𝕜 := ℝ) (z + i.1 • a) i.2).prodMk (hasFDerivAt_id i.2)
    have hw := (hasFDerivAt_const (𝕜 := ℝ) z i.2).prodMk (hasFDerivAt_id i.2)
    have hA : DifferentiableAt ℝ (fun v => p (z + i.1 • a, v)) i.2 :=
      (hi.differentiableAt le_rfl).comp i.2 hv.differentiableAt
    have hB : DifferentiableAt ℝ (fun v => p (z,v)) i.2 :=
      (hj.differentiableAt le_rfl).comp i.2 hw.differentiableAt
    exact (hA.hasFDerivAt.sub hB.hasFDerivAt).const_smul i.1⁻¹
  · have hv := (hasFDerivAt_const (𝕜 := ℝ) z w).prodMk (hasFDerivAt_id w)
    filter_upwards [hv.continuousAt.tendsto.eventually (h.smooth.eventually (by simp))] with v hv'
    have ht := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const v z)
    have hA : DifferentiableAt ℝ (fun t => p (t,v)) z :=
      (hv'.differentiableAt le_rfl).comp z ht.differentiableAt
    have he : HasDerivAt (fun t : ℝ => z + t • a) a 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add z)
    have hq := hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 he (by simp)
    simpa [quotient, Function.comp_def] using hq.tendsto_slope_zero

private theorem fixed_apply (h : MixedRegular p z w) (a : ℂ) :
    DifferentiableAt ℝ (fun t => vfield p (t,w) a) z ∧
      ∀ b, fderiv ℝ (fun t => vfield p (t,w) a) z b =
        fderiv ℝ (vfield p) (z,w) (b,0) a := by
  have hd : DifferentiableAt ℝ (vfield p) (z,w) := h.vertical.differentiableAt le_rfl
  have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const w z)
  have he := (hd.hasFDerivAt.comp z hp).clm_apply (hasFDerivAt_const a z)
  refine ⟨he.differentiableAt, fun b => ?_⟩
  simp only [Function.comp_def, id_eq] at he
  rw [he.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero, zero_add]
  rfl

private def wir (k : ℂ) (f : ℂ → ℂ) (x : ℂ) :=
  (fderiv ℝ f x 1 + k * fderiv ℝ f x I) / 2

private theorem wir_neg : wir (-I) = dz := by
  funext f z
  simp [wir, dz, sub_eq_add_neg]

private theorem diff_pair {x : ℂ} {f g : ℂ → ℂ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (k : ℂ) :
    DifferentiableAt ℝ (fun a => (f a + k * g a) / 2) x ∧
      ∀ b, fderiv ℝ (fun a => (f a + k * g a) / 2) x b =
        (fderiv ℝ f x b + k * fderiv ℝ g x b) / 2 := by
  simp only [div_eq_mul_inv]
  refine ⟨(hf.add (hg.const_mul k)).mul_const _, fun b => ?_⟩
  simp only [fderiv_mul_const (hf.add (hg.const_mul k)), fderiv_add hf (hg.const_mul k),
    fderiv_const_mul hg, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul]
  ring

private theorem base_pair (h : MixedRegular p z w) (k : ℂ) :
    DifferentiableAt ℝ (fun v => wir k (fun t => p (t,v)) z) w ∧
      ∀ b, fderiv ℝ (fun v => wir k (fun t => p (t,v)) z) w b =
        (fderiv ℝ (vfield p) (z,w) (1,0) b + k * fderiv ℝ (vfield p) (z,w) (I,0) b) / 2 := by
  obtain ⟨hd,he⟩ := diff_pair (interchange h 1).differentiableAt
    (interchange h I).differentiableAt k
  refine ⟨hd, fun b => ?_⟩
  rw [(interchange h 1).fderiv, (interchange h I).fderiv] at he
  exact he b

private theorem fiber_pair (h : MixedRegular p z w) (k : ℂ) :
    DifferentiableAt ℝ (fun t => wir k (fun v => p (t,v)) w) z ∧
      ∀ b, fderiv ℝ (fun t => wir k (fun v => p (t,v)) w) z b =
        (fderiv ℝ (vfield p) (z,w) (b,0) 1 + k * fderiv ℝ (vfield p) (z,w) (b,0) I) / 2 := by
  obtain ⟨hd,he⟩ := diff_pair (fixed_apply h 1).1 (fixed_apply h I).1 k
  refine ⟨hd, fun b => ?_⟩
  specialize he b
  rw [(fixed_apply h 1).2, (fixed_apply h I).2] at he
  exact he

private theorem wir_commute (h : MixedRegular p z w) (k l : ℂ) :
    wir l (fun a => wir k (fun b => p (b,a)) z) w =
      wir k (fun b => wir l (fun a => p (b,a)) w) z := by
  conv_lhs => rw [wir]
  conv_rhs => rw [wir]
  rw [(base_pair h k).2, (base_pair h k).2, (fiber_pair h l).2, (fiber_pair h l).2]
  ring

theorem baseU_diff_one (h : MixedRegular (fun x => (u x : ℂ)) z w) :
    DifferentiableAt ℝ (baseU u z) w := by
  have hd := (base_pair h (-I)).1
  rw [wir_neg] at hd
  exact hd

/-- The value at a simple root used in (8), now with the real-parameter
regularity of the cone equation. -/
theorem mixed_U_one (h : MixedRegular (fun x => (u x : ℂ)) z w) :
    dbar (baseU u z) w = conj (dbar (fun t => fiberU u t w) z) := by
  have hd := (fiber_pair h (-I)).1
  rw [wir_neg] at hd
  have he := wir_commute h (-I) I
  rw [wir_neg] at he
  refine he.trans ?_
  have hf : (fun t => wir I (fun b => (u (t,b) : ℂ)) w) =ᶠ[𝓝 z]
      (fun t => conj (fiberU u t w)) := by
    have hp := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const w z)
    filter_upwards [hp.continuousAt.tendsto.eventually (h.smooth.eventually (by simp))] with t ht
    have hv := (hasFDerivAt_const (𝕜 := ℝ) t w).prodMk (hasFDerivAt_id w)
    have hi := (ht.differentiableAt le_rfl).comp w hv.differentiableAt
    simpa [Function.comp_def, fiberU, show wir I = dbar by rfl] using dbar_conj hi
  exact (dz_congr hf).trans (dz_conj hd)

/-- Differentiate (3) in the base coordinate. The proof uses the
convergence of first difference quotients and only one parameter
derivative of each spatial jet. -/
theorem source_U_one (h : MixedRegular (fun x => (u x : ℂ)) z w)
    (hw : MixedRegular (fun x => fiberU u x.1 x.2) z w)
    (hp : DifferentiableAt ℂ (fun t => p (t,w)) z)
    (he : ∀ᶠ t in 𝓝 z, dbar (fiberU u t) w = ↑(‖p (t,w)‖^2 * Real.exp (2 * u (t,w)) : ℝ)) :
    DifferentiableAt ℝ (dbar (baseU u z)) w ∧
      dz (dbar (baseU u z)) w = (deriv (fun t => p (t,w)) z + 2 * p (z,w) * baseU u z w) *
        conj (p (z,w)) * exp (2 * ↑(u (z,w))) := by
  let H := fun v => dbar (fun t => fiberU u t v) z
  let K := fun t => dbar (fiberU u t) w
  have hH : DifferentiableAt ℝ H w := (base_pair hw I).1
  have hK : DifferentiableAt ℝ K z := (fiber_pair hw I).1
  have hc : dbar H w = dbar K z := wir_commute hw I I
  have hi : dbar (baseU u z) =ᶠ[𝓝 w] fun v => conj (H v) := by
    have hproj := (hasFDerivAt_const (𝕜 := ℝ) z w).prodMk (hasFDerivAt_id w)
    filter_upwards [hproj.continuousAt.tendsto.eventually (h.smooth.eventually (by simp)),
      hproj.continuousAt.tendsto.eventually (h.vertical.eventually (by simp))] with v hv hv'
    exact mixed_U_one ⟨hv,hv'⟩
  have hs : (fun t => conj (K t)) =ᶠ[𝓝 z]
      (fun t => p (t,w) * conj (p (t,w)) * exp (2 * ↑(u (t,w)))) := by
    filter_upwards [he] with t ht
    change conj (dbar (fiberU u t) w) = _
    rw [ht, conj_ofReal, source_ofReal]
  have hd : DifferentiableAt ℝ (fun t => (u (t,w) : ℂ)) z :=
    (h.smooth.differentiableAt le_rfl).comp (f := fun t => (t,w)) (g := fun x => (u x : ℂ)) z
      (differentiableAt_id.prodMk (differentiableAt_const w))
  refine ⟨((conjCLE.hasFDerivAt.comp w hH.hasFDerivAt).congr_of_eventuallyEq hi).differentiableAt,
    ?_⟩
  rw [dz_congr hi, dz_conj hH, hc, ← dz_conj hK, dz_congr hs]
  exact dz_source hp hd


/-- Joint C² regularity is a convenient sufficient condition. -/
theorem MixedRegular.of_contDiffAt (h : ContDiffAt ℝ 2 p (z,w)) :
    MixedRegular p z w := by
  refine ⟨h.of_le (by norm_num), ?_⟩
  have hd := (h.fderiv_right (m := 1) (by norm_num)).clm_comp
    (contDiffAt_const (c := ContinuousLinearMap.inr ℝ ℂ ℂ))
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.eventually (by simp)] with x hx
  have hp := (hasFDerivAt_const (𝕜 := ℝ) x.1 x.2).prodMk (hasFDerivAt_id x.2)
  exact ((hx.differentiableAt (by norm_num)).hasFDerivAt.comp x.2 hp).fderiv

private theorem mixedRegular_ofReal (h : ContDiffAt ℝ 2 u (z,w)) :
    MixedRegular (fun x => (u x : ℂ)) z w :=
  MixedRegular.of_contDiffAt (ofRealCLM.contDiff.contDiffAt.comp (z,w) h)

theorem baseU_diff (h : ContDiffAt ℝ 2 u (z,w)) :
    DifferentiableAt ℝ (baseU u z) w :=
  baseU_diff_one (mixedRegular_ofReal h)

theorem mixed_U (h : ContDiffAt ℝ 2 u (z,w)) :
    dbar (baseU u z) w = conj (dbar (fun t => fiberU u t w) z) :=
  mixed_U_one (mixedRegular_ofReal h)

theorem source_U (h : ContDiffAt ℝ 2 u (z,w))
    (hw : ContDiffAt ℝ 2 (fun x : ℂ × ℂ => fiberU u x.1 x.2) (z,w))
    (hp : DifferentiableAt ℂ (fun t => p (t,w)) z)
    (he : ∀ᶠ t in 𝓝 z, dbar (fiberU u t) w = ↑(‖p (t,w)‖^2 * Real.exp (2 * u (t,w)) : ℝ)) :
    DifferentiableAt ℝ (dbar (baseU u z)) w ∧
      dz (dbar (baseU u z)) w = (deriv (fun t => p (t,w)) z + 2 * p (z,w) * baseU u z w) *
        conj (p (z,w)) * exp (2 * ↑(u (z,w))) := by
  exact source_U_one (mixedRegular_ofReal h) (MixedRegular.of_contDiffAt hw) hp he

end Levi.ConePencil
