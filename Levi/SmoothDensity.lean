import Levi.Smooth
import Levi.AlgebraicObstruction

/-!
# A smooth real hypersurface is Zariski dense

Only the real hypersurface charts are used for density. The proof
descends through all derivatives of a homogeneous holomorphic equation.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology
open scoped ContDiff

private abbrev E := ℂ × ℝ × ℝ
private abbrev D := ℂ × ℂ

/-- The image of a complex-linear functional vanishing on a real
hyperplane is simultaneously contained in a real line and closed under i. -/
private theorem linear_zero (L : D →L[ℂ] ℂ) (A : E →L[ℝ] D) (hA : Function.Surjective A)
    (hz : ∀ y : E, y.2.2 = 0 → L (A y) = 0) : L = 0 := by
  let e : E := (0,0,1)
  have hr (x : D) : ∃ r : ℝ, L x = r • L (A e) := by
    obtain ⟨y,rfl⟩ := hA x
    have he := hz (y - y.2.2 • e) (by simp [e])
    rw [map_sub, map_smul, map_sub, L.map_smul_of_tower, sub_eq_zero] at he
    exact ⟨_, he⟩
  have he : L (A e) = 0 := by
    obtain ⟨r,h⟩ := hr (Complex.I • A e)
    rw [map_smul, smul_eq_mul, Complex.real_smul] at h
    by_contra hn
    have hi := congrArg Complex.im (mul_right_cancel₀ hn h)
    simp at hi
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨r,h⟩ := hr x
  rw [h, he, smul_zero]
  rfl

private theorem hypersurface_zero {a : E → D} {b : D → E}
    (ha : DifferentiableAt ℝ a 0) (hb : DifferentiableAt ℝ b (a 0))
    (h0 : b (a 0) = 0) (hinv : a ∘ b =ᶠ[𝓝 (a 0)] id)
    {f : D → ℂ} (hf : DifferentiableAt ℂ f (a 0))
    (hz : ∀ᶠ y in 𝓝 (0 : E), y.2.2 = 0 → f (a y) = 0) :
    HasFDerivAt f (0 : D →L[ℂ] ℂ) (a 0) := by
  let A := fderiv ℝ a 0
  let L := fderiv ℂ f (a 0)
  have hi : HasFDerivAt a A (b (a 0)) := by rw [h0]; exact ha.hasFDerivAt
  have he := (hi.comp _ hb.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq hinv)
  have hs : Function.Surjective A := fun x => ⟨fderiv ℝ b (a 0) x, DFunLike.congr_fun he x⟩
  have hl : L = 0 := by
    apply linear_zero L A hs
    intro y hy
    have hd : HasDerivAt (fun t : ℝ => t • y) y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
    have hc := ((hf.hasFDerivAt.restrictScalars ℝ).comp _ ha.hasFDerivAt).comp_hasDerivAt_of_eq _ hd (by simp)
    apply hc.unique
    apply (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by simpa using hd.continuousAt.tendsto
    filter_upwards [ht.eventually hz] with t h
    exact h (by simp [hy])
  rw [← hl]
  exact hf.hasFDerivAt

variable {K : Set P} {p : P} {v : Vec} {q : ℕ} {g : Vec → ℂ}

variable {U : Set P}

theorem SmoothPatch.affine_zero (S : SmoothPatch K p) (hu : U ∈ 𝓝 p) {i : Fin 3} (hi : p ∈ (chart i).source)
    (hg : Differentiable ℂ g) (hz : ∀ w ∈ cone (K ∩ U), g w = 0) :
    HasFDerivAt (g ∘ rep i) (0 : D →L[ℂ] ℂ) (chart i p) := by
  have hip : S.e 0 ∈ (chart i).source := by rwa [S.center]
  obtain ⟨ha,hb⟩ := S.smooth 0 S.src i hip
  let a := chart i ∘ S.e
  let b := S.e.symm ∘ (chart i).symm
  have h0 : b (a 0) = 0 := by
    simp only [a,b,Function.comp_apply,(chart i).left_inv hip,S.e.left_inv S.src]
  have inv : a ∘ b =ᶠ[𝓝 (a 0)] id := by
    have ht : ∀ᶠ z in 𝓝 (a 0), (chart i).symm z ∈ S.e.target :=
      ((chart i).continuousAt_symm ((chart i).map_source hip)).preimage_mem_nhds
        (S.e.open_target.mem_nhds (by rw [(chart i).left_inv hip]; exact S.e.map_source S.src))
    filter_upwards [ht,(chart i).eventually_right_inverse ((chart i).map_source hip)] with z h h'
    exact (congrArg (chart i) (S.e.right_inv h)).trans h'
  rw [← S.center]
  apply hypersurface_zero (a := a) (b := b) (ha.differentiableAt (by simp))
    (hb.differentiableAt (by simp)) h0 inv
    ((hg _).comp _ (rep_analytic _ _).differentiableAt)
  have hm := (S.e.continuousAt S.src).preimage_mem_nhds ((chart i).open_source.mem_nhds hip)
  have ht := (S.e.continuousAt S.src).preimage_mem_nhds (show U ∈ 𝓝 (S.e 0) by rwa [S.center])
  filter_upwards [hm,S.e.open_source.mem_nhds S.src,ht] with y hy hs hyu he
  apply hz _
  refine ⟨rep_ne i _, ?_⟩
  change (chart i).symm (chart i (S.e y)) ∈ K ∩ U
  rw [(chart i).left_inv (show S.e y ∈ (chart i).source from hy)]
  exact ⟨(S.flat y hs).mpr he,hyu⟩

theorem SmoothLeviFlat.derivative_zero (h : SmoothLeviFlat K) (ho : IsOpen U) (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) w, g (c • w) = c ^ q * g w)
    (hz : ∀ w ∈ cone (K ∩ U), g w = 0) (hv : v ∈ cone (K ∩ U)) : fderiv ℂ g v = 0 := by
  obtain ⟨hn,hp⟩ := hv
  obtain ⟨S⟩ := h.patches _ hp.1
  obtain ⟨i,hi⟩ := chart_cover (CP2.mk v hn)
  have hvi := (chart_mem_iff hn).mp hi
  let b : Vec → D := fun w => (w (i+1) / w i, w (i+2) / w i)
  have hdif (j : Fin 3) : AnalyticAt ℂ (fun w : Vec => w j) v :=
    (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _
  have hb : DifferentiableAt ℂ b v :=
    (((hdif (i+1)).div (hdif i) hvi).prod ((hdif (i+2)).div (hdif i) hvi)).differentiableAt
  have he (w : Vec) (hw : w i ≠ 0) : rep i (b w) = (w i)⁻¹ • w := by
    have hnw := nonzero_of_coord hw
    have hh := rep_lift (p := CP2.mk w hnw) (i := i) ((chart_mem_iff hnw).mpr hw)
    change rep i (chart i (CP2.mk w hnw)) = _ at hh
    rw [chart_mk] at hh
    refine hh.trans ?_
    funext j
    rw [lift_mk,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have hh := S.affine_zero (ho.mem_nhds hp.2) hi hg hz
  rw [chart_mk] at hh
  have hd := ((hdif i).differentiableAt.pow q).hasFDerivAt.mul (hh.comp v hb.hasFDerivAt)
  have eq : g =ᶠ[𝓝 v] (fun y : Vec => y i ^ q * (g ∘ rep i ∘ b) y) := by
    filter_upwards [(continuous_apply i).continuousAt.eventually_ne hvi] with w hw
    simp only [Function.comp_apply, he w hw, hom, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero q hw), one_mul]
  have hh' := (hd.congr_of_eventuallyEq eq).fderiv
  change fderiv ℂ g v = _ at hh'
  rw [hh']
  apply ContinuousLinearMap.ext
  intro u
  simp [Function.comp_def, he v hvi, hom, hz v ⟨hn,hp⟩]

/-- No nonzero complex homogeneous polynomial can vanish on any nonempty open part of K. -/
theorem SmoothLeviFlat.dense_open (h : SmoothLeviFlat K) (ho : IsOpen U)
    (hne : (K ∩ U).Nonempty) : DenseCone (K ∩ U) := by
  intro n
  induction n with
  | zero =>
    intro f hf hom hz w
    have hd {v} (hv : v ∈ cone (K ∩ U)) := h.derivative_zero ho hf hom hz hv
    obtain ⟨u,hu⟩ := cone_nonempty hne
    have ha := Levi.EntirePolynomial.analyticAt f hf hom
    have hgrad : grad f w = grad f u := by
      have h₁ := grad_hom ha hom 0 w
      have h₂ := grad_hom ha hom 0 u
      simp only [zero_smul, pow_zero, one_smul] at h₁ h₂
      exact h₁.symm.trans h₂
    have he := grad_euler ha hom w
    rw [hgrad] at he
    simp [grad, hd hu] at he
    exact he.symm
  | succ n ih =>
    intro f hf hom hz w
    have hd {v} (hv : v ∈ cone (K ∩ U)) := h.derivative_zero ho hf hom hz hv
    have ha := Levi.EntirePolynomial.analyticAt f hf hom
    have he (j : Fin 3) : grad f w j = 0 := by
      apply ih (fun u => grad f u j) (differentiable_pi.mp (grad_diff ha) j)
        (fun c u => congrFun (grad_hom ha hom c u) j) _ w
      intro u hu
      simp [grad,hd hu]
    have he' := grad_euler ha hom w
    simp only [he,zero_mul,Finset.sum_const_zero] at he'
    exact (mul_eq_zero.mp he'.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem SmoothLeviFlat.dense_cone (h : SmoothLeviFlat K) : DenseCone K := by
  simpa only [inter_univ] using h.dense_open isOpen_univ (by simpa only [inter_univ] using h.nonempty)

end Levi.CP2
