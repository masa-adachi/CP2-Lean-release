import Levi.EuclideanGraph

/-!
# Euclidean calculus on the projective cone

The trace uses the six real Cartesian axes even though the ambient
norm on the product of the three complex coordinates is the max norm.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Filter Topology Levi.Transverse
open scoped ContDiff

abbrev Ax := Fin 3 ⊕ Fin 3

def unitA : Ax → Vec :=
  Sum.elim (fun j => Pi.single j 1) (fun j => Pi.single j Complex.I)

def coordA : Ax → Vec →L[ℝ] ℝ :=
  Sum.elim (fun j => Complex.reCLM.comp (ContinuousLinearMap.proj j : Vec →L[ℝ] ℂ))
    (fun j => Complex.imCLM.comp (ContinuousLinearMap.proj j : Vec →L[ℝ] ℂ))

theorem sum_axes (v : Vec) : (∑ i : Ax, coordA i v • unitA i) = v := by
  funext j
  simp [Fintype.sum_sum_type,Finset.sum_apply,coordA,unitA,Pi.single_apply,Complex.real_smul]

theorem coord_le (i : Ax) (x : Vec) : |coordA i x| ≤ ‖x‖ := by
  rcases i with j | j
  · exact (Complex.abs_re_le_norm (x j)).trans (norm_le_pi_norm x j)
  · exact (Complex.abs_im_le_norm (x j)).trans (norm_le_pi_norm x j)

theorem coordA_unitA (i j : Ax) : coordA i (unitA j) = if i = j then 1 else 0 := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp [coordA,unitA,Pi.single_apply,apply_ite]

theorem weight_axes (x : Vec) : weight x = ∑ i : Ax, coordA i x * coordA i x := by
  simp [weight,Complex.sq_norm,Complex.normSq_apply,Fintype.sum_sum_type,coordA,
    Finset.sum_add_distrib]

theorem weight_along (i : Ax) (x : Vec) : along (unitA i) weight x = 2 * coordA i x := by
  have hd (j : Ax) := (coordA j).hasFDerivAt (x := x)
  have he := HasFDerivAt.sum (u := Finset.univ) (fun j _ => (hd j).mul (hd j))
  rw [along,funext weight_axes,he.fderiv]
  rw [ContinuousLinearMap.sum_apply,Finset.sum_eq_single i]
  · simp [coordA_unitA,two_mul]
  · intro j _ hji
    simp [coordA_unitA,hji]
  · simp

variable {f : Vec → ℝ} {x : Vec}

theorem contDiff_along (hf : ContDiff ℝ ∞ f) (a : Vec) : ContDiff ℝ ∞ (along a f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem along_comm (hf : ContDiff ℝ ∞ f) (a b : Vec) :
    along a (along b f) = along b (along a f) := by
  funext y
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y
  have hd' (u v : Vec) : along u (along v f) y = fderiv ℝ (fderiv ℝ f) y u v := by
    unfold along
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
    simp
  rw [hd',hd']
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr le_top) _ _

private theorem axis_first (j : Fin 3) (z a : ℂ)
    (hf : DifferentiableAt ℝ f (axis x j z)) :
    fderiv ℝ (f ∘ axis x j) z a = along (a • (Pi.single j 1 : Vec)) f (axis x j z) :=
  DFunLike.congr_fun (hf.hasFDerivAt.comp z
    ((axis_deriv x j z).hasFDerivAt.restrictScalars ℝ)).fderiv a

private theorem axis_second (hf : ContDiffAt ℝ ∞ f x) (j : Fin 3) (a : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ (f ∘ axis x j) z a) 0 a =
      along (a • (Pi.single j 1 : Vec)) (along (a • (Pi.single j 1 : Vec)) f) x := by
  let u := a • (Pi.single j 1 : Vec)
  have ht : Tendsto (axis x j) (𝓝 0) (𝓝 x) := by
    simpa only [axis_zero] using (axis_analytic x j 0).continuousAt.tendsto
  have he : (fun z => fderiv ℝ (f ∘ axis x j) z a) =ᶠ[𝓝 0] along u f ∘ axis x j := by
    filter_upwards [ht.eventually ((hf.of_le (m := 1) (by simp)).eventually (by simp))]
      with z hz
    exact axis_first j z a (hz.differentiableAt le_rfl)
  have hd : DifferentiableAt ℝ (along u f) (axis x j 0) := by
    rw [axis_zero]
    exact ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  rw [he.fderiv_eq,axis_first j 0 a hd,axis_zero]

theorem flatLap_eq (hf : ContDiffAt ℝ ∞ f x) :
    flatLap f x = ∑ i : Ax, along (unitA i) (along (unitA i) f) x := by
  have hi (j : Fin 3) : Complex.I • (Pi.single j 1 : Vec) = Pi.single j Complex.I := by
    funext k
    simp [Pi.single_apply]
  unfold flatLap
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    simp only [planarLap,axis_second hf,hi,one_smul,unitA,Sum.elim_inl,Sum.elim_inr]

theorem contDiff_flatLap (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (flatLap f) := by
  rw [show flatLap f = fun y => ∑ i : Ax, along (unitA i) (along (unitA i) f) y from
    funext fun _ => flatLap_eq hf.contDiffAt]
  exact ContDiff.sum (f := fun i => along (unitA i) (along (unitA i) f))
    (fun _ _ => contDiff_along (contDiff_along hf _) _)

theorem flatLap_along (hf : ContDiff ℝ ∞ f) (a x : Vec) :
    flatLap (along a f) x = along a (flatLap f) x := by
  have he : flatLap f = fun y => ∑ i : Ax, along (unitA i) (along (unitA i) f) y :=
    funext fun _ => flatLap_eq hf.contDiffAt
  have hd (i : Ax) := (contDiff_along (contDiff_along hf (unitA i))
    (unitA i)).differentiable (by simp) x
  rw [flatLap_eq (contDiff_along hf a).contDiffAt,he]
  conv_rhs =>
    rw [along,fderiv_sum (fun i _ => hd i),ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [along_comm hf (unitA i) a,along_comm (contDiff_along hf (unitA i)) (unitA i) a]
  rfl

end Levi.CP2.ConeMetric
