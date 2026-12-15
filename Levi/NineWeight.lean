import Levi.ProjectiveTools
import Mathlib.Analysis.Analytic.Constructions

/-!
# A strictly contracting holomorphic normal factor

The evaluation of the projective infinitesimal linear maps in a local
conormal is a rank-one matrix. Its projective class remembers the point
itself. Fixing the first entry of the Hermitian pairing gives a holomorphic
scale with strict norm inequality away from the chosen point.
-/
noncomputable section
namespace Levi.CP2.Nine
open scoped ComplexConjugate


def len (N : Mat) := Real.sqrt (∑ i, ∑ j, ‖N i j‖ ^ 2)
def factor (N M : Mat) := (∑ i, ∑ j, conj (N i j) * M i j) / (len N : ℂ)
def tensor (u X : Vec) : Mat := fun i j => u i * X j

variable {N M : Mat} {X Y u v : Vec}

theorem len_nonneg (N : Mat) : 0 ≤ len N := Real.sqrt_nonneg _

theorem len_pos (hN : N ≠ 0) : 0 < len N := by
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => hN (funext h) : ¬ ∀ i, N i = 0)
  obtain ⟨j,hj⟩ := nonzero_coord hi
  apply Real.sqrt_pos_of_pos
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, by positivity⟩⟩

theorem len_smul (a : ℂ) (N : Mat) : len (a • N) = ‖a‖ * len N := by
  unfold len
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private def pair (N M : Mat) := ∑ i, ∑ j, conj (N i j) * M i j

private theorem pair_self (N : Mat) : pair N N = (len N : ℂ) ^ 2 := by
  rw [← Complex.ofReal_pow,len,Real.sq_sqrt
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [pair,Complex.sq_norm,← Complex.mul_conj,mul_comm]

private theorem pair_conj (N M : Mat) : conj (pair N M) = pair M N := by
  simp [pair,map_sum,mul_comm]

private theorem pair_smul (N M : Mat) (a : ℂ) : pair N (a • M) = a * pair N M := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm a]

private theorem pair_sub (N M R : Mat) : pair N (M - R) = pair N M - pair N R := by
  simp only [pair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem factor_self (hN : N ≠ 0) : factor N N = (len N : ℂ) := by
  change pair N N / _ = _
  rw [pair_self,sq,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (len_pos hN).ne')]

theorem norm_factor_lt (hN : N ≠ 0) (h : ∀ a : ℂ, M ≠ a • N) :
    ‖factor N M‖ < len M := by
  let a := pair N M / (len N : ℂ) ^ 2
  let R := M - a • N
  have hn : (len N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (len_pos hN).ne'
  have hr : 0 < len R := len_pos (sub_ne_zero.mpr (h a))
  have h0 : pair N R = 0 := by
    unfold R
    rw [pair_sub,pair_smul,pair_self]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
  have hs : (len M : ℂ) ^ 2 - (len R : ℂ) ^ 2 = factor N M * conj (factor N M) := by
    rw [← pair_self R,← pair_self M]
    have hp : pair R R = pair R M := by
      change pair R (M - a • N) = _
      rw [pair_sub,pair_smul,← pair_conj N R,h0,map_zero,mul_zero,sub_zero]
    rw [hp,← pair_conj M R]
    change pair M M - conj (pair M (M - a • N)) = pair N M / _ * conj (pair N M / _)
    rw [pair_sub,pair_smul,map_sub,map_mul,pair_conj,pair_conj]
    simp only [a,map_div₀,map_pow,Complex.conj_ofReal]
    ring
  rw [Complex.mul_conj,← Complex.sq_norm,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_sub] at hs
  have he := Complex.ofReal_injective hs
  nlinarith [len_nonneg M]

theorem tensor_ne (hu : u ≠ 0) (hx : X ≠ 0) : tensor u X ≠ 0 := by
  obtain ⟨i,hi⟩ := nonzero_coord hu
  obtain ⟨j,hj⟩ := nonzero_coord hx
  intro h
  exact mul_ne_zero hi hj (congrFun (congrFun h i) j)

theorem tensor_not_proportional (hx : X ≠ 0) (hy : Y ≠ 0) (hv : v ≠ 0)
    (hne : point X ≠ point Y) (a : ℂ) : tensor v Y ≠ a • tensor u X := by
  intro h
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have e : Y = (a * u i / v i) • X := by
    funext j
    have hj : v i * Y j = a * (u i * X j) := congrFun (congrFun h i) j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm (Y j),hj,mul_assoc]
  apply hne
  rw [point_eq hx,point_eq hy]
  exact (mk_eq_iff hx hy).mpr ⟨_,fun hn => hy (by rw [e,hn,zero_smul]),e⟩

theorem tensor_not_smul (hx : X ≠ 0) (hy : Y ≠ 0) (hu : u ≠ 0)
    (hne : point X ≠ point Y) (a : ℂ) : tensor u X ≠ a • tensor v Y :=
  tensor_not_proportional hy hx hu hne.symm a

theorem continuous_len : Continuous len :=
  (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp (continuous_apply i)).norm.pow 2).sqrt

theorem continuousAt_factor (hN : N ≠ 0) (M : Mat) :
    ContinuousAt (fun p : Mat × Mat => factor p.1 p.2) (N,M) := by
  have h : Continuous (fun p : Mat × Mat => pair p.1 p.2) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (Complex.continuous_conj.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  exact h.continuousAt.div (Complex.continuous_ofReal.comp
    (continuous_len.comp continuous_fst)).continuousAt (Complex.ofReal_ne_zero.mpr (len_pos hN).ne')

theorem analyticAt_factor (N M : Mat) : AnalyticAt ℂ (factor N) M := by
  change AnalyticAt ℂ (fun m => pair N m / (len N : ℂ)) M
  simp only [div_eq_mul_inv]
  apply AnalyticAt.mul _ analyticAt_const
  exact Finset.analyticAt_sum _ fun i _ => Finset.analyticAt_sum _ fun j _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt _).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => Vec) i).analyticAt M))

theorem differentiable_factor (N : Mat) : Differentiable ℂ (factor N) :=
  fun M => (analyticAt_factor N M).differentiableAt

theorem analyticAt_tensor (p : Vec × Vec) :
    AnalyticAt ℂ (fun q : Vec × Vec => tensor q.1 q.2) p :=
  AnalyticAt.pi (f := fun i (q : Vec × Vec) j => q.1 i * q.2 j) fun i =>
    AnalyticAt.pi (f := fun j (q : Vec × Vec) => q.1 i * q.2 j) fun j =>
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).analyticAt _).comp analyticAt_fst).mul
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt _).comp analyticAt_snd)

theorem differentiable_tensor : Differentiable ℂ (fun p : Vec × Vec => tensor p.1 p.2) :=
  fun p => (analyticAt_tensor p).differentiableAt

theorem continuous_tensor : Continuous (fun p : Vec × Vec => tensor p.1 p.2) :=
  differentiable_tensor.continuous

end Levi.CP2.Nine
