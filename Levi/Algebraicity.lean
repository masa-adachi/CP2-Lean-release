import Levi.Projective
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-!
# Algebraic containment by a finite cover of holomorphic discs

This is the dimension and vanishing-order argument for a compact complex
curve. A square grid gives (n+1)² independent homogeneous polynomials of
degree 2n. Vanishing of 4n+1 Taylor coefficients per disc is enough to
force their linear combination to vanish everywhere on the compact set.
No global equation for the curve or extension theorem is used.
-/

noncomputable section
namespace Levi.CP2

open Set Filter Metric Topology Module

/-- A finite cover by smaller discs, with larger discs still in the set.
The constants refer to the supremum norm of the local homogeneous lifts. -/
structure DiscCover (K : Set P) (ι : Type*) where
  u : ι → ℂ → Vec
  hol : ∀ i, DifferentiableOn ℂ (u i) (closedBall 0 1)
  lower : ∀ i z, ‖z‖ ≤ 1 → 1/2 ≤ ‖u i z‖
  upper : ∀ i z, ‖z‖ ≤ 1 → ‖u i z‖ ≤ 2
  inside : ∀ i z, ‖z‖ ≤ 1 → ∃ h : u i z ≠ 0, mk (u i z) h ∈ K
  cover : ∀ p ∈ K, ∃ i z, ‖z‖ ≤ 1/2 ∧ ∃ h : u i z ≠ 0, mk (u i z) h = p

namespace DiscCover

variable {K : Set P} {ι κ : Type*}

/-- Iterated divided differences, including the removable value at zero. -/
def shift (f : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => f
  | n+1 => dslope (shift f n) 0

theorem shift_hol {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (closedBall 0 1)) (n : ℕ) :
    DifferentiableOn ℂ (shift f n) (closedBall 0 1) := by
  induction n with
  | zero => exact hf
  | succ m ih =>
    exact (Complex.differentiableOn_dslope (closedBall_mem_nhds _ zero_lt_one)).mpr ih

theorem shift_factor [Fintype κ] (f : κ → ℂ → ℂ) (a : κ → ℂ) (N : ℕ)
    (zero : ∀ n < N, ∑ k, a k * shift (f k) n 0 = 0) (z : ℂ) :
    (∑ k, a k * f k z) = z ^ N * ∑ k, a k * shift (f k) N z := by
  induction N with
  | zero => simp [shift]
  | succ n ih =>
    rw [ih (fun m hm => zero m (Nat.lt_succ_of_lt hm)), pow_succ, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    have h (k : κ) : z * (a k * shift (f k) (n+1) z) =
        a k * shift (f k) n z - a k * shift (f k) n 0 := by
      rw [mul_left_comm, ← mul_sub]
      have e := sub_smul_dslope (shift (f k) n) 0 z
      simpa only [sub_zero,smul_eq_mul,shift] using congrArg (a k * ·) e
    simp only [h, Finset.sum_sub_distrib, zero n (Nat.lt_succ_self _), sub_zero]

/-- If N initial coefficients of a linear combination vanish, its norm
on the half disc is bounded by 2⁻ᴺ times its norm on the unit disc. -/
theorem half_bound [Fintype κ] (f : κ → ℂ → ℂ) (a : κ → ℂ) (N : ℕ)
    (hol : ∀ k, DifferentiableOn ℂ (f k) (closedBall 0 1))
    (zero : ∀ n < N, ∑ k, a k * shift (f k) n 0 = 0) {B : ℝ}
    (bound : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖∑ k, a k * f k z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖∑ k, a k * f k z‖ ≤ (1/2 : ℝ)^N * B := by
  let g := fun w => ∑ k, a k * shift (f k) N w
  have hg : DifferentiableOn ℂ g (closedBall 0 1) :=
    DifferentiableOn.sum fun k _ => (shift_hol (hol k) N).const_mul (a k)
  have hg' : DiffContOnCl ℂ g (ball 0 1) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ one_ne_zero]
  have hb : ∀ w ∈ frontier (ball (0 : ℂ) 1), ‖g w‖ ≤ B := by
    rw [frontier_ball _ one_ne_zero]
    intro w hw
    have eq := mem_sphere_zero_iff_norm.mp hw
    have h := bound w eq.le
    rwa [shift_factor f a N zero w, norm_mul, norm_pow, eq, one_pow, one_mul] at h
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hg' hb
    (z := z) (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.mpr (by linarith))
  rw [shift_factor f a N zero z, norm_mul, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz _) hm (norm_nonneg _) (by positivity)

/-- The linear conditions killing the first N coefficients on every disc. -/
def jets [Fintype κ] (f : ι → κ → ℂ → ℂ) (N : ℕ) :
    (κ → ℂ) →ₗ[ℂ] (ι × Fin N → ℂ) where
  toFun a x := ∑ k, a k * shift (f x.1 k) x.2.val 0
  map_add' a b := by funext x; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by funext x; simp [Finset.mul_sum, mul_assoc]

theorem kill_jets [Fintype ι] [Fintype κ] (f : ι → κ → ℂ → ℂ) (N : ℕ)
    (h : Fintype.card ι * N < Fintype.card κ) :
    ∃ a : κ → ℂ, a ≠ 0 ∧ ∀ i n, n < N → ∑ k, a k * shift (f i k) n 0 = 0 := by
  have hl : finrank ℂ (ι × Fin N → ℂ) < finrank ℂ (κ → ℂ) := by
    simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin] using h
  obtain ⟨a,ha,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := jets f N) hl)
  exact ⟨a,hne,fun i n hn => congrFun (LinearMap.mem_ker.mp ha) (i,⟨n,hn⟩)⟩

section Grid

variable {n : ℕ}

/-- Homogenized Lagrange polynomials in one coordinate. -/
def lag (i : Fin (n+1)) (x t : ℂ) :=
  ∏ j ∈ Finset.univ.erase i, (x - (j.val : ℂ) * t)

theorem lag_diag (i : Fin (n+1)) : lag i (i.val : ℂ) 1 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  rw [mul_one]
  exact sub_ne_zero.mpr (fun he => (Finset.mem_erase.mp hj).1
    (Fin.ext (Nat.cast_injective (R := ℂ) he.symm)))

theorem lag_off {i j : Fin (n+1)} (h : i ≠ j) : lag i (j.val : ℂ) 1 = 0 :=
  Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_univ _⟩) (by simp)

theorem lag_hom (i : Fin (n+1)) (c x t : ℂ) :
    lag i (c*x) (c*t) = c^n * lag i x t := by
  unfold lag
  have e (j : Fin (n+1)) : c*x - (j.val : ℂ) * (c*t) = c*(x - (j.val : ℂ)*t) := by ring
  simp only [e, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

theorem lag_analytic (i : Fin (n+1)) (k : Fin 3) (x : Vec) :
    AnalyticAt ℂ (fun v : Vec => lag i (v k) (v 2)) x := by
  have ha (j : Fin 3) : AnalyticAt ℂ (fun v : Vec => v j) x :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) j).analyticAt x
  unfold lag
  generalize Finset.univ.erase i = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact ((ha k).sub ((analyticAt_const (v := (j.val : ℂ))).mul (ha 2))).mul ih

abbrev Grid (n : ℕ) := Fin (n+1) × Fin (n+1)

def basis (k : Grid n) (v : Vec) : ℂ := lag k.1 (v 0) (v 2) * lag k.2 (v 1) (v 2)

theorem basis_analytic (k : Grid n) (v : Vec) : AnalyticAt ℂ (basis k) v :=
  (lag_analytic k.1 0 v).mul (lag_analytic k.2 1 v)

theorem basis_hol (k : Grid n) : Differentiable ℂ (basis k) :=
  fun v => (basis_analytic k v).differentiableAt

theorem sum_analytic (a : Grid n → ℂ) (v : Vec) :
    AnalyticAt ℂ (fun w => ∑ k, a k * basis k w) v := by
  generalize (Finset.univ : Finset (Grid n)) = s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((analyticAt_const (v := a j)).mul (basis_analytic j v)).add ih

theorem basis_hom (k : Grid n) (c : ℂ) (v : Vec) :
    basis k (c • v) = c^(n+n) * basis k v := by
  simp only [basis, Pi.smul_apply, smul_eq_mul, lag_hom, pow_add]
  ring

theorem grid_nonzero {a : Grid n → ℂ} (ha : a ≠ 0) :
    ∃ v : Vec, ∑ k, a k * basis k v ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := not_forall.mp fun h => ha (funext h)
  let v : Vec := ![(i.1.val : ℂ),(i.2.val : ℂ),1]
  refine ⟨v, ?_⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mul_ne_zero hi (mul_ne_zero (lag_diag i.1) (lag_diag i.2))
  · intro j _ hji
    change a j * (lag j.1 (i.1.val : ℂ) 1 * lag j.2 (i.2.val : ℂ) 1) = 0
    by_cases h : j.1 = i.1
    · have hr : j.2 ≠ i.2 := fun he => hji (Prod.ext h he)
      rw [lag_off hr, mul_zero, mul_zero]
    · rw [lag_off h, zero_mul, mul_zero]

end Grid

/-- Scaling by the norm of a representative is exact for the norm of a
homogeneous evaluation. The phase of the scalar drops out. -/
theorem compare_unit {d : ℕ} {F : Vec → ℂ}
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ d * F v)
    {x : Metric.sphere (0 : Vec) 1} {v : Vec} {hv : v ≠ 0}
    (he : unit x = CP2.mk v hv) : ‖F v‖ = ‖v‖ ^ d * ‖F x.val‖ := by
  obtain ⟨c,_,rfl⟩ := (mk_eq_iff (sphere_ne x.property) hv).mp he
  rw [hom, norm_mul, norm_pow, norm_smul, mem_sphere_zero_iff_norm.mp x.property, mul_one]

/-- Contraction at a maximum of the normalized homogeneous evaluation. -/
theorem vanish (C : DiscCover K ι) (hc : IsCompact K) (hne : K.Nonempty)
    {d : ℕ} {F : Vec → ℂ} (hol : Differentiable ℂ F)
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ d * F v)
    (shrink : ∀ i (B : ℝ), (∀ z : ℂ, ‖z‖ ≤ 1 → ‖F (C.u i z)‖ ≤ B) →
      ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖F (C.u i z)‖ ≤ (1/2 : ℝ)^(d+d+1) * B) :
    ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F v = 0 := by
  let A := unit ⁻¹' K
  have hA : IsCompact A := (hc.isClosed.preimage continuous_unit).isCompact
  obtain ⟨p,hp⟩ := hne
  obtain ⟨y,rfl⟩ := unit_surjective p
  obtain ⟨x,hx,hm⟩ := hA.exists_isMaxOn ⟨y,hp⟩
    ((hol.continuous.comp continuous_subtype_val).norm.continuousOn)
  let M := ‖F x.val‖
  have hM : 0 ≤ M := norm_nonneg _
  have hb (v : Vec) (hv : v ≠ 0) (hK : CP2.mk v hv ∈ K) : ‖F v‖ ≤ ‖v‖ ^ d * M := by
    obtain ⟨w,hw⟩ := unit_surjective (CP2.mk v hv)
    have hw' : w ∈ A := show unit w ∈ K by rwa [hw]
    rw [compare_unit hom hw]
    exact mul_le_mul_of_nonneg_left (hm hw') (by positivity)
  obtain ⟨i,z,hz,hvz,he⟩ := C.cover (unit x) hx
  have hb' (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖F (C.u i w)‖ ≤ 2 ^ d * M := by
    obtain ⟨hu,hk⟩ := C.inside i w hw
    exact (hb _ hu hk).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (C.upper i w hw) d) hM)
  have hsmall := shrink i _ hb' z hz
  rw [compare_unit hom he.symm] at hsmall
  have hs : (1/2 : ℝ)^d * M ≤ (1/2 : ℝ)^(d+d+1) * (2^d * M) :=
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (C.lower i z (by linarith)) d) hM).trans hsmall
  have e : (1/2 : ℝ)^(d+d+1) * (2^d * M) = (1/2 : ℝ)^d * (M/2) := by
    rw [pow_succ, pow_add, div_pow, one_pow]
    have hpow : (2 : ℝ)^d ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at hs
  have hzM : M = 0 := by
    have := le_of_mul_le_mul_left hs (by positivity)
    linarith
  intro v hv hK
  have := hb v hv hK
  rw [hzM,mul_zero] at this
  exact norm_le_zero_iff.mp this

/-- There is a nonzero homogeneous holomorphic polynomial of positive
degree vanishing on the whole compact set. The polynomial is constructed
as an explicit linear combination of products of linear forms. -/
theorem algebraic [Fintype ι] (C : DiscCover K ι) (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ (d : ℕ) (F : Vec → ℂ), Differentiable ℂ F ∧ (∀ v, AnalyticAt ℂ F v) ∧
      (∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v) ∧ (∃ v, F v ≠ 0) ∧
      ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F v = 0 := by
  let n := 4 * Fintype.card ι + 1
  let d := n + n
  let N := d + d + 1
  let f : ι → Grid n → ℂ → ℂ := fun i k => basis k ∘ C.u i
  have dim : Fintype.card ι * N < Fintype.card (Grid n) := by
    simp only [Grid, Fintype.card_prod,Fintype.card_fin,N,d,n]
    nlinarith
  obtain ⟨a,ha,zero⟩ := kill_jets f N dim
  let F : Vec → ℂ := fun v => ∑ k, a k * basis k v
  have hol : Differentiable ℂ F :=
    Differentiable.sum fun k _ => (basis_hol k).const_mul (a k)
  have hom (c : ℂ) (v : Vec) : F (c • v) = c ^ d * F v := by
    simp only [F, basis_hom, Finset.mul_sum, d]
    apply Finset.sum_congr rfl
    intro k _
    ring
  refine ⟨d-1,F,hol,sum_analytic a,?_,grid_nonzero ha, C.vanish hc hne hol hom ?_⟩
  · have hd : 1 ≤ d := by unfold d n; omega
    rw [Nat.sub_add_cancel hd]
    exact hom
  · intro i B hb z hz
    exact half_bound (f i) a N
      (fun k => (basis_hol k).comp_differentiableOn (C.hol i)) (zero i) hb hz

end DiscCover
end Levi.CP2
