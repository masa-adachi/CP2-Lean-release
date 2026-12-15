import Levi.JetCoefficient
import Levi.FiniteTransport
import Levi.SlopeBounds
import Levi.MovingJet
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Inverse substitution in the transverse variable, §7.2

At a fixed leaf coordinate z, the series of f(t) − f(t₀) has zero
constant coefficient and nonzero first coefficient. Substitution by
such a formal series is bijective. Its inverse on the Taylor series
of u is exactly the series with coefficients (Dⁿu)(t₀)/n! from (7.2).
This identifies (7.3) at each center and gives a criterion for lifting
transformed series identities from the real transversal.
-/

noncomputable section
namespace Levi.Jets.Change
open PowerSeries Filter Set Topology
open scoped ContDiff

/-- Ordinary formal composition U(Y). Used when Y has zero constant term. -/
def compose (Y U : Series) := full (fun n => C ℂ (coeff ℂ n U)) Y

/-- Derivative in the Y-coordinate. -/
def along (Y U : Series) : Series := (derivative ℂ Y)⁻¹ * derivative ℂ U

/-- The coefficients in the Y coordinate, computed using normalized derivatives. -/
def revert (Y U : Series) : Series :=
  PowerSeries.mk fun n => constantCoeff ℂ ((along Y)^[n] U) / n.factorial

variable {Y : Series}

private theorem derivative_low (Y U : Series) (n : ℕ) :
    derivative ℂ (low (fun j => C ℂ (coeff ℂ j U)) Y (n+1)) =
      derivative ℂ Y * low (fun j => C ℂ (coeff ℂ j (derivative ℂ U))) Y n := by
  rw [low,Finset.sum_range_succ',map_add,map_sum,low,Finset.mul_sum]
  simp only [pow_zero,mul_one,derivative_C,add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,derivative_C,smul_zero,add_zero,Derivation.leibniz_pow,
    Nat.add_sub_cancel,coeff_derivative,map_mul,map_add,map_natCast,map_one]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem compose_center (hy : constantCoeff ℂ Y = 0) (U : Series) :
    constantCoeff ℂ (compose Y U) = constantCoeff ℂ U := by
  rw [← coeff_zero_eq_constantCoeff_apply, compose,
    stabilize _ hy (show 0 < 1 by decide),low]
  simp

private theorem coeff_mul_of_eq {n : ℕ} {u v : Series}
    (h : ∀ k, k < n+1 → coeff ℂ k u = coeff ℂ k v) (p : Series) :
    coeff ℂ n (p*u) = coeff ℂ n (p*v) := by
  have hd : (X : Series)^(n+1) ∣ p * (u - v) := by
    apply dvd_mul_of_dvd_right
    exact X_pow_dvd_iff.mpr fun k hk => by rw [map_sub,h k hk,sub_self]
  have he := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rwa [mul_sub,map_sub,sub_eq_zero] at he

theorem derivative_compose (hy : constantCoeff ℂ Y = 0) (U : Series) :
    derivative ℂ (compose Y U) = derivative ℂ Y * compose Y (derivative ℂ U) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,compose,stabilize _ hy (Nat.lt_succ_self _),
    ← coeff_derivative,derivative_low]
  exact coeff_mul_of_eq (fun k hk => (stabilize _ hy hk).symm) _

private theorem derivative_unit (h1 : coeff ℂ 1 Y ≠ 0) :
    constantCoeff ℂ (derivative ℂ Y) ≠ 0 := by
  simpa [← coeff_zero_eq_constantCoeff_apply, coeff_derivative] using h1

theorem derivative_revert (Y U : Series) :
    derivative ℂ (revert Y U) = revert Y (along Y U) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,revert,coeff_mk,revert,coeff_mk,Function.iterate_succ_apply,
    Nat.factorial_succ,Nat.cast_mul]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Nat.cast_succ] at hn ⊢
  field_simp
  exact mul_assoc _ _ _

theorem revert_center (Y U : Series) :
    constantCoeff ℂ (revert Y U) = constantCoeff ℂ U := by
  simp [revert]

private theorem mul_along (h1 : coeff ℂ 1 Y ≠ 0) (U : Series) :
    derivative ℂ Y * along Y U = derivative ℂ U := by
  rw [along,← mul_assoc,PowerSeries.mul_inv_cancel _ (derivative_unit h1),one_mul]

theorem compose_revert (hy : constantCoeff ℂ Y = 0) (h1 : coeff ℂ 1 Y ≠ 0) (U : Series) :
    compose Y (revert Y U) = U := by
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on generalizing U with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff_apply,compose_center hy,revert_center,coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      apply mul_right_cancel₀ (show (n:ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)
      rw [← coeff_derivative,← coeff_derivative,derivative_compose hy,
        derivative_revert, ← mul_along h1 U]
      exact coeff_mul_of_eq (fun k hk => ih k hk _) _

theorem revert_compose (hy : constantCoeff ℂ Y = 0) (h1 : coeff ℂ 1 Y ≠ 0) (U : Series) :
    revert Y (compose Y U) = U := by
  apply PowerSeries.ext
  intro n
  induction n generalizing U with
  | zero => rw [coeff_zero_eq_constantCoeff_apply,revert_center,compose_center hy,coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    apply mul_right_cancel₀ (show (n:ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)
    rw [← coeff_derivative,← coeff_derivative,derivative_revert,along,derivative_compose hy,
      ← mul_assoc,PowerSeries.inv_mul_cancel _ (derivative_unit h1),one_mul,ih]

theorem compose_bijective (hy : constantCoeff ℂ Y = 0) (h1 : coeff ℂ 1 Y ≠ 0) :
    Function.Bijective (compose Y) :=
  ⟨(show Function.LeftInverse (revert Y) (compose Y) from revert_compose hy h1).injective,
    fun U => ⟨_,compose_revert hy h1 U⟩⟩

/-- Taylor series of a smooth, complex-valued function of a real variable. -/
def smoothSeries (f : ℝ → ℂ) (x : ℝ) : Series :=
  PowerSeries.mk fun n => iteratedDeriv n f x / n.factorial

def displacement (f : ℝ → ℂ) (x : ℝ) : Series := smoothSeries f x - C ℂ (f x)

variable {s : Set ℝ} {x : ℝ} {f g u : ℝ → ℂ}

theorem smoothSeries_center (f : ℝ → ℂ) (x : ℝ) :
    constantCoeff ℂ (smoothSeries f x) = f x := by
  simp [smoothSeries]

theorem displacement_center (f : ℝ → ℂ) (x : ℝ) :
    constantCoeff ℂ (displacement f x) = 0 := by
  simp [displacement,smoothSeries_center]

theorem displacement_first (f : ℝ → ℂ) (x : ℝ) :
    coeff ℂ 1 (displacement f x) = deriv f x := by
  simp [displacement,smoothSeries,coeff_C]

theorem smoothSeries_deriv (f : ℝ → ℂ) (x : ℝ) :
    derivative ℂ (smoothSeries f x) = smoothSeries (deriv f) x := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative,smoothSeries,smoothSeries,coeff_mk,coeff_mk,iteratedDeriv_succ',
    Nat.factorial_succ,Nat.cast_mul]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [Nat.cast_succ] at hn ⊢
  field_simp
  exact mul_assoc _ _ _

theorem smoothSeries_congr (h : f =ᶠ[𝓝 x] g) : smoothSeries f x = smoothSeries g x := by
  apply PowerSeries.ext
  intro n
  rw [smoothSeries,smoothSeries,coeff_mk,coeff_mk,h.iteratedDeriv_eq n]

theorem smoothSeries_add (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) :
    smoothSeries (f + g) x = smoothSeries f x + smoothSeries g x := by
  apply PowerSeries.ext
  intro n
  have hf' : ContDiffAt ℝ n f x := contDiffAt_infty.mp (hf.contDiffAt (hs.mem_nhds hx)) n
  have hg' : ContDiffAt ℝ n g x := contDiffAt_infty.mp (hg.contDiffAt (hs.mem_nhds hx)) n
  simp only [smoothSeries,map_add,coeff_mk,iteratedDeriv_add hf' hg',add_div]

/-- Leibniz's rule for real jets follows by induction on each coefficient
of the formal derivative, avoiding any rearrangement of formal sums. -/
theorem smoothSeries_mul (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) :
    smoothSeries (f * g) x = smoothSeries f x * smoothSeries g x := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f g with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      map_mul,smoothSeries_center,smoothSeries_center,smoothSeries_center,Pi.mul_apply]
  | succ n ih =>
    have hdf := hf.deriv_of_isOpen hs (m := ∞) le_rfl
    have hdg := hg.deriv_of_isOpen hs (m := ∞) le_rfl
    have he : deriv (f*g) =ᶠ[𝓝 x] f * deriv g + g * deriv f := by
      filter_upwards [hs.mem_nhds hx] with t ht
      have hf' := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)
      have hg' := (hg.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)
      refine (deriv_mul hf' hg').trans ?_
      simp only [Pi.add_apply,Pi.mul_apply]
      ring
    apply mul_right_cancel₀ (show (n:ℂ) + 1 ≠ 0 by exact_mod_cast n.succ_ne_zero)
    rw [← coeff_derivative,← coeff_derivative,smoothSeries_deriv,smoothSeries_congr he,
      smoothSeries_add (f := f * deriv g) (g := g * deriv f) hs hx (hf.mul hdg) (hg.mul hdf),Derivation.leibniz,
      smoothSeries_deriv,smoothSeries_deriv,smul_eq_mul,smul_eq_mul,map_add,map_add,
      ih hf hdg,ih hg hdf]

theorem along_smoothSeries (hs : IsOpen s) (hx : x ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hu : ContDiffOn ℝ ∞ u s)
    (hn : ∀ t ∈ s, deriv f t ≠ 0) :
    along (displacement f x) (smoothSeries u x) =
      smoothSeries (fun t => (deriv f t)⁻¹ * deriv u t) x := by
  let v := fun t => (deriv f t)⁻¹ * deriv u t
  have hd := hf.deriv_of_isOpen hs (m := ∞) le_rfl
  have hv : ContDiffOn ℝ ∞ v s := (hd.inv hn).mul (hu.deriv_of_isOpen hs (m := ∞) le_rfl)
  have he : deriv u =ᶠ[𝓝 x] deriv f * v := by
    filter_upwards [hs.mem_nhds hx] with t ht
    exact (mul_inv_cancel_left₀ (hn t ht) _).symm
  have h0 : constantCoeff ℂ (smoothSeries (deriv f) x) ≠ 0 := by
    rw [smoothSeries_center]
    exact hn x hx
  rw [along,displacement,map_sub,derivative_C,sub_zero,smoothSeries_deriv,smoothSeries_deriv,
    smoothSeries_congr he,smoothSeries_mul hs hx hd hv,← mul_assoc,
    PowerSeries.inv_mul_cancel _ h0,one_mul]

/-- Formula (7.2) computes the unique formal coefficients for the prescribed
Taylor series of the restriction along a smooth transverse arc. -/
theorem movingJet_revert (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0) :
    PowerSeries.mk (fun n => movingJet f u n x) =
      revert (displacement f x) (smoothSeries u x) := by
  have h (n : ℕ) : (along (displacement f x))^[n] (smoothSeries u x) =
      smoothSeries (transverseDeriv f u n) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      exact along_smoothSeries hs hx hf (transverseDeriv_smooth hs hf hu hn n) hn
  apply PowerSeries.ext
  intro n
  rw [coeff_mk,revert,coeff_mk,h,smoothSeries_center,movingJet]

theorem movingJet_iff (hs : IsOpen s) (hx : x ∈ s) (hf : ContDiffOn ℝ ∞ f s)
    (hu : ContDiffOn ℝ ∞ u s) (hn : ∀ t ∈ s, deriv f t ≠ 0) (U : Series) :
    PowerSeries.mk (fun n => movingJet f u n x) = U ↔
      smoothSeries u x = compose (displacement f x) U := by
  have h0 := displacement_center f x
  have h1 : coeff ℂ 1 (displacement f x) ≠ 0 := by rw [displacement_first]; exact hn x hx
  rw [movingJet_revert hs hx hf hu hn]
  constructor
  · rintro rfl
    exact (compose_revert h0 h1 _).symm
  · intro he
    rw [he,revert_compose h0 h1]

open Asymptotics

section Contact

variable {old : ℕ → ℂ} {F Z V : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {Φ : ℂ × ℂ → ℂ}
  {U T : Series} {G : ℕ → Series}

/-- A finite contact test on an accumulating set. The analytic germ and the
candidate jet need agree only up to an error of order n+1 along that set.
The lower coefficients are supplied by the induction on the contact order. -/
theorem eq_coeff_of_contact {α : Type*} {l : Filter α} [l.NeBot] {y : α → ℂ}
    (hy : Tendsto y l (𝓝 (0 : ℂ))) (hne : ∀ᶠ t in l, y t ≠ 0)
    (hF : Expansion F U) (n : ℕ)
    (hlow : ∀ j < n, old j = coeff ℂ j U)
    (h : (fun t => (∑ j ∈ Finset.range (n+1), old j * y t ^ j) - F (y t))
      =O[l] (fun t => ‖y t‖ ^ (n+1))) :
    old n = coeff ℂ n U := by
  unfold Expansion at hF
  have hr := (hF.isBigO_sub_partialSum_pow (n+1)).comp_tendsto hy
  simp only [Function.comp_def, zero_add, FormalMultilinearSeries.partialSum,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at hr
  have he : (fun t => (old n - coeff ℂ n U) * y t ^ n)
      =O[l] (fun t => ‖y t‖ ^ (n+1)) := by
    apply (h.add hr).congr_left
    intro t
    have hh : (∑ j ∈ Finset.range n, old j * y t ^ j) =
        ∑ j ∈ Finset.range n, coeff ℂ j U * y t ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [hlow j (Finset.mem_range.mp hj)]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,hh]
    ring
  obtain ⟨C,_,hc⟩ := he.exists_pos
  have hlim : Tendsto (fun t => C * ‖y t‖) l (𝓝 0) := by
    simpa using hy.norm.const_mul C
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [hne,isBigOWith_iff.mp hc] with t ht hle
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr ht) n)
  rw [norm_mul,norm_pow,norm_pow,norm_norm,pow_succ'] at hle
  rwa [mul_assoc]

/-- Comparison after a finite change of coordinates. -/
theorem MatrixJet.included (M : MatrixJet) (hg : G 0 = 0) (hv : constantCoeff ℂ T = 0)
    {k n : ℕ} (hk : k < n) :
    coeff ℂ k (M.slope (full G T)) = coeff ℂ k (M.slope (low G T n)) := by
  have hd : (X : Series)^n ∣ M.slope (full G T) - M.slope (low G T n) := by
    rw [M.slope_sub (full_const hg hv) (low_const hg hv n)]
    obtain ⟨W,hW,_⟩ := lead G hv n
    rw [hW]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have he := X_pow_dvd_iff.mp hd k hk
  rwa [map_sub,sub_eq_zero] at he

/-- Recover the full identity of formal jets from finite order estimates on
one accumulating transversal. The radius of the finite analytic germs can
depend on n. -/
theorem formal_of_contact {α : Type*} {l : Filter α} [l.NeBot] {y : α → ℂ}
    (hy : Tendsto y l (𝓝 (0 : ℂ))) (hne : ∀ᶠ t in l, y t ≠ 0)
    (A : AnalyticMatrix) (hv : V 0 = 0) (hg : G 0 = 0)
    (hV : Expansion V T) (hG : ∀ j, Expansion (fun y => g j (Z y)) (G j))
    (hΦ : Φ =ᶠ[𝓝 (0 : ℂ × ℂ)] A.slope)
    (h : ∀ n : ℕ, (fun t => (∑ j ∈ Finset.range (n+1), old j * y t ^ j) -
      Φ (y t, ∑ j ∈ Finset.range (n+1), g j (Z (y t)) * V (y t) ^ j))
      =O[l] (fun t => ‖y t‖ ^ (n+1))) :
    PowerSeries.mk old = A.M.slope (full G T) := by
  have hT := hV.center.trans hv
  apply PowerSeries.ext
  intro n
  rw [coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let B := fun y => ∑ j ∈ Finset.range (n+1), g j (Z y) * V y ^ j
    have he : Expansion B (low G T (n+1)) := Expansion.low_series hG hV _
    have hz := low_const hg hT (n+1)
    have h0 := he.center.symm.trans hz
    have ht : Tendsto (fun y => (y,B y)) (𝓝 0) (𝓝 (0:ℂ × ℂ)) := by
      have hc := (show AnalyticAt ℂ B 0 from ⟨_,he⟩).continuousAt
      simpa only [h0,Prod.mk_zero_zero] using tendsto_id.prodMk_nhds hc.tendsto
    have hF : Expansion (fun y => Φ (y,B y)) (A.M.slope (low G T (n+1))) :=
      HasFPowerSeriesAt.congr (A.slope_expansion he hz) (hΦ.symm.comp_tendsto ht)
    rw [A.M.included hg hT (Nat.lt_succ_self n)]
    apply eq_coeff_of_contact hy hne hF n _ (h n)
    intro j hj
    rw [ih j hj,A.M.included hg hT (Nat.lt_succ_of_lt hj)]

/-- The analytic coordinate data together with finite-order contact
suffice. The new coefficients need only be holomorphic near the center. -/
theorem Compatible.of_transverse {y : ℝ → ℂ} {dy : ℂ}
    (hy0 : y 0 = 0) (hy : HasDerivAt y dy 0) (hdy : dy ≠ 0)
    (A : AnalyticMatrix) (hz : Z 0 = 0) (hv : V 0 = 0)
    (hZ : AnalyticAt ℂ Z 0) (hV : AnalyticAt ℂ V 0)
    (hG : ∀ j, AnalyticAt ℂ (g j) 0) (hg : ∀ᶠ z in 𝓝 (0:ℂ), g 0 z = 0)
    (hΦ : Φ =ᶠ[𝓝 (0 : ℂ × ℂ)] A.slope)
    (h : ∀ n : ℕ, (fun t => (∑ j ∈ Finset.range (n+1), old j * y t ^ j) -
      Φ (y t, ∑ j ∈ Finset.range (n+1), g j (Z (y t)) * V (y t) ^ j))
      =O[𝓝 (0:ℝ)] (fun t => ‖y t‖ ^ (n+1))) :
    Nonempty (Compatible old g Z V Φ) := by
  obtain ⟨T,hT⟩ := Expansion.of_analytic hV
  have hex (j : ℕ) : ∃ G, Expansion (fun y => g j (Z y)) G := by
    have hG' : AnalyticAt ℂ (g j) (Z 0) := hz.symm ▸ hG j
    exact Expansion.of_analytic (hG'.comp hZ)
  choose G hE using hex
  have ht : Tendsto Z (𝓝 0) (𝓝 0) := by simpa only [hz] using hZ.continuousAt.tendsto
  have h0 : G 0 = 0 := by
    apply (hE 0).unique
    have e : Expansion (fun _ => (0:ℂ)) 0 := by simpa using Expansion.const 0
    exact HasFPowerSeriesAt.congr e ((ht.eventually hg).mono fun _ h => h.symm)
  have ht' : Tendsto y (𝓝[≠] 0) (𝓝 0) := hy0 ▸ hy.continuousAt.continuousWithinAt
  refine ⟨⟨A,G,T,hz,hv,h0,hT,hE,hΦ,?_⟩⟩
  exact formal_of_contact ht' (hy.eventually_ne hdy) A hv h0 hT hE hΦ
    (fun n => (h n).mono nhdsWithin_le_nhds)

/-- Derive compatibility from the actual overlap of two smooth graphs.
The conditions after H are the holomorphic data in the new chart. -/
theorem Compatible.of_contact {A : AnalyticMatrix}
    (H : ChartContact old g Z V A.slope)
    (hZ : AnalyticAt ℂ Z 0) (hV : AnalyticAt ℂ V 0)
    (hG : ∀ j, AnalyticAt ℂ (g j) 0) (hg : ∀ᶠ z in 𝓝 (0:ℂ), g 0 z = 0) :
    Nonempty (Compatible old g Z V A.slope) := by
  have hz : Z 0 = 0 := tendsto_nhds_unique hZ.continuousAt.tendsto H.hz
  have hv : V 0 = 0 := by simpa only [H.y0,H.s0,sub_self] using H.new_height.self_of_nhds.symm
  exact of_transverse H.y0 H.hy H.regular A hz hv hZ hV hG hg (EventuallyEq.refl _ _)
    H.finite_contact

end Contact
end Levi.Jets.Change

namespace Levi.Jets
open Filter Metric Topology Levi.CP2 Change

/-- Centered charts with the real graph overlap and finite-order regularity
instead of a formal compatibility condition. -/
structure ContactCharts (ι : Type*) (g : ι → ℕ → ℂ → ℂ) (R : ℝ) where
  hR : 0 < R
  d : ℝ
  M : ℝ
  m : ℝ
  hd : 0 < d
  hM : 0 < M
  hm : 0 < m
  zero : ∀ i, ∀ z ∈ closedBall (0 : ℂ) R, g i 0 z = 0
  hol : ∀ i n, ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ (g i n) z
  bounded : ∀ n, ∃ A : ℝ, ∀ i, ∀ z ∈ closedBall (0 : ℂ) R, ‖g i n z‖ ≤ A
  change : ∀ i, ∀ z ∈ sphere (0 : ℂ) R,
    ∃ (p : ι) (w : ℂ) (T : Vec →ₗ[ℂ] Vec) (f : ℂ → ℂ) (A : AnalyticMatrix),
      (∀ u v, dot (T u) (T v) = dot u v) ∧ T ![z,w,1] 0 = 0 ∧ T ![z,w,1] 1 = 0 ∧
      HasDerivAt f 0 0 ∧ AxisControl (axis T z w 0) (normalAxis T z w f) d M ∧
      MatrixBound A d M m ∧
      Nonempty (ChartContact (fun n => g i n z) (g p) (axis T z w 0) (normalAxis T z w f) A.slope)

/-- Arbitrary recenterings on a smaller graph box. The old tangent need
not be horizontal. The matrix data allow a nonzero constant slope. -/
structure MovingContact (ι κ : Type*) (g : ι → ℕ → ℂ → ℂ) (b : κ → ℕ → ℂ) where
  d : ℝ
  M : ℝ
  m : ℝ
  hd : 0 < d
  hM : 0 < M
  hm : 0 < m
  change : ∀ k, ∃ (p : ι) (Z Y : ℂ → ℂ) (A : AnalyticMatrix),
    (∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ Z y ∧ DifferentiableAt ℂ Y y ∧
      ‖deriv Z y‖ ≤ M ∧ ‖deriv Y y‖ ≤ M) ∧
    MatrixBound A d M m ∧ Nonempty (ChartContact (b k) (g p) Z Y A.slope)

variable {ι κ : Type*} {g : ι → ℕ → ℂ → ℂ} {R : ℝ} {b : κ → ℕ → ℂ}

private theorem contact_to_compatible (S : ContactCharts ι g R) {p : ι} {old : ℕ → ℂ}
    {Z V : ℂ → ℂ} {A : AnalyticMatrix} {d : ℝ} (hd : 0 < d)
    (hdiff : ∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ Z y ∧ DifferentiableAt ℂ V y)
    (H : ChartContact old (g p) Z V A.slope) :
    Nonempty (Compatible old (g p) Z V A.slope) := by
  apply Compatible.of_contact H
  · apply DifferentiableOn.analyticAt _ (closedBall_mem_nhds _ hd)
    exact fun y hy => (hdiff y (mem_closedBall_zero_iff.mp hy)).1.differentiableWithinAt
  · apply DifferentiableOn.analyticAt _ (closedBall_mem_nhds _ hd)
    exact fun y hy => (hdiff y (mem_closedBall_zero_iff.mp hy)).2.differentiableWithinAt
  · intro n
    apply DifferentiableOn.analyticAt _ (closedBall_mem_nhds _ S.hR)
    exact fun z hz => (S.hol p n z hz).differentiableWithinAt
  · filter_upwards [closedBall_mem_nhds (0:ℂ) S.hR] with z hz
    exact S.zero p z hz

/-- Prepare the centered atlas for the projective contraction argument. -/
def ContactCharts.toProjective (S : ContactCharts ι g R) : ProjectiveCharts ι g R where
  hR := S.hR
  d := S.d
  M := S.M
  m := S.m
  hd := S.hd
  hM := S.hM
  hm := S.hm
  zero := S.zero
  hol := S.hol
  bounded := S.bounded
  change := by
    intro i z hz
    obtain ⟨p,w,T,f,A,hu,hz',hw,hf,hc,hm,⟨H⟩⟩ := S.change i z hz
    refine ⟨p,w,T,f,A,hu,hz',hw,hf,hc,hm,contact_to_compatible S S.hd ?_ H⟩
    exact fun y hy => ⟨(hc.smooth y hy).1,(hc.smooth y hy).2.1⟩

/-- Prepare the moving centers for the second coefficient estimate. -/
def MovingContact.toMoving (H : MovingContact ι κ g b) (S : ContactCharts ι g R) :
    MovingCharts ι κ g b where
  d := H.d
  M := H.M
  m := H.m
  hd := H.hd
  hM := H.hM
  hm := H.hm
  change := by
    intro k
    obtain ⟨p,Z,Y,A,hc,hm,⟨h⟩⟩ := H.change k
    refine ⟨p,Z,Y,A,hc,hm,contact_to_compatible S H.hd ?_ h⟩
    exact fun y hy => ⟨(hc y hy).1,(hc y hy).2.1⟩

/-- Lemma 7.2 from actual overlap data. -/
theorem ContactCharts.uniform [Nonempty ι] (S : ContactCharts ι g R) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) R,
      ∀ n, ‖g i n z‖ ≤ B * (r⁻¹)^n :=
  S.toProjective.uniform

/-- The bound (7.8) from actual overlap data. -/
theorem MovingContact.uniform [Nonempty ι] (S : ContactCharts ι g R)
    (H : MovingContact ι κ g b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ k n, ‖b k n‖ * δ^n ≤ C :=
  (H.toMoving S).uniform S.toProjective

end Levi.Jets
