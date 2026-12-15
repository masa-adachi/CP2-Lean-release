import Mathlib.Data.Complex.FiniteDimensional
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-!
# Formal change of center and the analytic truncated substitution

Equation (7.6) of the manuscript. All expansions are in the single
vertical variable. Write G ℓ for the formal expansion of the composite
g_{p,ℓ} ∘ Z, so that G 0 = 0 in the straightened chart. We define
the full substitution coefficientwise. No convergence of the outer
series is required to compare any finite pair of jets.
-/

noncomputable section
namespace Levi.Jets.Change
open PowerSeries Filter Topology

abbrev Series := PowerSeries ℂ

/-- The inner substitution through degree n-1 in the new vertical variable. -/
def low (G : ℕ → Series) (Y : Series) (n : ℕ) : Series :=
  ∑ l ∈ Finset.range n, G l * Y ^ l

/-- The whole substitution, defined by its stabilized coefficients. -/
def full (G : ℕ → Series) (Y : Series) : Series :=
  PowerSeries.mk fun n => coeff ℂ n (low G Y (n+1))

variable {G : ℕ → Series} {Y : Series} {n : ℕ}

theorem stabilize (G : ℕ → Series) (hy : constantCoeff ℂ Y = 0)
    {k : ℕ} (hk : k < n) :
    coeff ℂ k (full G Y) = coeff ℂ k (low G Y n) := by
  rw [full, coeff_mk, low, low, map_sum, map_sum]
  apply Finset.sum_subset (Finset.range_mono hk)
  intro l _ h
  have hkl : k < l := Nat.le_of_not_gt (fun h' => h (Finset.mem_range.mpr h'))
  have hd : (X : Series)^l ∣ G l * Y^l :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hy) l) _
  exact X_pow_dvd_iff.mp hd k hkl

theorem low_const (hg : G 0 = 0) (hy : constantCoeff ℂ Y = 0) (n : ℕ) :
    constantCoeff ℂ (low G Y n) = 0 := by
  rw [low,map_sum]
  apply Finset.sum_eq_zero
  intro l _
  by_cases h : l = 0
  · simp [h,hg]
  · simp [hy,zero_pow h]

theorem full_const (hg : G 0 = 0) (hy : constantCoeff ℂ Y = 0) :
    constantCoeff ℂ (full G Y) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,stabilize G hy (show 0 < 1 by decide),
    coeff_zero_eq_constantCoeff_apply,low_const hg hy]

theorem lead (G : ℕ → Series) (hy : constantCoeff ℂ Y = 0) (n : ℕ) :
    ∃ W : Series, full G Y - low G Y n = X ^ n * W ∧
      constantCoeff ℂ W = coeff ℂ 1 Y ^ n * constantCoeff ℂ (G n) := by
  have hdiv : (X : Series)^n ∣ full G Y - low G Y n := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [map_sub,stabilize G hy hk,sub_self]
  obtain ⟨W,hW⟩ := hdiv
  refine ⟨W,hW,?_⟩
  have ex (p : Series) : coeff ℂ n (X ^ n * p) = constantCoeff ℂ p := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul p n 0
  have plus : low G Y (n+1) = low G Y n + G n * Y^n := Finset.sum_range_succ _ _
  rw [← ex W,← hW,map_sub,full,coeff_mk,plus,map_add,add_sub_cancel_left]
  obtain ⟨Z,hZ⟩ := X_dvd_iff.mpr hy
  have h1 : coeff ℂ 1 Y = constantCoeff ℂ Z := by
    rw [hZ]
    exact (coeff_succ_X_mul 0 Z).trans (coeff_zero_eq_constantCoeff_apply Z)
  rw [h1,hZ,mul_pow,mul_comm (G n),mul_assoc,ex,map_mul,map_pow]

/-- The entries denote the four derivatives of the inverse change of coordinates
along the old vertical line, in the notation of (7.4). The entry bZ
may have a nonzero constant term at a moving center in (7.8). -/
structure MatrixJet where
  aZ : Series
  aY : Series
  bZ : Series
  bY : Series
  regular : constantCoeff ℂ aZ ≠ 0

namespace MatrixJet
variable (M : MatrixJet)

/-- The fractional linear law (7.4) as an operation on formal series. -/
def slope (U : Series) : Series :=
  (M.bZ + M.bY * U) * (M.aZ + M.aY * U)⁻¹

/-- Partial derivative with respect to the slope variable at the center. -/
def factor : ℂ :=
  (constantCoeff ℂ M.bY - constantCoeff ℂ M.aY *
    (constantCoeff ℂ M.bZ * (constantCoeff ℂ M.aZ)⁻¹)) * (constantCoeff ℂ M.aZ)⁻¹

theorem slope_eq {U : Series} (hu : constantCoeff ℂ U = 0) :
    M.slope U * (M.aZ + M.aY * U) = M.bZ + M.bY * U := by
  have h : constantCoeff ℂ (M.aZ + M.aY * U) ≠ 0 := by simpa [hu] using M.regular
  exact (eq_mul_inv_iff_mul_eq h).mp rfl

theorem slope_const {U : Series} (hu : constantCoeff ℂ U = 0) :
    constantCoeff ℂ (M.slope U) = constantCoeff ℂ M.bZ * (constantCoeff ℂ M.aZ)⁻¹ := by
  simp [slope, hu]

theorem slope_sub {U V : Series} (hu : constantCoeff ℂ U = 0)
    (hv : constantCoeff ℂ V = 0) :
    M.slope U - M.slope V =
      ((U-V) * (M.bY - M.aY * M.slope V)) * (M.aZ + M.aY * U)⁻¹ := by
  have h : constantCoeff ℂ (M.aZ + M.aY * U) ≠ 0 := by simpa [hu] using M.regular
  rw [eq_mul_inv_iff_mul_eq h]
  calc
    _ = M.slope U * (M.aZ + M.aY * U) - M.slope V * (M.aZ + M.aY * V) -
          M.slope V * M.aY * (U-V) := by ring
    _ = _ := by rw [M.slope_eq hu,M.slope_eq hv]; ring

/-- Coefficient identity (7.6), including the contribution of the new
degree n term. All terms of higher degree vanish from this identity. -/
theorem coefficient (hg : G 0 = 0) (hy : constantCoeff ℂ Y = 0)
    (n : ℕ) :
    coeff ℂ n (M.slope (full G Y)) =
      coeff ℂ n (M.slope (low G Y n)) + M.factor * coeff ℂ 1 Y ^ n * constantCoeff ℂ (G n) := by
  have hu := full_const hg hy
  have hv := low_const hg hy n
  obtain ⟨W,hW,hw⟩ := lead G hy n
  have ex (p : Series) : coeff ℂ n (X ^ n * p) = constantCoeff ℂ p := by
    simpa only [zero_add,coeff_zero_eq_constantCoeff_apply] using coeff_X_pow_mul p n 0
  rw [add_comm,← sub_eq_iff_eq_add,← map_sub,M.slope_sub hu hv,hW,mul_assoc (X^n),
    mul_assoc (X^n),ex]
  simp only [map_mul,map_sub,map_add,hw,hu,M.slope_const hv,constantCoeff_inv,mul_zero,
    add_zero,factor]
  ring

end MatrixJet

/-- The analytic germ has this ordinary power series at the origin. -/
def Expansion (f : ℂ → ℂ) (A : Series) : Prop :=
  HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ (fun n => coeff ℂ n A)) 0

namespace Expansion

variable {f g : ℂ → ℂ} {A B : Series}

theorem iff_sum : Expansion f A ↔
    ∀ᶠ y in 𝓝 (0 : ℂ), HasSum (fun n => y ^ n * coeff ℂ n A) (f y) := by
  simp only [Expansion, hasFPowerSeriesAt_iff, FormalMultilinearSeries.coeff_ofScalars,
    smul_eq_mul,zero_add]

theorem of_analytic (h : AnalyticAt ℂ f 0) : ∃ A, Expansion f A := by
  obtain ⟨p,hp⟩ := h
  refine ⟨PowerSeries.mk p.coeff,iff_sum.mpr ?_⟩
  simpa only [smul_eq_mul,zero_add,coeff_mk] using hasFPowerSeriesAt_iff.mp hp

theorem unique (ha : Expansion f A) (hb : Expansion f B) : A = B := by
  apply PowerSeries.ext
  intro n
  unfold Expansion at ha hb
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n)
      (ha.eq_formalMultilinearSeries hb)

theorem center (ha : Expansion f A) : constantCoeff ℂ A = f 0 := by
  unfold Expansion at ha
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,pow_zero,mul_one,
    coeff_zero_eq_constantCoeff_apply] using ha.coeff_zero (fun _ => (0:ℂ))

theorem first (ha : Expansion f A) : coeff ℂ 1 A = deriv f 0 := by
  unfold Expansion at ha
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,one_pow,mul_one]
    using ha.deriv.symm

theorem const (a : ℂ) : Expansion (fun _ => a) (C ℂ a) := by
  apply iff_sum.mpr
  filter_upwards with y
  have hz : ∀ n : ℕ, n ≠ 0 → y^n * coeff ℂ n (C ℂ a) = 0 := by
    intro n hn
    rw [coeff_ne_zero_C hn,mul_zero]
  simpa using hasSum_single (f := fun n => y^n * coeff ℂ n (C ℂ a)) 0 hz

theorem add (ha : Expansion f A) (hb : Expansion g B) :
    Expansion (fun x => f x + g x) (A+B) := by
  apply iff_sum.mpr
  filter_upwards [iff_sum.mp ha,iff_sum.mp hb] with x hx hy
  simpa only [map_add,mul_add] using hx.add hy

theorem mul (ha : Expansion f A) (hb : Expansion g B) :
    Expansion (fun x => f x * g x) (A*B) := by
  apply iff_sum.mpr
  filter_upwards [iff_sum.mp ha,iff_sum.mp hb] with x hx hy
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    hx.summable.norm hy.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hx.summable.norm
      hy.summable.norm,hx.tsum_eq,hy.tsum_eq] at h
  convert h using 1
  funext n
  rw [coeff_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  rw [← he,pow_add]
  ring

theorem pow (ha : Expansion f A) (j : ℕ) : Expansion (fun y => f y ^ j) (A^j) := by
  induction j with
  | zero => simpa using const 1
  | succ j ih => simpa only [pow_succ] using ih.mul ha

theorem low_series {g : ℕ → ℂ → ℂ} {Z Y : ℂ → ℂ} {T : Series}
    (hg : ∀ j, Expansion (fun y => g j (Z y)) (G j)) (hy : Expansion Y T) (n : ℕ) :
    Expansion (fun y => ∑ j ∈ Finset.range n, g j (Z y) * Y y ^ j) (low G T n) := by
  unfold low
  induction n with
  | zero => simpa using const 0
  | succ j ih => simpa only [Finset.sum_range_succ] using ih.add ((hg j).mul (hy.pow j))

theorem inv (ha : Expansion f A) (hn : f 0 ≠ 0) :
    Expansion (fun x => (f x)⁻¹) (A⁻¹) := by
  obtain ⟨B,hB⟩ := of_analytic ((show AnalyticAt ℂ f 0 from ⟨_,ha⟩).inv hn)
  have hAB : B * A = 1 := by
    apply (hB.mul ha).unique
    have h1 : Expansion (fun _ => (1:ℂ)) 1 := by simpa using const 1
    apply HasFPowerSeriesAt.congr h1
    filter_upwards [(show AnalyticAt ℂ f 0 from ⟨_,ha⟩).continuousAt.eventually_ne hn] with x hx
    exact (inv_mul_cancel₀ hx).symm
  rwa [← (eq_inv_iff_mul_eq_one (ha.center ▸ hn)).mpr hAB]

theorem div (ha : Expansion f A) (hb : Expansion g B) (hn : g 0 ≠ 0) :
    Expansion (fun x => f x / g x) (A * B⁻¹) := by
  simpa only [div_eq_mul_inv] using ha.mul (hb.inv hn)

end Expansion

/-- The entries of the inverse Jacobian, restricted to the vertical axis. -/
structure AnalyticMatrix where
  M : MatrixJet
  aZ : ℂ → ℂ
  aY : ℂ → ℂ
  bZ : ℂ → ℂ
  bY : ℂ → ℂ
  az : Expansion aZ M.aZ
  ay : Expansion aY M.aY
  bz : Expansion bZ M.bZ
  by' : Expansion bY M.bY

namespace AnalyticMatrix

variable (A : AnalyticMatrix)

def slope (p : ℂ × ℂ) : ℂ :=
  (A.bZ p.1 + A.bY p.1 * p.2) / (A.aZ p.1 + A.aY p.1 * p.2)

theorem slope_deriv :
    deriv (fun v : ℂ => A.slope (0,v)) 0 = A.M.factor := by
  let v := hasDerivAt_id' (0 : ℂ)
  have h₁ : HasDerivAt (fun x => A.bZ 0 + A.bY 0 * x) (A.bY 0 * 1) 0 := (v.const_mul (A.bY 0)).const_add (A.bZ 0)
  have h₂ : HasDerivAt (fun x => A.aZ 0 + A.aY 0 * x) (A.aY 0 * 1) 0 := (v.const_mul (A.aY 0)).const_add (A.aZ 0)
  have hz : A.aZ 0 ≠ 0 := A.az.center ▸ A.M.regular
  have he := (h₁.div h₂ (by simpa using hz)).deriv
  rw [MatrixJet.factor,A.by'.center,A.az.center,A.ay.center,A.bz.center]
  refine he.trans ?_
  simp only [mul_zero,add_zero,mul_one]
  field_simp
  ring

theorem slope_expansion {U : ℂ → ℂ} {u : Series} (h : Expansion U u)
    (hz : constantCoeff ℂ u = 0) :
    Expansion (fun y => A.slope (y,U y)) (A.M.slope u) := by
  have h0 : U 0 = 0 := h.center.symm.trans hz
  exact (A.bz.add (A.by'.mul h)).div (A.az.add (A.ay.mul h)) (by
    simp only [h0,mul_zero,add_zero,← A.az.center]
    exact A.M.regular)

end AnalyticMatrix

/-- The chart identities before the extraction of coefficients. Given real
transversal data, the remaining geometric step is to establish the formal
identity by applying the chain rule to the smooth jets. -/
structure Compatible (old : ℕ → ℂ) (g : ℕ → ℂ → ℂ) (Z Y : ℂ → ℂ)
    (Φ : ℂ × ℂ → ℂ) where
  A : AnalyticMatrix
  G : ℕ → Series
  T : Series
  z0 : Z 0 = 0
  y0 : Y 0 = 0
  centered : G 0 = 0
  expandY : Expansion Y T
  expandG : ∀ j, Expansion (fun y => g j (Z y)) (G j)
  slope : Φ =ᶠ[𝓝 (0:ℂ × ℂ)] A.slope
  formal : PowerSeries.mk old = A.M.slope (full G T)

namespace Compatible
variable {old : ℕ → ℂ} {g : ℕ → ℂ → ℂ} {Z Y : ℂ → ℂ} {Φ : ℂ × ℂ → ℂ}
  (H : Compatible old g Z Y Φ)

theorem vertical : constantCoeff ℂ H.T = 0 := H.expandY.center.trans H.y0

theorem slope_factor : deriv (fun v : ℂ => Φ (0,v)) 0 = H.A.M.factor := by
  have h : Tendsto (fun v : ℂ => ((0:ℂ),v)) (𝓝 0) (𝓝 (0:ℂ × ℂ)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact (EventuallyEq.deriv_eq (H.slope.comp_tendsto h)).trans H.A.slope_deriv

theorem partial_sum (n : ℕ) :
    Expansion (fun y => Φ (y, ∑ j ∈ Finset.range n, g j (Z y) * Y y ^ j))
      (H.A.M.slope (low H.G H.T n)) := by
  let U := fun y => ∑ j ∈ Finset.range n, g j (Z y) * Y y ^ j
  have hu : Expansion U (low H.G H.T n) := Expansion.low_series H.expandG H.expandY n
  have h0 := low_const H.centered H.vertical n
  have hv : U 0 = 0 := hu.center.symm.trans h0
  have ht : Tendsto (fun y => (y,U y)) (𝓝 0) (𝓝 (0:ℂ × ℂ)) := by
    have hc := (show AnalyticAt ℂ U 0 from ⟨_,hu⟩).continuousAt
    simpa only [hv,Prod.mk_zero_zero] using tendsto_id.prodMk_nhds hc.tendsto
  exact HasFPowerSeriesAt.congr (H.A.slope_expansion hu h0) (H.slope.symm.comp_tendsto ht)

include H in
theorem coefficient (n : ℕ) :
    ∃ c : ℕ → ℂ, HasFPowerSeriesAt
      (fun y => Φ (y, ∑ j ∈ Finset.range n, g j (Z y) * Y y ^ j))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 ∧
       old n = c n + deriv (fun v : ℂ => Φ (0,v)) 0 * deriv Y 0 ^ n * g n 0 := by
  refine ⟨_,H.partial_sum n,?_⟩
  have he := H.A.M.coefficient H.centered H.vertical n
  rwa [← H.formal,coeff_mk,← H.slope_factor,H.expandY.first,(H.expandG n).center,H.z0] at he

include H in
/-- For (7.8) the term indexed n is already in the partial sum. -/
theorem included_coefficient {m n : ℕ} (hn : n < m) :
    ∃ c : ℕ → ℂ, HasFPowerSeriesAt
      (fun y => Φ (y, ∑ j ∈ Finset.range m, g j (Z y) * Y y ^ j))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 ∧ old n = c n := by
  refine ⟨_,H.partial_sum m,?_⟩
  have hu := full_const H.centered H.vertical
  have hv := low_const H.centered H.vertical m
  have hd : (X : Series)^m ∣ PowerSeries.mk old - H.A.M.slope (low H.G H.T m) := by
    rw [H.formal,H.A.M.slope_sub hu hv]
    obtain ⟨W,hW,_⟩ := lead H.G H.vertical m
    rw [hW]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have he := X_pow_dvd_iff.mp hd n hn
  rw [map_sub,coeff_mk] at he
  exact sub_eq_zero.mp he

end Compatible
end Levi.Jets.Change
