import Levi.Closest
import Levi.CompatibleRadius

/-!
# Projective contraction and the slope transition in §7

Start with a homogeneous unitary change of coordinates sending [z:w:1]
to [0:0:1]. The vertical affine line consists of [z:w+y:1]. The
derivatives of its new coordinates have squared lengths summing to the
Fubini–Study expression in (7.1). Subtracting any horizontal holomorphic
graph leaves the vertical derivative unchanged.

The bounds for the fractional linear map in (7.4) are uniform: only an
initial lower bound on aZ at zero, first-order variation there, and a
common bound on the entries of the Jacobian are required.
-/

noncomputable section
namespace Levi.Jets
open Levi.CP2 Set Metric
open scoped ComplexConjugate

/-- The normal contraction factor for a fixed plaque radius. -/
def normalFactor (R : ℝ) := (Real.sqrt (1 + R ^ 2))⁻¹

theorem normalFactor_pos (R : ℝ) : 0 < normalFactor R := by
  unfold normalFactor
  positivity

theorem normalFactor_lt_one {R : ℝ} (hR : 0 < R) : normalFactor R < 1 := by
  apply inv_lt_one_of_one_lt₀
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + R ^ 2 by positivity), Real.sqrt_nonneg (1 + R ^ 2)]

def verticalSq (z w : ℂ) := (1 + ‖z‖^2) / (1 + ‖z‖^2 + ‖w‖^2)^2

theorem verticalSq_le (z w : ℂ) : verticalSq z w ≤ normalFactor ‖z‖ ^ 2 := by
  unfold normalFactor verticalSq
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (show 0 < (1 + ‖z‖ ^ 2) ^ 2 by positivity)
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg ‖w‖)) 2))
  rw [sq (1 + ‖z‖ ^ 2),← div_div,div_self (by positivity : 1 + ‖z‖ ^ 2 ≠ 0), one_div]

/-- Affine coordinate of the image of the vertical line under T. -/
def axis (T : Vec →ₗ[ℂ] Vec) (z w : ℂ) (j : Fin 3) (y : ℂ) :=
  T ![z,w+y,1] j / T ![z,w+y,1] 2

def normalAxis (T : Vec →ₗ[ℂ] Vec) (z w : ℂ) (f : ℂ → ℂ) (y : ℂ) :=
  axis T z w 1 y - f (axis T z w 0 y)

private theorem axis_deriv {T : Vec →ₗ[ℂ] Vec} {z w : ℂ} {j : Fin 3}
    (hj : T ![z,w,1] j = 0) (ha : T ![z,w,1] 2 ≠ 0) :
    HasDerivAt (axis T z w j) (T ![0,1,0] j / T ![z,w,1] 2) 0 := by
  have h (k : Fin 3) : HasDerivAt (fun y => T ![z,w+y,1] k) (T ![0,1,0] k) (0:ℂ) := by
    have he : (fun y : ℂ => T ![z,w+y,1] k) =
        fun y : ℂ => T ![z,w,1] k + y * T ![0,1,0] k := by
      funext y
      have he' : (![z,w+y,1] : Vec) = ![z,w,1] + y • (![0,1,0] : Vec) := by
        funext i
        fin_cases i <;> simp
      rw [he',map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    simpa only [one_mul] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (T ![0,1,0] k)).const_add (T ![z,w,1] k))
  have hd := (h j).div (h 2) (by simpa using ha)
  simp only [add_zero,hj,zero_mul,sub_zero] at hd
  have hs : T ![0,1,0] j * T ![z,w,1] 2 / (T ![z,w,1] 2)^2 =
      T ![0,1,0] j / T ![z,w,1] 2 := by field_simp; ring
  rw [hs] at hd
  exact hd

/-- Direct computation on the affine vertical line in a genuine unitary
projective transition. The factor depends on the radius, not on the
choice of recentering or on the graph used in the new chart. -/
theorem unitary_vertical {T : Vec →ₗ[ℂ] Vec} {z w : ℂ} {f : ℂ → ℂ}
    (hu : ∀ u v, dot (T u) (T v) = dot u v)
    (hz : T ![z,w,1] 0 = 0) (hw : T ![z,w,1] 1 = 0) (hf : HasDerivAt f 0 0) :
    ‖deriv (axis T z w 0) 0‖^2 + ‖deriv (normalAxis T z w f) 0‖^2 = verticalSq z w := by
  have wt (v : Vec) : weight (T v) = weight v := by
    have hv := hu v v
    rw [dot_self,dot_self] at hv
    exact Complex.ofReal_injective hv
  let a := T ![z,w,1] 2
  let v := T ![0,1,0]
  have ha : ‖a‖^2 = 1 + ‖z‖^2 + ‖w‖^2 := by
    have he := wt ![z,w,1]
    unfold a
    simp [weight,Fin.sum_univ_three,hz,hw] at he
    linarith
  have ha0 : a ≠ 0 := by
    intro he
    rw [he,norm_zero] at ha
    nlinarith [sq_nonneg ‖z‖,sq_nonneg ‖w‖]
  have hv : ‖v 0‖^2 + ‖v 1‖^2 + ‖v 2‖^2 = 1 := by
    simpa [v,weight,Fin.sum_univ_three] using wt ![0,1,0]
  have hab : ‖a‖^2 * ‖v 2‖^2 = ‖w‖^2 := by
    have he : a * conj (v 2) = w := by
      simpa [a,v,dot,Fin.sum_univ_three,hz,hw] using hu ![z,w,1] ![0,1,0]
    rw [← mul_pow,← Complex.norm_conj (v 2),← norm_mul,he]
  have hd₀ := axis_deriv hz ha0
  have hd₁ := axis_deriv hw ha0
  have hφ : HasDerivAt f 0 (axis T z w 0 0) := by
    simpa [axis,hz] using hf
  have hd : HasDerivAt (normalAxis T z w f) (v 1 / a) 0 := by
    simpa [normalAxis,Function.comp_def,v,a] using hd₁.sub (hφ.comp 0 hd₀)
  rw [hd₀.deriv,hd.deriv]
  change ‖v 0 / a‖ ^ 2 + ‖v 1 / a‖ ^ 2 = _
  rw [norm_div,norm_div,div_pow,div_pow,← add_div,verticalSq,← ha]
  have hna := norm_ne_zero_iff.mpr ha0
  field_simp
  nlinarith [congrArg (fun t : ℝ => t * ‖a‖^2) hv]

theorem unitary_contraction {T : Vec →ₗ[ℂ] Vec} {z w : ℂ} {f : ℂ → ℂ} {R : ℝ}
    (hu : ∀ u v, dot (T u) (T v) = dot u v)
    (hz : T ![z,w,1] 0 = 0) (hw : T ![z,w,1] 1 = 0) (hf : HasDerivAt f 0 0)
    (hr : ‖z‖ = R) :
    ‖deriv (normalAxis T z w f) 0‖ ≤ normalFactor R := by
  subst R
  have he := (unitary_vertical hu hz hw hf).le.trans (verticalSq_le z w)
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans he)
    (normalFactor_pos _).le

/-- First derivative estimate on a disk. -/
private theorem line_bound {f : ℂ → ℂ} {d M : ℝ}
    (hd : 0 ≤ d) (hf : ∀ z : ℂ, ‖z‖ ≤ d → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ d → ‖deriv f z‖ ≤ M) {y : ℂ} (hy : ‖y‖ ≤ d) :
    ‖f y - f 0‖ ≤ M * ‖y‖ := by
  simpa only [sub_zero] using (convex_closedBall (0:ℂ) d).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => hf z (mem_closedBall_zero_iff.mp hz))
    (fun z hz => hb z (mem_closedBall_zero_iff.mp hz))
    (mem_closedBall_self hd) (mem_closedBall_zero_iff.mpr hy)

/-- A second derivative bound controls the nonlinear error. The linear
coefficient retains the precise contraction factor; there is no loss in
this coefficient from estimating the nonlinear part. -/
theorem quadratic_bound {Y : ℂ → ℂ} {d M γ : ℝ}
    (hM : 0 ≤ M) (h0 : Y 0 = 0) (ha : ‖deriv Y 0‖ ≤ γ)
    (hf : ∀ z : ℂ, ‖z‖ ≤ d → DifferentiableAt ℂ Y z)
    (hf' : ∀ z : ℂ, ‖z‖ ≤ d → DifferentiableAt ℂ (deriv Y) z)
    (hb : ∀ z : ℂ, ‖z‖ ≤ d → ‖deriv (deriv Y) z‖ ≤ M)
    {y : ℂ} (hy : ‖y‖ ≤ d) :
    ‖Y y‖ ≤ γ * ‖y‖ + M * ‖y‖ ^ 2 := by
  have hd := (norm_nonneg y).trans hy
  have hder : ∀ z : ℂ, ‖z‖ ≤ ‖y‖ → ‖deriv Y z‖ ≤ γ + M * ‖y‖ := by
    intro z hz
    have h := line_bound hd hf' hb (hz.trans hy)
    linarith only [ha,h,norm_sub_norm_le (deriv Y z) (deriv Y 0),
      mul_le_mul_of_nonneg_left hz hM]
  have he := line_bound (norm_nonneg y) (fun z hz => hf z (hz.trans hy)) hder
    (le_refl ‖y‖)
  rw [h0,sub_zero] at he
  exact he.trans_eq (by ring)

namespace Change

/-- Uniform first-order bounds on the inverse derivative matrix along
the old vertical line. No hypothesis about the size or nonvanishing of
its slope denominator away from the center is included. -/
structure MatrixBound (A : AnalyticMatrix) (d M m : ℝ) : Prop where
  lower : m ≤ ‖A.aZ 0‖
  hol : ∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ A.aZ y ∧
    DifferentiableAt ℂ A.aY y ∧ DifferentiableAt ℂ A.bZ y ∧ DifferentiableAt ℂ A.bY y
  upper : ∀ y : ℂ, ‖y‖ ≤ d → ‖deriv A.aZ y‖ ≤ M ∧
    ‖A.aY y‖ ≤ M ∧ ‖A.bZ y‖ ≤ M ∧ ‖A.bY y‖ ≤ M

def width (d M m : ℝ) := min d (m / (4*M))
def slopeMax (d M m : ℝ) := (M + M*d) / (m/2)

variable {A : AnalyticMatrix} {d M m : ℝ}

theorem width_pos (hd : 0 < d) (hM : 0 < M) (hm : 0 < m) : 0 < width d M m :=
  lt_min hd (by positivity)

theorem slopeMax_pos (hd : 0 < d) (hM : 0 < M) (hm : 0 < m) : 0 < slopeMax d M m := by
  unfold slopeMax
  positivity

theorem MatrixBound.denominator (h : MatrixBound A d M m) (hM : 0 < M)
    {y v : ℂ} (hy : ‖y‖ ≤ width d M m) (hv : ‖v‖ ≤ width d M m) :
    m/2 ≤ ‖A.aZ y + A.aY y * v‖ := by
  have hyd := hy.trans (min_le_left _ _)
  have hd := (norm_nonneg _).trans hyd
  have hx := line_bound hd (fun z hz => (h.hol z hz).1) (fun z hz => (h.upper z hz).1) hyd
  have hn := norm_sub_norm_le (A.aZ 0) (A.aZ y)
  rw [norm_sub_rev] at hn
  have htv : ‖A.aY y * v‖ ≤ M * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h.upper y hyd).2.1 (norm_nonneg _)
  have hs := norm_sub_le (A.aZ y + A.aY y * v) (A.aY y * v)
  rw [add_sub_cancel_right] at hs
  have hs₁ := (le_div_iff₀' (show 0 < 4*M by positivity)).mp (hy.trans (min_le_right _ _))
  have hs₂ := (le_div_iff₀' (show 0 < 4*M by positivity)).mp (hv.trans (min_le_right _ _))
  linarith only [hx,hn,htv,hs,hs₁,hs₂,h.lower]

theorem MatrixBound.slope (h : MatrixBound A d M m) (hM : 0 < M) (hm : 0 < m)
    (y v : ℂ) (hy : ‖y‖ ≤ width d M m) (hv : ‖v‖ ≤ width d M m) :
    DifferentiableAt ℂ A.slope (y,v) ∧ ‖A.slope (y,v)‖ ≤ slopeMax d M m := by
  have hyd := hy.trans (min_le_left _ _)
  have hvd := hv.trans (min_le_left _ _)
  have hden := h.denominator hM hy hv
  have hne : A.aZ y + A.aY y * v ≠ 0 := norm_pos_iff.mp ((half_pos hm).trans_le hden)
  obtain ⟨haz,hay,hbz,hby⟩ := h.hol y hyd
  obtain ⟨_,_,hz,hv'⟩ := h.upper y hyd
  constructor
  · have hf : DifferentiableAt ℂ Prod.fst (y,v) := differentiableAt_fst
    have hg : DifferentiableAt ℂ Prod.snd (y,v) := differentiableAt_snd
    unfold AnalyticMatrix.slope
    simp only [div_eq_mul_inv]
    exact ((hbz.comp _ hf).add ((hby.comp _ hf).mul hg)).mul
      (((haz.comp _ hf).add ((hay.comp _ hf).mul hg)).inv hne)
  · unfold AnalyticMatrix.slope slopeMax
    rw [norm_div]
    refine div_le_div₀ (by have := (norm_nonneg _).trans hyd; positivity) ?_ (half_pos hm) hden
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    exact add_le_add hz (mul_le_mul hv' hvd (norm_nonneg _) hM.le)

theorem MatrixBound.slope_deriv (h : MatrixBound A d M m) (hd : 0 < d) (hM : 0 < M)
    (hm : 0 < m) :
    ‖deriv (fun v : ℂ => A.slope (0,v)) 0‖ ≤ slopeMax d M m / width d M m :=
  slope_derivative_bound (width_pos hd hM hm)
    (fun v hv => h.slope hM hm 0 v (by simpa using (width_pos hd hM hm).le) hv)

end Change

open Change

/-- The C² information for the vertical coordinate change and the C¹
information for the horizontal coordinate. -/
structure AxisControl (Z Y : ℂ → ℂ) (d M : ℝ) : Prop where
  smooth : ∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ Z y ∧
    DifferentiableAt ℂ Y y ∧ DifferentiableAt ℂ (deriv Y) y
  size : ∀ y : ℂ, ‖y‖ ≤ d → ‖deriv Z y‖ ≤ M ∧ ‖deriv Y y‖ ≤ M ∧
    ‖deriv (deriv Y) y‖ ≤ M

/-- The common data for a family of straightened charts. The first
derivative of the normal coordinate is *not* assumed small. Uniform
contraction on the old plaque circle follows from unitarity. -/
structure ProjectiveCharts (ι : Type*) (g : ι → ℕ → ℂ → ℂ) (R : ℝ) where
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
      Nonempty (Compatible (fun n => g i n z) (g p) (axis T z w 0) (normalAxis T z w f) A.slope)

/-- Arbitrary recenterings on a smaller graph box. The old tangent need
not be horizontal. The matrix data allow a nonzero constant slope. -/
structure MovingCharts (ι κ : Type*) (g : ι → ℕ → ℂ → ℂ) (b : κ → ℕ → ℂ) where
  d : ℝ
  M : ℝ
  m : ℝ
  hd : 0 < d
  hM : 0 < M
  hm : 0 < m
  change : ∀ k, ∃ (p : ι) (Z Y : ℂ → ℂ) (A : AnalyticMatrix),
    (∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ Z y ∧ DifferentiableAt ℂ Y y ∧
      ‖deriv Z y‖ ≤ M ∧ ‖deriv Y y‖ ≤ M) ∧
    MatrixBound A d M m ∧ Nonempty (Compatible (b k) (g p) Z Y A.slope)

variable {ι κ : Type*} {g : ι → ℕ → ℂ → ℂ} {R : ℝ} {b : κ → ℕ → ℂ}

/-- Derive all bounds in (7.5) from the finite-order chart data.
The circle in the old chart yields γ = 1 / √(1 + R²). -/
def ProjectiveCharts.toFormal (S : ProjectiveCharts ι g R) : FormalCharts ι g R where
  hR := S.hR
  γ := normalFactor R
  d := width S.d S.M S.m
  e := width S.d S.M S.m
  C₀ := S.M
  C₁ := slopeMax S.d S.M S.m
  hγ := (normalFactor_pos R).le
  contraction := normalFactor_lt_one S.hR
  hd := width_pos S.hd S.hM S.hm
  he := width_pos S.hd S.hM S.hm
  hC₀ := S.hM.le
  zero := S.zero
  hol := S.hol
  bounded := S.bounded
  change := by
    intro i z hz
    obtain ⟨p,w,T,f,A,hu,hz',hw,hf,hc,hm,⟨H⟩⟩ := S.change i z hz
    refine ⟨p,axis T z w 0,normalAxis T z w f,A.slope,?_,hm.slope S.hM S.hm,⟨H⟩⟩
    intro y hy
    have hyd : ‖y‖ ≤ S.d := hy.trans (min_le_left _ _)
    obtain ⟨hZ,hY,_⟩ := hc.smooth y hyd
    refine ⟨hZ,hY,?_,?_⟩
    · simpa only [H.z0,sub_zero] using line_bound S.hd.le
        (fun t ht => (hc.smooth t ht).1) (fun t ht => (hc.size t ht).1) hyd
    · exact quadratic_bound S.hM.le H.y0
        (unitary_contraction hu hz' hw hf (mem_sphere_zero_iff_norm.mp hz))
        (fun t ht => (hc.smooth t ht).2.1) (fun t ht => (hc.smooth t ht).2.2)
        (fun t ht => (hc.size t ht).2.2) hyd

def MovingCharts.toFormal (S : MovingCharts ι κ g b) : FormalRecenter ι κ g b where
  d := width S.d S.M S.m
  e := width S.d S.M S.m
  C₀ := S.M
  C₁ := slopeMax S.d S.M S.m
  hd := width_pos S.hd S.hM S.hm
  he := width_pos S.hd S.hM S.hm
  hC₀ := S.hM.le
  hC₁ := slopeMax_pos S.hd S.hM S.hm
  change := by
    intro k
    obtain ⟨p,Z,Y,A,hc,hm,⟨H⟩⟩ := S.change k
    refine ⟨p,Z,Y,A.slope,?_,hm.slope S.hM S.hm,⟨H⟩⟩
    intro y hy
    have hyd : ‖y‖ ≤ S.d := hy.trans (min_le_left _ _)
    obtain ⟨hZ,hY,_⟩ := hc y hyd
    refine ⟨hZ,hY,?_,?_⟩
    · simpa only [H.z0,sub_zero] using line_bound S.hd.le
        (fun t ht => (hc t ht).1) (fun t ht => (hc t ht).2.2.1) hyd
    · simpa only [H.y0,sub_zero] using line_bound S.hd.le
        (fun t ht => (hc t ht).2.1) (fun t ht => (hc t ht).2.2.2) hyd

/-- Lemma 7.2 phrased in terms of unitary derivative data. -/
theorem ProjectiveCharts.uniform [Nonempty ι] (S : ProjectiveCharts ι g R) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ i, ∀ z ∈ closedBall (0 : ℂ) R,
      ∀ n, ‖g i n z‖ ≤ B * (r⁻¹)^n := by
  obtain ⟨B,r,hB,hr,h⟩ := S.toFormal.radius
  refine ⟨B,r,hB,hr,fun i z hz n => ?_⟩
  rw [inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hr n)).mpr ((h i z hz).1 n)

/-- Equation (7.8), retaining the dependence on the two kinds of charts. -/
theorem MovingCharts.uniform [Nonempty ι] (S : ProjectiveCharts ι g R)
    (H : MovingCharts ι κ g b) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ k n, ‖b k n‖ * δ^n ≤ C :=
  H.toFormal.bound S.toFormal

end Levi.Jets
