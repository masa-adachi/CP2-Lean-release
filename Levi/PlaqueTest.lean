import Levi.Translation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Proposition 5.2, testing the translated equation

Use a continuous bilinear form on real cotangent vectors in place of a
matrix in a particular coordinate basis. Both terms of its translated
flux are estimated before the transverse cutoff is removed.
-/

noncomputable section
namespace Levi.Transverse.Plaque
open Filter Function MeasureTheory Set
open scoped Topology

abbrev Bilinear (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] :=
  D →L[ℝ] D →L[ℝ] ℝ

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {k C M h : ℝ}

def flux (A A' : Bilinear D) (u u' : D) (h : ℝ) : D →L[ℝ] ℝ :=
  h⁻¹ • (A' u' - A u)

private theorem flux_split (A A' : Bilinear D) (u u' l : D) (h : ℝ) :
    flux A A' u u' h l =
      A' (h⁻¹ • (u' - u)) l + (A' u l - A u l) / h := by
  simp only [flux, map_smul, map_sub, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Conditions at two points of one plaque separated by a step h.
The upper coefficient C may absorb the Lipschitz constant of F on [-M,M]. -/
structure Coeff (A A' : Bilinear D) (b b' : ℝ) (k C M h : ℝ) : Prop where
  elliptic : ∀ u, k * ‖u‖^2 ≤ A' u u
  bounded : ∀ u l, |A' u l| ≤ C * ‖u‖ * ‖l‖
  variation : ∀ u l, |(A' u l - A u l) / h| ≤ C * ‖u‖ * ‖l‖
  positive : 0 ≤ b'
  lower : k ≤ b' * (2 * kappa M)
  lipschitz : |(b' - b) / h| * (2 * Real.exp (2*M)) ≤ C

variable {A A' : Bilinear D} {b b' : ℝ}

theorem Coeff.flux_bounds (a : Coeff A A' b b' k C M h) (u u' : D) :
    let w := h⁻¹ • (u' - u)
    k * ‖w‖^2 - C * ‖u‖ * ‖w‖ ≤ flux A A' u u' h w ∧
    ∀ l, |flux A A' u u' h l| ≤ C * (‖w‖ + ‖u‖) * ‖l‖ := by
  intro w
  constructor
  · rw [flux_split]
    linarith only [a.elliptic w,(abs_le.mp (a.variation u w)).1]
  · intro l
    rw [flux_split]
    exact (abs_add_le _ _).trans ((add_le_add (a.bounded w l) (a.variation u l)).trans_eq
      (by ring))

def potential (b b' q q' ρ h : ℝ) :=
  (b' * ρ^2 * reaction q' - b * ρ^2 * reaction q) / h

theorem Coeff.potential_bound (a : Coeff A A' b b' k C M h) {q q' : ℝ}
    (hq : |q| ≤ M) (hq' : |q'| ≤ M) (ρ : ℝ) :
    let w := h⁻¹ * (q' - q)
    k * |ρ*w|^2 - C * |ρ*q| * |ρ*w| ≤ potential b b' q q' ρ h * w := by
  intro w
  obtain ⟨c,hl,_,he⟩ := difference_potential hq hq' b b' ρ h
  have h0 : |(0:ℝ)| ≤ M := by simpa using (abs_nonneg _).trans hq
  obtain ⟨d,hd,hu,he'⟩ := linearization h0 hq
  have hz : reaction 0 = 0 := by simp [reaction]
  rw [hz,sub_zero,sub_zero] at he'
  have hd' : 0 ≤ d := (by have := kappa_pos M; positivity : 0 ≤ 2 * kappa M).trans hd
  have hk := a.lower.trans (mul_le_mul_of_nonneg_left hl a.positive)
  have hmain := mul_le_mul_of_nonneg_right hk (sq_nonneg (ρ*w))
  have haux : |(b'-b) / h * d * (ρ*q) * (ρ*w)| ≤ C * |ρ*q| * |ρ*w| := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hd']
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hu (abs_nonneg _)).trans a.lipschitz)
      (abs_nonneg _)) (abs_nonneg _)
  rw [sq_abs,potential,he,he',div_eq_inv_mul (q' - q) h]
  change _ ≤ (b' * ρ ^ 2 * c * w + (b' - b) / h * ρ ^ 2 * (d*q)) * w
  linarith only [hmain, (abs_le.mp haux).1]

private theorem core {s t g d a z B w F H P : ℝ}
    (hc : 0 ≤ C) (hs : s ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hb : 0 ≤ B)
    (hf : k*g^2 - C*a*g ≤ F) (hp : k*d^2 - C*B*d ≤ P*w)
    (hx : |w*H| ≤ C * (g+a) * z) :
    t^2 * derivativeTest k (2*C) (s*g) (s*d) a B z ≤
      s^2*t^2*F + 2*s*t^2*w*H + P*(s^2*t^2*w) := by
  obtain ⟨hs₀,hs₁⟩ := hs
  have haux : 0 ≤ C * s * (1-s) := by have : 0 ≤ 1-s := sub_nonneg.mpr hs₁; positivity
  have hf' := mul_le_mul_of_nonneg_left hf (sq_nonneg s)
  have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg s)
  have hx' := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hs₀
  rw [derivativeTest,abs_of_nonneg (mul_nonneg hs₀ hg),abs_of_nonneg (mul_nonneg hs₀ hd),
    abs_of_nonneg hz,abs_of_nonneg ha,abs_of_nonneg hb]
  have hu : k*((s*g)^2+(s*d)^2) - 2*C*((s*g+z)*(a+z)+s*d*B) ≤
      s^2*F + 2*s*w*H + P*(s^2*w) := by
    linarith only [hf',hp',hx',mul_nonneg haux (mul_nonneg ha hg),
      mul_nonneg haux (mul_nonneg hb hd),mul_nonneg (mul_nonneg hc hs₀) (mul_nonneg ha hg),
      mul_nonneg (mul_nonneg hc hs₀) (mul_nonneg hb hd),mul_nonneg hc (sq_nonneg z),
      mul_nonneg (mul_nonneg hc (sub_nonneg.mpr hs₁)) (mul_nonneg ha hz)]
  exact (mul_le_mul_of_nonneg_left hu (sq_nonneg t)).trans_eq (by ring)

private theorem collar {s t g a ρ w H ε : ℝ} (hc : 0 ≤ C) (he : 0 ≤ ε)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hg : 0 ≤ g)
    (ha : 0 ≤ a) (hx : |w*H| ≤ C * (g+a) * (ε * |ρ*w|)) :
    -(2*C*ε * ((s*g)^2 + (s*|ρ*w|)^2 + a^2)) ≤ 2*s^2*t*w*H := by
  obtain ⟨hs₀,hs₁⟩ := hs
  obtain ⟨ht₀,ht₁⟩ := ht
  have h := (mul_le_mul_of_nonneg_left (abs_le.mp hx).1 ht₀)
  have h' : -(C*(g+a)*(ε*|ρ*w|)) ≤ t*(w*H) :=
    le_trans (neg_le_neg (mul_le_of_le_one_left (by positivity) ht₁))
      (by rw [mul_neg] at h; exact h)
  have hs' := mul_le_mul_of_nonneg_left h' (sq_nonneg s)
  have hu : 0 ≤ C*ε := by positivity
  have hv : 0 ≤ 1 - s^2 := sub_nonneg.mpr (by nlinarith)
  linarith only [hs',mul_nonneg hu (sq_nonneg (s*g-s*|ρ*w|)),
    mul_nonneg hu (sq_nonneg (s*a-s*|ρ*w|)),mul_nonneg hu (sq_nonneg (s*g)),
    mul_nonneg hu (sq_nonneg a),mul_nonneg hu (mul_nonneg hv (sq_nonneg a))]


/-- Quotient of the two weak integrands in (5.2), with identical test
value l₀ and test differential l on the two translated boxes. -/
def divided (A A' : Bilinear D) (u u' : D) (b b' q q' ρ h l₀ : ℝ) (l : D) :=
  ((A' u' l + b' * ρ^2 * reaction q' * l₀) -
   (A u l + b * ρ^2 * reaction q * l₀)) / h

theorem divided_eq (A A' : Bilinear D) (u u' : D) (b b' q q' ρ h l₀ : ℝ) (l : D) :
    divided A A' u u' b b' q q' ρ h l₀ l =
    flux A A' u u' h l + potential b b' q q' ρ h * l₀ := by
  simp only [divided,flux,potential,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply,smul_eq_mul,div_eq_inv_mul]
  ring

def testGrad (s t w : ℝ) (ds dt dw : D) :=
  (s^2*t^2) • dw + (2*s*t^2*w) • ds + (2*s^2*t*w) • dt

/-- The error from differentiating θ uses only the two fixed-step
energies and the gradient of q. -/
theorem Coeff.test (a : Coeff A A' b b' k C M h) {q q' s t ρ ε : ℝ}
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hq : |q| ≤ M) (hq' : |q'| ≤ M)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (u u' ds dt : D) (hdt : ‖dt‖ ≤ ε * |ρ|) :
    let dw := h⁻¹ • (u' - u)
    let w := h⁻¹ * (q' - q)
    t^2 * derivativeTest k (2*C) (s * ‖dw‖) (s * |ρ*w|) ‖u‖ |ρ*q| (‖ds‖*|w|) ≤
      divided A A' u u' b b' q q' ρ h (s^2*t^2*w) (testGrad s t w ds dt dw) +
        2*C*ε * ((s*‖dw‖)^2 + (s*|ρ*w|)^2 + ‖u‖^2) := by
  intro dw w
  let f := flux A A' u u' h
  have hb (l : D) : |w*f l| ≤ C * (‖dw‖ + ‖u‖) * (‖l‖*|w|) := by
    rw [abs_mul,mul_comm |w|,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((a.flux_bounds u u').2 l) (abs_nonneg _)
  have hc' : |w*f dt| ≤ C * (‖dw‖ + ‖u‖) * (ε*|ρ*w|) := by
    apply (hb dt).trans
    rw [abs_mul ρ w,← mul_assoc ε]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdt (abs_nonneg _))
      (by positivity)
  have h₁ := core (t := t) hc hs (norm_nonneg dw) (abs_nonneg (ρ*w)) (norm_nonneg u)
    (mul_nonneg (norm_nonneg ds) (abs_nonneg w)) (abs_nonneg (ρ*q))
    (a.flux_bounds u u').1 (a.potential_bound hq hq' ρ) (hb ds)
  have h₂ := collar hc he hs ht (norm_nonneg dw) (norm_nonneg u) hc'
  simp only [divided_eq,testGrad,map_add,map_smul,smul_eq_mul]
  exact h₁.trans (by
    dsimp only [dw,w,f] at h₂ ⊢
    linarith only [h₂])

end Levi.Transverse.Plaque
