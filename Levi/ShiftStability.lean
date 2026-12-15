import Levi.FSBackground

/-!
# Uniform stability and contraction for the shifted projective equation

A pointwise inequality at a maximum bounds the distance between two
smooth functions by the distance between their shifted Laplacians divided
by the shift. A single approximate linear solve then improves a nonlinear
residual, up to the chosen error of the solve. Taking the infimum over
attainable errors avoids any assumption that this infimum is attained.
-/

noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology
open scoped Manifold ContDiff

variable {k r C : ℝ} {u v : P → ℝ}

private theorem smooth_continuous (hu : ∀ x, SmoothScalarAt u x) : Continuous u :=
  continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt

theorem shift_one_sided (hk : 0 < k) (hu : ∀ x, SmoothScalarAt u x)
    (hv : ∀ x, SmoothScalarAt v x)
    (hb : ∀ x, -lap u x + k * u x - (-lap v x + k * v x) ≤ C) (x : P) :
    u x - v x ≤ C / k := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set P).Nonempty from ⟨x,mem_univ _⟩)
    ((smooth_continuous hu).sub (smooth_continuous hv)).continuousOn
  have hm := lap_max u v y (hu y) (hv y) (hy.isLocalMax (univ_mem : univ ∈ 𝓝 y))
  apply (show u x - v x ≤ u y - v y from hy (mem_univ x)).trans
  apply (le_div_iff₀ hk).mpr
  linarith only [hb y,hm]

theorem shift_stability (hk : 0 < k) (hu : ∀ x, SmoothScalarAt u x)
    (hv : ∀ x, SmoothScalarAt v x)
    (hb : ∀ x, |-lap u x + k * u x - (-lap v x + k * v x)| ≤ C) (x : P) :
    |u x - v x| ≤ C / k := by
  refine abs_sub_le_iff.mpr ⟨shift_one_sided hk hu hv (fun y => (abs_le.mp (hb y)).2) x,
    shift_one_sided hk hv hu (fun y => ?_) x⟩
  linarith only [(abs_le.mp (hb y)).1]

def ShiftApproximation (k : ℝ) : Prop :=
  ∀ h : P → ℝ, Continuous h → ∀ δ : ℝ, 0 < δ →
    ∃ w : P → ℝ, (∀ x, SmoothScalarAt w x) ∧ ∀ x, |-lap w x + k * w x - h x| < δ

def attainable (k : ℝ) (H : P → ℝ → ℝ) : Set ℝ :=
  {b | ∃ w : P → ℝ, (∀ x, SmoothScalarAt w x) ∧
    ∀ x, |-lap w x + k * w x - H x (w x)| ≤ b}

variable {H : P → ℝ → ℝ}

theorem attainable_nonempty (k : ℝ)
    (hc : ∀ w : P → ℝ, Continuous w → Continuous (fun x => H x (w x))) :
    (attainable k H).Nonempty := by
  let w : P → ℝ := fun _ => 0
  have hw (x) : SmoothScalarAt w x := contMDiffAt_const
  have hd : Continuous (lap w) := smooth_continuous (fun x => lap_smooth (hw x))
  have he : Continuous (fun x => |-lap w x + k * w x - H x (w x)|) :=
    ((hd.neg.add (continuous_const.mul (smooth_continuous hw))).sub
      (hc w (smooth_continuous hw))).abs
  obtain ⟨m,hm⟩ := isCompact_univ.bddAbove_image he.continuousOn
  exact ⟨m,w,hw,fun x => hm (mem_image_of_mem _ (mem_univ x))⟩

theorem attainable_step (hk : 0 < k) (hr : 0 ≤ r) (solve : ShiftApproximation k)
    (hc : ∀ w : P → ℝ, Continuous w → Continuous (fun x => H x (w x)))
    (hl : ∀ x a b, |H x a - H x b| ≤ r * |a - b|)
    {b δ : ℝ} (hb : b ∈ attainable k H) (hδ : 0 < δ) :
    δ + r * ((δ + b) / k) ∈ attainable k H := by
  obtain ⟨w,hw,hres⟩ := hb
  obtain ⟨z,hz,herr⟩ := solve _ (hc w (smooth_continuous hw)) δ hδ
  have hh (x : P) : |-lap z x + k * z x - (-lap w x + k * w x)| ≤ δ + b := by
    refine (abs_sub_le _ (H x (w x)) _).trans (add_le_add (herr x).le ?_)
    rw [abs_sub_comm]
    exact hres x
  refine ⟨z,hz,fun x => ?_⟩
  refine (abs_sub_le _ (H x (w x)) _).trans (add_le_add (herr x).le ?_)
  rw [abs_sub_comm]
  exact (hl x _ _).trans (mul_le_mul_of_nonneg_left (shift_stability hk hz hw hh x) hr)

theorem nonlinear_of_shift (hk : 0 < k) (hr : 0 ≤ r) (hrk : r < k)
    (solve : ShiftApproximation k)
    (hc : ∀ w : P → ℝ, Continuous w → Continuous (fun x => H x (w x)))
    (hl : ∀ x a b, |H x a - H x b| ≤ r * |a - b|) {ε : ℝ} (he : 0 < ε) :
    ∃ ψ : P → ℝ, (∀ x, SmoothScalarAt ψ x) ∧
      ∀ x, |-lap ψ x + k * ψ x - H x (ψ x)| < ε := by
  have hn := attainable_nonempty k hc
  have hB : BddBelow (attainable k H) := by
    refine ⟨0,?_⟩
    rintro b ⟨w,_,hw⟩
    exact (abs_nonneg _).trans (hw (point 0))
  let a := sInf (attainable k H)
  have hle : a ≤ 0 := by
    by_contra! ha
    let δ := ((k-r)*a) / (2*(k+2*r))
    have hden : 0 < 2*(k+2*r) := by positivity
    have hδ : 0 < δ := div_pos (mul_pos (sub_pos.mpr hrk) ha) hden
    obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt hn (show a < a + δ from lt_add_of_pos_right _ hδ)
    have hstep : a ≤ δ + r * ((δ+b)/k) :=
      csInf_le hB (attainable_step hk hr solve hc hl hb hδ)
    have h₁ := mul_le_mul_of_nonneg_right hstep hk.le
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hk.ne'] at h₁
    have h₂ : δ * (2*(k+2*r)) = (k-r)*a := div_mul_cancel₀ _ hden.ne'
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hba.le hr,mul_pos (sub_pos.mpr hrk) ha]
  obtain ⟨b,⟨w,hw,hres⟩,hb⟩ := exists_lt_of_csInf_lt hn (hle.trans_lt he)
  exact ⟨w,hw,fun x => (hres x).trans_lt hb⟩

end Levi.CP2.ConeMetric
