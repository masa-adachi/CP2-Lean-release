import Levi.Hyperplane
import Mathlib.Analysis.Calculus.DSlope

/-!
# Strict improvement at a closest pair

Write Qᵣ(u,v) = Re⟨u,v⟩ − r (|u|² + |v|²)/2. If r < 1 then Qᵣ is
positive on the punctured diagonal. Two holomorphic curves at level zero
with the same nonzero leading displacement cannot remain in Qᵣ ≤ 0.
Indeed, the linear part of Qᵣ is the real part of a holomorphic function
and would attain a strict local maximum at zero. The proof works at
arbitrary order of contact and needs no differentiability of the leading
coefficient functions beyond continuity at zero.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology
open scoped ComplexConjugate

def dot (v w : Vec) : ℂ := ∑ j, v j * conj (w j)

theorem dot_self (v : Vec) : dot v v = (weight v : ℂ) := by
  simp [dot, weight, Complex.mul_conj, Complex.sq_norm]

theorem dot_conj (v w : Vec) : conj (dot v w) = dot w v := by
  simp [dot, map_sum, mul_comm]

theorem dot_smul_left (c : ℂ) (v w : Vec) : dot (c • v) w = c * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_smul_right (c : ℂ) (v w : Vec) : dot v (c • w) = conj c * dot v w := by
  rw [← dot_conj, dot_smul_left, map_mul, dot_conj]

theorem dot_sub_left (u v w : Vec) : dot (u-v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right (u v w : Vec) : dot u (v-w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem continuous_dot : Continuous (fun p : Vec × Vec => dot p.1 p.2) :=
  continuous_finset_sum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul
    (Complex.continuous_conj.comp ((continuous_apply i).comp continuous_snd))

theorem dot_re_swap (u v : Vec) : (dot u v).re = (dot v u).re := by
  rw [← dot_conj v u, Complex.conj_re]

theorem weight_sub (u v : Vec) :
    weight (u-v) = weight u + weight v - 2 * (dot u v).re := by
  have h := congrArg Complex.re (dot_self (u-v))
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_self, dot_self] at h
  simp only [Complex.sub_re, Complex.ofReal_re, dot_re_swap v u] at h
  linarith

namespace Closest

def Q (r : ℝ) (u v : Vec) := (dot u v).re - r/2 * (weight u + weight v)

def linearPart (r : ℝ) (a b u v : Vec) : ℂ :=
  dot u b + dot v a - (r : ℂ) * (dot u a + dot v b)

theorem expand (r : ℝ) (a b u v : Vec) :
    Q r u v = Q r a b + (linearPart r a b (u-a) (v-b)).re + Q r (u-a) (v-b) := by
  unfold Q linearPart
  simp only [dot_sub_left, dot_sub_right, weight_sub, dot_self, Complex.sub_re,
    Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, dot_re_swap a v, dot_re_swap b a]
  ring

theorem Q_smul (r : ℝ) (u v : Vec) (z : ℂ) :
    Q r (z • u) (z • v) = ‖z‖^2 * Q r u v := by
  unfold Q
  rw [dot_smul_left, dot_smul_right, ← mul_assoc, Complex.mul_conj, weight_smul,
    weight_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, ← Complex.sq_norm]
  ring

theorem positive_near_diagonal {r : ℝ} (hr : r < 1) {U V : ℂ → Vec}
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (he : U 0 = V 0) (hn : U 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), 0 < Q r (U z) (V z) := by
  have hc : ContinuousAt (fun z : ℂ => Q r (U z) (V z)) 0 :=
    (Complex.continuous_re.continuousAt.comp
      (continuous_dot.continuousAt.comp (hU.prodMk_nhds hV))).sub
      (continuousAt_const.mul
        ((continuous_weight.continuousAt.comp hU).add (continuous_weight.continuousAt.comp hV)))
  apply hc.eventually (lt_mem_nhds _)
  dsimp only [Q]
  rw [← he, dot_self, Complex.ofReal_re]
  nlinarith [mul_pos (sub_pos.mpr hr) (weight_pos hn)]

private theorem diff_dot {x : ℂ → Vec} {z : ℂ} (h : DifferentiableAt ℂ x z) (v : Vec) :
    DifferentiableAt ℂ (fun t => dot (x t) v) z :=
  DifferentiableAt.sum fun j _ => (differentiableAt_pi.mp h j).mul_const _

theorem diff_linearPart {r : ℝ} {a b : Vec} {x y : ℂ → Vec} {z : ℂ}
    (hx : DifferentiableAt ℂ x z) (hy : DifferentiableAt ℂ y z) :
    DifferentiableAt ℂ (fun t => linearPart r a b (x t-a) (y t-b)) z := by
  have hu := hx.sub_const a
  have hv := hy.sub_const b
  exact ((diff_dot hu b).add (diff_dot hv a)).sub
    (((diff_dot hu a).add (diff_dot hv b)).const_mul _)

end Closest

open Closest

/-- Equal leading displacement is incompatible with a distinct closest pair. -/
theorem no_matching_lead {x y : ℂ → Vec} {r : ℝ} {k : ℕ} {U V : ℂ → Vec}
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hx0 : weight (x 0) = 1) (hy0 : weight (y 0) = 1)
    (hxy : (dot (x 0) (y 0)).re = r) (hr : r < 1)
    (hU : ContinuousAt U 0) (hV : ContinuousAt V 0) (he : U 0 = V 0) (hn : U 0 ≠ 0)
    (hxU : ∀ᶠ z in 𝓝 (0 : ℂ), x z - x 0 = z ^ k • U z)
    (hyV : ∀ᶠ z in 𝓝 (0 : ℂ), y z - y 0 = z ^ k • V z)
    (hbound : ∀ᶠ z in 𝓝 (0 : ℂ),
      (dot (x z) (y z)).re ≤ r / 2 * (weight (x z) + weight (y z))) : False := by
  let f := fun z => linearPart r (x 0) (y 0) (x z - x 0) (y z - y 0)
  let g := fun z => Complex.exp (f z)
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [hx.eventually_analyticAt, hy.eventually_analyticAt] with z hz hz'
    exact (diff_linearPart hz.differentiableAt hz'.differentiableAt).cexp
  have hzero : Q r (x 0) (y 0) = 0 := by
    unfold Q
    rw [hx0, hy0, hxy]
    ring
  have hf : (f 0).re = 0 := by simp [f, linearPart, dot]
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → ‖g z‖ < ‖g 0‖ := by
    filter_upwards [hxU, hyV, hbound, positive_near_diagonal hr hU hV he hn]
      with z ha hb hc hp hne
    have hq : 0 < Q r (x z - x 0) (y z - y 0) := by
      rw [ha, hb, Q_smul]
      exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (pow_ne_zero k hne))) hp
    have hu : Q r (x z) (y z) ≤ 0 := sub_nonpos.mpr hc
    rw [expand r (x 0) (y 0), hzero, zero_add] at hu
    simp only [g, Complex.norm_exp, Real.exp_lt_exp, hf]
    unfold f
    linarith
  have hmax : IsLocalMax (norm ∘ g) 0 := by
    filter_upwards [hs] with z hz
    rcases eq_or_ne z 0 with rfl | hne
    · exact le_rfl
    · exact (hz hne).le
  have hc := Complex.eventually_eq_of_isLocalMax_norm hd hmax
  obtain ⟨z,hz,heq,hle⟩ := (eventually_mem_nhdsWithin.and
    ((hc.and hs).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))).exists
  exact (hle hz).ne (congrArg norm heq)

/-- Immersed discs only require equal nonzero first derivatives. -/
theorem no_matching_derivative {x y : ℂ → Vec} {r : ℝ}
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hx0 : weight (x 0) = 1) (hy0 : weight (y 0) = 1)
    (hxy : (dot (x 0) (y 0)).re = r) (hr : r < 1)
    (he : deriv x 0 = deriv y 0) (hn : deriv x 0 ≠ 0)
    (hbound : ∀ᶠ z in 𝓝 (0 : ℂ),
      (dot (x z) (y z)).re ≤ r / 2 * (weight (x z) + weight (y z))) : False := by
  refine no_matching_lead (k := 1) hx hy hx0 hy0 hxy hr
    (continuousAt_dslope_same.mpr hx.differentiableAt)
    (continuousAt_dslope_same.mpr hy.differentiableAt)
    (by simpa using he) (by simpa using hn) ?_ ?_ hbound
  · exact Eventually.of_forall fun z => by simpa using (sub_smul_dslope x 0 z).symm
  · exact Eventually.of_forall fun z => by simpa using (sub_smul_dslope y 0 z).symm

end Levi.CP2
