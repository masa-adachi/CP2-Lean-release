import Levi.PencilTransition
import Levi.PencilDivisor
import Levi.PencilBoundary

/-!
# The affine contribution of a real contact

In the frame dv for v = q(t) + ξ², the vertical and horizontal components
are 2ξ and q′(t). The contact lies at ξ = 0, where the coefficient (7)
tends to zero by the boundary estimate (16). Its contribution to the
pencil sum need not vanish. We compute the remaining term from the
transition unit itself. No limiting value for the affine coefficient
is prescribed.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology

variable {G : MetricFamily} {K : Set ℂ} {z : ℂ}

/-- The metric and the exact differential in the local Morse chart. -/
def ContactData.localFamily (D : ContactData K z) : MetricFamily :=
  ⟨fun p => 2 * p.2, fun p => deriv D.q p.1, fun p => D.u p.1 p.2⟩

/-- The chart is compared with the affine frame only on regular fibers.
The unit itself is regular at the contact. No compatibility with the
auxiliary `ContactData.correction` is required. -/
structure BoundaryContact (G : MetricFamily) (K : Set ℂ) (z : ℂ) where
  data : ContactData K z
  W : ℂ × ℂ → ℂ
  g : ℂ × ℂ → ℂ
  unit : AnalyticAt ℂ g (z,0)
  unit_ne : g (z,0) ≠ 0
  overlap : ∀ᶠ t in 𝓝[Kᶜ] z, ChartTransition data.localFamily G (t,0) id W g

namespace BoundaryContact
variable (D : BoundaryContact G K z)

/-- Logarithmic derivative of the frame unit in the local fiber. -/
def slope (t : ℂ) : ℂ := fderiv ℂ D.g (t,0) (0,1) / D.g (t,0)

theorem slope_analytic : AnalyticAt ℂ D.slope z := by
  have hd : AnalyticAt ℂ (fun x => fderiv ℂ D.g x (0,1)) (z,0) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp D.unit.fderiv
  exact (hd.div D.unit D.unit_ne).comp (f := fun t => (t,0))
    (analyticAt_id.prod analyticAt_const)

theorem root : ∀ᶠ t in 𝓝[Kᶜ] z, G.p t (D.W (t,0)) = 0 :=
  D.overlap.mono fun _ h => h.target_root

theorem simple : ∀ᶠ t in 𝓝[Kᶜ] z, fderiv ℂ G.P (t,D.W (t,0)) (0,1) ≠ 0 :=
  D.overlap.mono fun _ h => h.target_simple

/-- The local coefficient is q′(t) u_ξ(0)². The source-frame correction
has sign + in (10) written in source coordinates, so it must be
subtracted to recover the affine coefficient. -/
theorem compare :
    ∀ᶠ t in 𝓝[Kᶜ] z, contribution G t (D.W (t,0)) =
      deriv D.data.q t * contactDerivative (D.data.u t)^2 -
      deriv D.data.q t * D.slope t ^ 2 / 4 := by
  filter_upwards [D.overlap] with t ht
  have hv := (hasDerivAt_const (0 : ℂ) t).prodMk (hasDerivAt_id' (0 : ℂ))
  have hP : fderiv ℂ D.data.localFamily.P (t,0) =
      (2 : ℂ) • ContinuousLinearMap.snd ℂ ℂ ℂ :=
    ((hasFDerivAt_snd (𝕜 := ℂ) (p := (t,(0:ℂ)))).const_mul 2).fderiv
  have hQ : fderiv ℂ D.data.localFamily.Q (t,0) (0,1) = 0 :=
    (ht.sourceQ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hv).deriv.symm.trans
      (deriv_const _ (deriv D.data.q t))
  have hU (a : ℂ) : fderiv ℝ D.data.localFamily.U (t,0) (0,a) =
      fderiv ℝ (D.data.u t) 0 a :=
    (DFunLike.congr_fun (ht.sourceU.hasFDerivAt.comp (0 : ℂ)
      ((hasFDerivAt_const (𝕜 := ℝ) t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ)))).fderiv a).symm
  have he := ht.frame_corrected
  simp only [id_eq,deriv_id,one_mul] at he
  have hm : contribution G t (D.W (t,0)) =
      frameCoeff G.P G.Q G.U (t,D.W (t,0)) :=
    moving_frame (s := fun _ => D.W (t,0)) (p := (t,D.W (t,0))) rfl
      ht.targetP ht.targetQ ht.targetU
  rw [hm,eq_sub_of_add_eq he.symm]
  have hS (a b : ℂ) : ContinuousLinearMap.snd ℂ ℂ ℂ (a,b) = b := rfl
  simp only [frameCoeff,coeff,frameCorrection,hP,hQ,metricDerivative,hU,contactDerivative,
    ContinuousLinearMap.smul_apply,hS,smul_eq_mul,
    show D.data.localFamily.Q (t,0) = deriv D.data.q t from rfl,slope]
  ring

/-- The common limit from both sides, including the actual frame term. -/
theorem tendsto :
    Tendsto (fun t => contribution G t (D.W (t,0))) (𝓝[Kᶜ] z)
      (𝓝 (-(deriv D.data.q z * D.slope z ^ 2) / 4)) := by
  have hq : Tendsto (deriv D.data.q) (𝓝[Kᶜ] z) (𝓝 (deriv D.data.q z)) :=
    D.data.hol.deriv.continuousAt.continuousWithinAt.tendsto
  have hg : Tendsto D.slope (𝓝[Kᶜ] z) (𝓝 (D.slope z)) :=
    D.slope_analytic.continuousAt.continuousWithinAt.tendsto
  have he := (hq.mul (D.data.derivative_tendsto.pow 2)).sub
    ((hq.mul (hg.pow 2)).div_const (4:ℂ))
  simp only [show (0:ℂ)^2 = 0 by norm_num,mul_zero,zero_sub,← neg_div] at he
  exact he.congr' (D.compare.mono fun _ ht => ht.symm)

theorem has_limit :
    ∃ b, Tendsto (fun t => contribution G t (D.W (t,0))) (𝓝[Kᶜ] z) (𝓝 b) :=
  ⟨_,D.tendsto⟩

end BoundaryContact
end Levi.ConePencil
