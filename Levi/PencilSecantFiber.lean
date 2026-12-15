import Levi.PencilSecant
import Levi.PencilQuotients
import Levi.PencilSpatial

/-!
# Interior secant equations in an omitted-point chart

The polynomial coefficient is smooth jointly in the parameter and the
spatial coordinate, including at multiple zeros. The initial forcing
estimate does not require bounds on any parameter derivative.
-/

noncomputable section
namespace Levi.ConePencil.SolvedPencil
open Levi.CP2 Levi.Transverse Filter Topology Set
open scoped ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {D : Set ℂ} {z w : ℂ}
  (S : SolvedPencil F M) (a : ℂ)

private def weight (F : Form d) (a : ℂ) (p : ℂ × ℂ) := 4 * ‖omittedP F p.1 a p.2‖^2

private theorem weight_smooth (F : Form d) (a : ℂ) (p : ℂ × ℂ) :
    ContDiffAt ℝ ∞ (weight F a) p :=
  contDiffAt_const.mul (((omittedFamily_holP F a (fun _ => 0) p).contDiffAt.restrict_scalars ℝ).norm_sq ℂ)

private theorem weight_regular (hM : IsClosed M) (hz : z ∉ badParameters F M)
    (hk : IsClosed (badParameters F M)) (hm : omittedPoint z a w ∉ M) :
    ∀ᶠ p in 𝓝 (z,w), 0 ≤ weight F a p ∧
      ContDiffAt ℝ ∞ (Function.curry (S.localU a) p.1) p.2 ∧
      planarLap (Function.curry (S.localU a) p.1) p.2 =
        weight F a p * Real.exp (2 * S.localU a p) := by
  filter_upwards [continuousAt_fst.eventually (hk.isOpen_compl.mem_nhds hz),
    (omittedPoint_joint a).continuousAt.eventually (hM.isOpen_compl.mem_nhds hm)] with p hp hs
  have hu := S.local_smooth a hp hs
  exact ⟨by unfold weight; positivity,hu,S.local_equation a hp hs hM hu⟩

/-- Local forcing is bounded independently of the size of the quotient. -/
theorem secant_estimate (e : ℂ) (hM : IsClosed M) (hz : z ∉ badParameters F M)
    (hk : IsClosed (badParameters F M)) (hm : omittedPoint z a w ∉ M)
    (h : ContinuousAt (S.localU a) (z,w)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ p in paramFilter z ×ˢ 𝓝 w,
      ContDiffAt ℝ ∞ (fiberQuot (Function.curry (S.localU a)) e p.1) p.2 ∧
      ∃ c : ℝ, 0 ≤ c ∧ |planarLap (fiberQuot (Function.curry (S.localU a)) e p.1) p.2 -
        c * fiberQuot (Function.curry (S.localU a)) e p.1 p.2| ≤ B :=
  secant_core (U := Function.curry (S.localU a)) e h (weight_smooth F a (z,w))
    (S.weight_regular a hM hz hk hm)

/-- After the maximum principle supplies the quotient bound, compactness
applies to the linearized equation on the whole reference domain. -/
theorem interior_quotient (e : ℂ) (hM : IsClosed M) (hz : z ∉ badParameters F M)
    (hk : IsClosed (badParameters F M)) (hD : ∀ w ∈ D, omittedPoint z a w ∉ M)
    (h : ∀ w ∈ D, ContinuousAt (S.localU a) (z,w))
    (hb : ∀ w ∈ D, ∃ C : ℝ, ∀ᶠ p in paramFilter z ×ˢ 𝓝 w,
      |fiberQuot (Function.curry (S.localU a)) e p.1 p.2| ≤ C) :
    ∃ c g, InteriorQuotient (Function.curry (S.localU a)) z e D c g := by
  let c (w : ℂ) := 2 * weight F a (z,w) * Real.exp (2 * S.localU a (z,w))
  let g (w : ℂ) := fderiv ℝ (weight F a) (z,w) (e,0) * Real.exp (2 * S.localU a (z,w))
  refine ⟨c,g,⟨?_,?_,?_,hb,?_⟩⟩
  · intro w _
    unfold c weight
    positivity
  · intro w hw
    have hi : ContDiffAt ℝ ∞ (fun t => (z,t)) w := contDiffAt_const.prodMk contDiffAt_id
    have he : ContDiffAt ℝ ∞ (fun t => Real.exp (2 * S.localU a (z,t))) w :=
      (contDiffAt_const.mul (S.local_smooth a hz (hD w hw))).exp
    have ha := weight_smooth F a (z,w)
    have hd := ((ha.fderiv_right (m := ∞) (by simp)).comp w hi).clm_apply
      (contDiffAt_const (c := (e,(0:ℂ))))
    exact ⟨(contDiffAt_const.mul (ha.comp w hi)).mul he,hd.mul he⟩
  · intro K hc hK
    have ht : ∀ᶠ t in 𝓝 z, ∀ x ∈ K, omittedPoint t a x ∉ M :=
      hc.eventually_forall_of_forall_eventually fun x hx =>
        ((omittedPoint_joint a).continuousAt (x := (z,x))).preimage_mem_nhds
          (hM.isOpen_compl.mem_nhds (hD x (hK hx)))
    filter_upwards [hk.isOpen_compl.mem_nhds hz,ht] with t ht' ho x hx
    exact S.local_smooth a ht' (ho x hx)
  · intro w hw
    exact secant_residual (U := Function.curry (S.localU a)) e (h w hw) (weight_smooth F a (z,w))
      (S.weight_regular a hM hz hk (hD w hw)) (hb w hw)

end Levi.ConePencil.SolvedPencil
