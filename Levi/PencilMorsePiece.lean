import Levi.PencilSideBounds

/-!
# The curvature equation and trace in inverse fiber coordinates

Here f is a real first integral, g its frame unit, W a change of fiber
coordinate and v the model for f after that change. The reduced equation
is invariant through critical points of f. Only on the real boundary
do we need its derivative to be nonzero.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.Transverse Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {F : Form d} {M : Set P} {t x : ℂ} {v W g f : ℂ → ℂ}

/-- The data on one ordinary fiber of the pencil. -/
structure SliceFrame (F : Form d) (M : Set P) (t : ℂ) (v W g f : ℂ → ℂ) (x : ℂ) : Prop where
  hol : AnalyticAt ℂ f (W x)
  unit : AnalyticAt ℂ g (W x)
  nonzero : g (W x) ≠ 0
  change : AnalyticAt ℂ W x
  equal : f ∘ W =ᶠ[𝓝 x] v
  vertical : ∀ᶠ y in 𝓝 (W x), deriv f y = g y * F.A ![t,1,y] 2
  real : ∀ᶠ y in 𝓝 (W x), affinePoint (t,y) ∈ M ↔ (f y).im = 0

namespace SliceFrame
variable (D : SliceFrame F M t v W g f x)

include D

theorem off_real (hx : 0 < height (v x)) : affinePoint (t,W x) ∉ M := by
  intro h
  exact (abs_pos.mp hx) (D.equal.eq_of_nhds ▸ D.real.self_of_nhds.mp h)

theorem interior (S : SolvedPencil F M) (ht : t ∉ badParameters F M)
    (hx : 0 < height (v x)) :
    ContDiffAt ℝ ∞ (fun y => S.U (t,W y) - Real.log ‖g (W y)‖) x ∧
    planarLap (fun y => S.U (t,W y) - Real.log ‖g (W y)‖) x =
      4 * ‖deriv v x‖^2 * Real.exp (2 * (S.U (t,W x) - Real.log ‖g (W x)‖)) := by
  have hm := S.smooth ht (D.off_real hx)
  have he : planarLap (fun w => S.U (t,w)) (W x) =
      4 * ‖F.A ![t,1,W x] 2‖ ^ 2 * Real.exp (2 * S.U (t,W x)) :=
    (S.curvature _ ht _ (D.off_real hx)).2
  have hu := D.unit.comp D.change
  have hn : (g ∘ W) x ≠ 0 := D.nonzero
  have hl : ContDiffAt ℝ ∞ (fun y => Real.log ‖(g ∘ W) y‖) x :=
    ((hu.contDiffAt.restrict_scalars ℝ).norm ℂ hn).log (norm_ne_zero_iff.mpr hn)
  have hm' := hm.comp x (D.change.contDiffAt.restrict_scalars ℝ)
  refine ⟨hm'.sub hl,?_⟩
  change planarLap (fun y => ((fun w => S.U (t,w)) ∘ W) y - Real.log ‖(g ∘ W) y‖) x = _
  rw [planarLap_sub hm' hl,planarLap_log_norm hu hn,sub_zero,
    ConeMetric.lap_comp (hm.of_le (WithTop.coe_le_coe.mpr le_top)) D.change,he,
    ← D.equal.deriv_eq,deriv_comp x D.hol.differentiableAt D.change.differentiableAt,
    D.vertical.self_of_nhds,norm_mul,norm_mul,mul_sub,Real.exp_sub,
    two_mul (Real.log _),Real.exp_add,Real.exp_log (norm_pos_iff.mpr D.nonzero)]
  have hn' := norm_ne_zero_iff.mpr D.nonzero
  field_simp
  ring


theorem trace (S : SolvedPencil F M) (ht : t ∉ badParameters F M)
    {Ω : Set ℂ} (hv : ∀ y ∈ Ω, 0 < height (v y)) (hx : height (v x) = 0) :
    Tendsto (fun y => S.U (t,W y) - Real.log ‖g (W y)‖ + Real.log (2 * height (v y)))
      (𝓝[Ω] x) (𝓝 0) := by
  have hm : affinePoint (t,W x) ∈ M :=
    D.real.self_of_nhds.mpr (by rw [← D.equal.eq_of_nhds] at hx; exact abs_eq_zero.mp hx)
  have hn : F.A ![t,1,W x] 2 ≠ 0 := fun h => ht (.inr ⟨(t,W x),⟨hm,h⟩,rfl⟩)
  have hd : deriv f (W x) ≠ 0 := D.vertical.self_of_nhds.symm ▸ mul_ne_zero D.nonzero hn
  have hW := D.change.continuousAt.tendsto
  have hw : Tendsto W (𝓝[Ω] x) (𝓝[{w | affinePoint (t,w) ∉ M}] (W x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hW.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (hW.eventually D.real),
      eventually_nhdsWithin_of_eventually_nhds D.equal] with y hy he he'
    exact fun h => (abs_pos.mp (hv y hy)) (he' ▸ he.mp h)
  apply ((S.affine_trace ht hm D.hol hd D.real).comp hw).congr'
  have hp : ContinuousAt (fun w => F.A ![t,1,w] 2) (W x) :=
    (affine_diff F (t,W x) 2).continuousAt.comp (f := fun w => (t,w))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [hW.eventually D.vertical,hW.eventually (hp.eventually_ne hn),
    hW.eventually (D.unit.continuousAt.eventually_ne D.nonzero),D.equal] with y he hn hg he'
  have he'' : f (W y) = v y := he'
  rw [Function.comp_apply,straightProfile,he,he'',norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hg) (norm_ne_zero_iff.mpr hn),logHeight]
  ring

end SliceFrame

/-- A whole model piece, including the lower bound on its outer arc. -/
theorem boundary_piece_of_frame (S : SolvedPencil F M) (ht : t ∉ badParameters F M)
    {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (v W g f : ℂ → ℂ)
    (hv : ∀ x ∈ Ω, 0 < height (v x) ∧ ‖v x‖ < R)
    (hf : ∀ x ∈ closure Ω, SliceFrame F M t v W g f x)
    (hbd : ∀ x ∈ frontier Ω, 0 < height (v x) →
      ‖v x‖ = R ∧ -L ≤ S.U (t,W x) - Real.log ‖g (W x)‖) :
    BoundaryPiece Ω v (fun x => S.U (t,W x) - Real.log ‖g (W x)‖) R L := by
  refine ⟨hR,hL,hopen,hb,hv,?_,?_,?_,?_⟩
  · intro y hy
    have D := hf y (subset_closure hy)
    exact (D.hol.comp D.change).congr D.equal
  · exact fun y hy => ((hf y (subset_closure hy)).interior S ht (hv y hy).1).1
  · exact fun y hy => ((hf y (subset_closure hy)).interior S ht (hv y hy).1).2
  · intro y hy
    have D := hf y hy.1
    rcases (abs_nonneg (v y).im).eq_or_lt with h|h
    · exact .inl ⟨h.symm,D.trace S ht (fun a ha => (hv a ha).1) h.symm⟩
    · exact .inr ⟨h,(hbd y hy h).1,
        ((D.hol.comp D.change).congr D.equal).continuousAt.continuousWithinAt,
        (D.interior S ht h).1.continuousAt.continuousWithinAt,(hbd y hy h).2⟩

end Levi.ConePencil
