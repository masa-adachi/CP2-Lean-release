import Levi.PencilQuotients
import Levi.PencilHeight

/-!
# Limits with a common singular boundary term

Each subsequential limit solves the same linearized equation. Near
the boundary a common correction, which can be unbounded, brings every
limit within a constant times the height of zero. Subtract one fixed
limit to obtain the homogeneous Dirichlet problem.
-/
noncomputable section
namespace Levi.ConePencil.InteriorQuotient
open Set Filter Topology Levi.Transverse PlanarCompact
open scoped ContDiff

variable {U : ℂ → ℂ → ℝ} {z e w : ℂ} {D : Set ℂ} {c g : ℂ → ℝ}
  {Y : HeightRegions D} {C : ℝ} {b : ℂ → ℝ}

private structure Profile (Y : HeightRegions D) (C : ℝ) (c g b u : ℂ → ℝ) : Prop where
  regular : ∀ x ∈ D, ContDiffAt ℝ ∞ u x
  equation : ∀ x ∈ D, planarLap u x - c x * u x = g x
  edge : ∀ x ∈ Y.collar, |u x + b x| ≤ C * Y.y x

private theorem Profile.difference {u v : ℂ → ℝ} (hu : Profile Y C c g b u)
    (hv : Profile Y C c g b v) (ho : IsOpen D) :
    Linearized D c (fun _ => 0) (fun x => u x - v x) where
  smooth x hx := (hu.regular x hx).sub (hv.regular x hx)
  equation x hx := by
    rw [planarLap_sub (hu.regular x hx) (hv.regular x hx)]
    linarith [hu.equation x hx,hv.equation x hx]
  trace p hp := by
    have hz : Y.y p = 0 := by
      have hl : 0 ≤ Y.y p := closure_minimal (show D ⊆ {x | 0 ≤ Y.y x} from
        fun x h => ((Y.positive x).mp h).le) (isClosed_le continuous_const Y.cont) hp.1
      exact le_antisymm (le_of_not_gt fun h => hp.2 (ho.interior_eq.symm ▸
        (Y.positive p).mpr h)) hl
    have hy := (Y.cont.continuousAt (x := p)).tendsto.mono_left (nhdsWithin_le_nhds (s := D))
    rw [hz] at hy
    have hl := hy.const_mul (2*C)
    rw [mul_zero] at hl
    apply squeeze_zero_norm' _ hl
    filter_upwards [hy.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3)),
      self_mem_nhdsWithin] with x hh hx
    have h : x ∈ Y.collar := ⟨(Y.positive x).mp hx,hh⟩
    rw [Real.norm_eq_abs, ← add_sub_add_right_eq_sub (u x) (v x) (b x)]
    exact (abs_sub _ _).trans ((add_le_add (hu.edge x h) (hv.edge x h)).trans_eq (by ring))

variable (Q : InteriorQuotient U z e D c g)
  (ho : IsOpen D) (T : (ℂ × ℝ) → ℂ → ℂ)
  (ht : ∀ w ∈ Y.collar, Tendsto (fun p => T p w) (paramFilter z) (𝓝 w))
  (he : ∀ w ∈ Y.collar, ∀ p : ℕ → ℂ × ℝ, Tendsto p atTop (paramFilter z) →
    ∀ r : ℝ, Tendsto (fun n => fiberQuot U e (p n) (T (p n) w)) atTop (𝓝 r) →
      |r + b w| ≤ C * Y.y w)

include Q ho ht he

set_option maxHeartbeats 400000 in
private theorem extract_profile {p : ℕ → ℂ × ℝ} {v : ℕ → ℂ} (hw : w ∈ D)
    (hp : Tendsto p atTop (paramFilter z)) (hv : Tendsto v atTop (𝓝 w)) :
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ Profile Y C c g b u ∧
      Tendsto (fun n => fiberQuot U e (p (σ n)) (v (σ n))) atTop (𝓝 (u w)) := by
  obtain ⟨σ,u,hσ,hs,hu,hl⟩ := Q.compact ho hp
  have hp' := hp.comp hσ.tendsto_atTop
  refine ⟨σ,u,hσ,⟨hs,?_,?_⟩,(hu.lim w hw).comp (tendsto_id.prodMk (hv.comp hσ.tendsto_atTop))⟩
  · intro x hx
    have hx' := tendsto_id.prodMk (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ)))
    exact tendsto_nhds_unique_of_eventuallyEq (((hl.lim x hx).comp hx').sub
      (((hu.lim x hx).comp hx').const_mul (c x)))
      ((Q.residual x hx).comp (hp'.prodMk (tendsto_const_nhds (x := x)))) (Eventually.of_forall fun _ => rfl)
  · intro x hx
    exact he x hx _ hp' _ ((hu.lim x (Y.collar_inside hx)).comp
      (tendsto_id.prodMk ((ht x hx).comp hp')))

theorem moving_of_trace (hw : w ∈ D) : Nonempty (MovingLimits U (z,w) e) := by
  obtain ⟨p,hp⟩ := ((𝓝 z) ×ˢ (𝓝[≠] (0:ℝ))).exists_seq_tendsto
  obtain ⟨_,v,_,hv,_⟩ := Q.extract_profile ho T ht he hw hp (tendsto_const_nhds (x := w))
  let A : ParameterLimits (fun t => U t w) z e := {
    domain := D
    isOpen := ho
    bounded := Y.bounded
    coeff := c
    source := fun _ => 0
    nonneg := Q.nonneg
    readout := fun u => u w + v w
    local_eq := fun h => congrArg (· + v w) (h hw)
    extract := fun q hq => by
      obtain ⟨σ,u,hσ,hu,hl⟩ := Q.extract_profile ho T ht he hw hq (tendsto_const_nhds (x := w))
      exact ⟨σ,_,hσ,hu.difference hv ho,by simpa only [sub_add_cancel] using hl⟩ }
  refine ⟨⟨A,fun q hq => ?_⟩⟩
  have hp' : Tendsto (fun n => ((q n).1.1,(q n).2)) atTop (paramFilter z) :=
    hq.fst.fst_nhds.prodMk hq.snd
  obtain ⟨σ,u,hσ,hu,hl⟩ := Q.extract_profile ho T ht he hw hp' hq.fst.snd_nhds
  refine ⟨σ,_,hσ,hu.difference hv ho,?_⟩
  change Tendsto _ _ (𝓝 (u w - v w + v w))
  rwa [sub_add_cancel]

end Levi.ConePencil.InteriorQuotient
