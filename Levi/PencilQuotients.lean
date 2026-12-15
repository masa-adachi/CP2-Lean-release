import Levi.PencilCompact

/-!
# Compactness for the parameter quotients in Section 3

A local bound on the scalar quotient and convergence of its linearized
residual give a local bound on its Laplacian. Planar compactness and the
closed graph of the Laplacian then give a smooth limit satisfying the
linearized equation. The same subsequence works for spatial derivatives
at moving points, by the interior gradient estimate. No bounds on
derivatives of the quotient are required.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Levi.Transverse PlanarCompact MovingLimits
open scoped ContDiff

/-- Interior estimates shared by the fixed and moving chart arguments.
A singular boundary term is allowed here. -/
structure InteriorQuotient (U : ℂ → ℂ → ℝ) (z e : ℂ) (D : Set ℂ) (c g : ℂ → ℝ) : Prop where
  nonneg : ∀ w ∈ D, 0 ≤ c w
  smooth : ∀ w ∈ D, ContDiffAt ℝ ∞ c w ∧ ContDiffAt ℝ ∞ g w
  regular : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ t in 𝓝 z, ∀ w ∈ K, ContDiffAt ℝ ∞ (U t) w
  bound : ∀ w ∈ D, ∃ M : ℝ, ∀ᶠ p in paramFilter z ×ˢ 𝓝 w, |fiberQuot U e p.1 p.2| ≤ M
  residual : ∀ w ∈ D, Tendsto (fun p : (ℂ × ℝ) × ℂ =>
    planarLap (fiberQuot U e p.1) p.2 - c p.2 * fiberQuot U e p.1 p.2)
    (paramFilter z ×ˢ 𝓝 w) (𝓝 (g w))

namespace InteriorQuotient
variable {U : ℂ → ℂ → ℝ} {z e w : ℂ} {D : Set ℂ} {c g : ℂ → ℝ}
variable (Q : InteriorQuotient U z e D c g)
include Q

/-- The spatial derivative of the quotient agrees with the quotient
of spatial derivatives, wherever both fibers are smooth. -/
private theorem regular_quot (K : Set ℂ) (hc : IsCompact K) (hk : K ⊆ D) :
    ∀ᶠ p in paramFilter z, ∀ x ∈ K, ContDiffAt ℝ ∞ (fiberQuot U e p) x ∧
      ∀ v, fderiv ℝ (fiberQuot U e p) x v = fiberQuot (directional U v) e p x := by
  have h₁ : Tendsto Prod.fst (paramFilter z) (𝓝 z) := tendsto_fst
  have h₂ : Tendsto (@Prod.snd ℂ ℝ) (paramFilter z) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have h₃ : Tendsto (fun p : ℂ × ℝ => p.1 + p.2 • e) (paramFilter z) (𝓝 z) := by
    simpa using h₁.add (h₂.smul (tendsto_const_nhds (x := e)))
  filter_upwards [h₁.eventually (Q.regular K hc hk),h₃.eventually (Q.regular K hc hk)]
    with p hp hq x hx
  have ha := hq x hx
  have hb := hp x hx
  refine ⟨contDiffAt_const.mul (ha.sub hb),fun v => ?_⟩
  have hd := (((ha.differentiableAt (by simp)).hasFDerivAt.sub
    (hb.differentiableAt (by simp)).hasFDerivAt).const_mul p.2⁻¹).fderiv
  unfold fiberQuot paramQuot directional
  rw [hd]
  rfl

private theorem bounded (ho : IsOpen D) {p : ℕ → ℂ × ℝ}
    (hp : Tendsto p atTop (paramFilter z)) : BoundedTail D (fun n => fiberQuot U e (p n)) := by
  intro x hx
  obtain ⟨M,hM⟩ := Q.bound x hx
  let A := |c x| + 1
  let B := |g x| + 1
  have hc := (Q.smooth x hx).1.continuousAt.abs.eventually
    (gt_mem_nhds (show |c x| < A by unfold A; linarith))
  have hg := (Q.residual x hx).abs.eventually
    (gt_mem_nhds (show |g x| < B by unfold B; linarith))
  obtain ⟨K,⟨hK,hk⟩,hd⟩ := (compact_basis_nhds _).mem_iff.mp (ho.mem_nhds hx)
  refine ⟨max 1 (max M (B + A * M)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  have hm := hp.prodMap (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)
  filter_upwards [hm.eventually hM,hm.eventually hg,tendsto_snd.eventually hc,
    tendsto_snd.eventually hK,tendsto_fst.eventually (hp.eventually (Q.regular_quot K hk hd))] with y hm hb ha hy hs
  refine ⟨(hs _ hy).1,hm.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  apply le_trans _ ((le_max_right _ _).trans (le_max_right _ _))
  let v := fiberQuot U e (p y.1)
  change |planarLap v y.2| ≤ B + A * M
  rw [← sub_add_cancel (planarLap v y.2) (c y.2 * v y.2)]
  refine (abs_add_le _ _).trans (add_le_add hb.le ?_)
  rw [abs_mul]
  exact mul_le_mul ha.le hm (abs_nonneg _) (by unfold A; positivity)

/-- A single subsequence works for every interior point and its
Laplacian, with locally uniform convergence for both fields. -/
theorem compact (ho : IsOpen D) {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z)) :
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ (∀ x ∈ D, ContDiffAt ℝ ∞ u x) ∧
      Joint D (fun n => fiberQuot U e (p (σ n))) u ∧
      Joint D (fun n => planarLap (fiberQuot U e (p (σ n)))) (planarLap u) := by
  let v := fun n => fiberQuot U e (p n)
  obtain ⟨σ,F,hσ,hF⟩ := PlanarCompact.extract ho (fun _ => v) (fun _ => Q.bounded ho hp)
  let u := F 0
  have hu : Joint D (fun n => v (σ n)) u := hF 0
  let G := fun x => g x + c x * u x
  have hg : Joint D (fun n => planarLap (v (σ n))) G := by
    refine ⟨?_,fun x hx => ?_⟩
    · exact (show ContinuousOn g D from fun y hy =>
        (Q.smooth y hy).2.continuousAt.continuousWithinAt).add
        ((show ContinuousOn c D from fun y hy =>
          (Q.smooth y hy).1.continuousAt.continuousWithinAt).mul hu.cont)
    · have h₁ := (Q.residual x hx).comp
        ((hp.comp hσ.tendsto_atTop).prodMap (tendsto_id (α := ℂ)))
      have h₂ := (Q.smooth x hx).1.continuousAt.tendsto.comp
        (tendsto_snd (f := (atTop : Filter ℕ)))
      exact (h₁.add (h₂.mul (hu.lim x hx))).congr (fun _ => sub_add_cancel _ _)
  have hs := smooth_limit (v := fun _ n => v (σ n)) (F := fun _ => u) (G := fun _ => G) ho
    (fun _ => Q.bounded ho (hp.comp hσ.tendsto_atTop)) (fun _ => hu) (fun _ => hg)
    (fun n hh _ => by
      have hn : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      exact (show ContDiffOn ℝ n g D from fun y hy =>
        ((Q.smooth y hy).2.of_le hn).contDiffWithinAt).add
        ((show ContDiffOn ℝ n c D from fun y hy =>
          ((Q.smooth y hy).1.of_le hn).contDiffWithinAt).mul (hh 0))) 0
  refine ⟨σ,u,hσ,fun x hx => (hs x hx).1,hu,⟨hg.cont.congr (fun x hx => (hs x hx).2),?_⟩⟩
  intro x hx
  rw [(hs x hx).2]
  exact hg.lim x hx

end InteriorQuotient

/-- Estimates on the pulled-back functions in the reference fiber.
The coefficient and the limiting forcing are smooth only in the
interior. Both the quotient bound and the residual limit are local. -/
structure QuotientBounds (U : ℂ → ℂ → ℝ) (z e : ℂ) (D : Set ℂ) (c g : ℂ → ℝ) : Prop where
  nonneg : ∀ w ∈ D, 0 ≤ c w
  smooth : ∀ w ∈ D, ContDiffAt ℝ ∞ c w ∧ ContDiffAt ℝ ∞ g w
  regular : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ t in 𝓝 z, ∀ w ∈ K, ContDiffAt ℝ ∞ (U t) w
  bound : ∀ w ∈ D, ∃ M : ℝ, ∀ᶠ p in paramFilter z ×ˢ 𝓝 w, |fiberQuot U e p.1 p.2| ≤ M
  residual : ∀ w ∈ D, Tendsto (fun p : (ℂ × ℝ) × ℂ =>
    planarLap (fiberQuot U e p.1) p.2 - c p.2 * fiberQuot U e p.1 p.2)
    (paramFilter z ×ˢ 𝓝 w) (𝓝 (g w))
  collar : ∀ x ∈ frontier D, ∀ δ : ℝ, 0 < δ →
    ∀ᶠ w in 𝓝[D] x, ∀ᶠ p in paramFilter z, |fiberQuot U e p w| ≤ δ

namespace QuotientBounds
variable {U : ℂ → ℂ → ℝ} {z e w : ℂ} {D : Set ℂ} {c g : ℂ → ℝ}
variable (Q : QuotientBounds U z e D c g)
/-- Forget the boundary condition while retaining the original public
constructor and projection types for fixed-boundary problems. -/
theorem toInteriorQuotient (Q : QuotientBounds U z e D c g) : InteriorQuotient U z e D c g :=
  ⟨Q.nonneg,Q.smooth,Q.regular,Q.bound,Q.residual⟩

include Q

/-- A single subsequence works for every interior point and its
Laplacian, with locally uniform convergence for both fields. -/
theorem compact (ho : IsOpen D) {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z)) :
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ (∀ x ∈ D, ContDiffAt ℝ ∞ u x) ∧
      Joint D (fun n => fiberQuot U e (p (σ n))) u ∧
      Joint D (fun n => planarLap (fiberQuot U e (p (σ n)))) (planarLap u) :=
  Q.toInteriorQuotient.compact ho hp

omit Q in
private theorem pointed {ι : Type} {l : Filter ι} {f : ι × ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hf : Tendsto f (l ×ˢ 𝓝 x) (𝓝 r)) : Tendsto (fun i => f (i,x)) l (𝓝 r) :=
  hf.comp (tendsto_id.prodMk tendsto_const_nhds)

omit Q in
private theorem values {v : ℕ → ℂ → ℝ} {u : ℂ → ℝ}
    (hs : ∀ x ∈ D, ContDiffAt ℝ ∞ u x) (hu : Joint D v u)
    (hl : Joint D (fun n => planarLap (v n)) (planarLap u)) (x : ℂ) (hx : x ∈ D) :
    ContDiffAt ℝ ∞ u x ∧ Tendsto (fun n => v n x) atTop (𝓝 (u x)) ∧
      Tendsto (fun n => planarLap (v n) x) atTop (𝓝 (planarLap u x)) :=
  ⟨hs x hx,pointed (hu.lim x hx),pointed (hl.lim x hx)⟩

/-- Recover the scalar control used in the linearized uniqueness argument. -/
theorem control (ho : IsOpen D) : QuotientControl U z e D c g where
  nonneg := Q.nonneg
  residual x hx := pointed (Q.residual x hx)
  collar := Q.collar
  compact p hp := by
    obtain ⟨σ,u,hσ,hs,hu,hl⟩ := Q.compact ho hp
    exact ⟨σ,u,hσ,values hs hu hl⟩

/-- Evaluation at moving points requires no additional compactness hypothesis. -/
def moving (ho : IsOpen D) (hb : Bornology.IsBounded D) (hw : w ∈ D) :
    MovingLimits U (z,w) e := by
  apply (Q.control ho).moving ho hb hw
  intro p v hp hv
  obtain ⟨σ,u,hσ,hs,hu,hl⟩ := Q.compact ho hp
  exact ⟨σ,u,hσ,values hs hu hl,
    (hu.lim w hw).comp (tendsto_id.prodMk (hv.comp hσ.tendsto_atTop))⟩

/-- The same limit function solves the linearized problem and determines
the quotient limits of all first spatial derivatives. -/
theorem jets (ho : IsOpen D) {p : ℕ → ℂ × ℝ} (hp : Tendsto p atTop (paramFilter z)) :
    ∃ (σ : ℕ → ℕ) (u : ℂ → ℝ), StrictMono σ ∧ Linearized D c g u ∧
      ∀ x ∈ D, ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 x) →
        Tendsto (fun n => fiberQuot U e (p (σ n)) (v (σ n))) atTop (𝓝 (u x)) ∧
        ∀ a, Tendsto (fun n => fiberQuot (directional U a) e (p (σ n)) (v (σ n)))
          atTop (𝓝 (fderiv ℝ u x a)) := by
  obtain ⟨σ,u,hσ,hs,hu,hl⟩ := Q.compact ho hp
  have ht := hp.comp hσ.tendsto_atTop
  refine ⟨σ,u,hσ,(Q.control ho).linearized ht (values hs hu hl),?_⟩
  intro x hx v hv
  have hv' := hv.comp hσ.tendsto_atTop
  refine ⟨(hu.lim x hx).comp (tendsto_id.prodMk hv'),fun a => ?_⟩
  have hd := moving_gradient ho hs hu hl (fun K hc hk =>
    (ht.eventually (Q.toInteriorQuotient.regular_quot K hc hk)).mono (fun _ hn y hy => (hn y hy).1)) x hx hv'
  obtain ⟨K,⟨hK,hk⟩,he⟩ := (compact_basis_nhds _).mem_iff.mp (ho.mem_nhds hx)
  apply (((ContinuousLinearMap.apply ℝ ℝ a).continuous.tendsto _).comp hd).congr'
  filter_upwards [hv'.eventually hK,ht.eventually (Q.toInteriorQuotient.regular_quot K hk he)] with n hn ht'
  exact (ht' _ hn).2 a

/-- Reading the linearized solution by a spatial derivative at one point. -/
def directional_base (ho : IsOpen D) (hb : Bornology.IsBounded D) (hw : w ∈ D) (a : ℂ) :
    ParameterLimits (fun t => directional U a t w) z e where
  domain := D
  isOpen := ho
  bounded := hb
  coeff := c
  source := g
  nonneg := Q.nonneg
  readout u := fderiv ℝ u w a
  local_eq h := by
    rename_i u v
    have he : u =ᶠ[𝓝 w] v := by
      filter_upwards [ho.mem_nhds hw] with y hy using h hy
    rw [he.fderiv_eq]
  extract p hp := by
    obtain ⟨σ,u,hσ,hu,hv⟩ := Q.jets ho hp
    exact ⟨σ,u,hσ,hu,(hv w hw _ tendsto_const_nhds).2 a⟩

/-- Reading the derivative at a moving point. The limiting boundary
condition applies to the scalar linearization. -/
def moving_directional (ho : IsOpen D) (hb : Bornology.IsBounded D) (hw : w ∈ D) (a : ℂ) :
    MovingLimits (directional U a) (z,w) e where
  base := Q.directional_base ho hb hw a
  extract p hp := by
    let q := fun n => ((p n).1.1,(p n).2)
    have hq : Tendsto q atTop (paramFilter z) := hp.fst.fst_nhds.prodMk hp.snd
    obtain ⟨σ,u,hσ,hu,hv⟩ := Q.jets ho hq
    exact ⟨σ,u,hσ,hu,(hv w hw (fun n => (p n).1.2) hp.fst.snd_nhds).2 a⟩

end QuotientBounds

open Complex

/-- On an open parameter chamber, the two real quotients may use
different reference domains. The continuity condition concerns only
the second spatial derivatives of the original family. -/
structure ChamberBounds (U : ℂ → ℂ → ℝ) (W : Set (ℂ × ℂ)) : Prop where
  estimates : ∀ x ∈ W, ∀ e ∈ ({1,I} : Set ℂ),
    ∃ D c g, IsOpen D ∧ Bornology.IsBounded D ∧ x.2 ∈ D ∧ QuotientBounds U x.1 e D c g
  hessian : ∀ a ∈ ({1,I} : Set ℂ), ContinuousOn (spatial (directional U a)) W

namespace ChamberBounds
variable {U : ℂ → ℂ → ℝ} {W : Set (ℂ × ℂ)} (H : ChamberBounds U W)
include H

theorem fiber (x : ℂ × ℂ) (hx : x ∈ W) : ContDiffAt ℝ ∞ (U x.1) x.2 := by
  obtain ⟨D,c,g,_,_,hw,Q⟩ := H.estimates x hx 1 (by simp)
  exact (Q.regular {x.2} isCompact_singleton (singleton_subset_iff.mpr hw)).self_of_nhds
    x.2 (mem_singleton _)

theorem first (a : ℂ) (ha : a ∈ ({1,I} : Set ℂ)) : Estimates (directional U a) W := by
  have he (x : ℂ × ℂ) (hx : x ∈ W) (e : ℂ) (he : e ∈ ({1,I} : Set ℂ)) :
      Nonempty (MovingLimits (directional U a) x e) := by
    obtain ⟨D,c,g,ho,hb,hw,Q⟩ := H.estimates x hx e he
    exact ⟨Q.moving_directional ho hb hw a⟩
  refine ⟨fun x hx => he x hx 1 (by simp),fun x hx => he x hx I (by simp),
    fun x hx => ?_,H.hessian a ha⟩
  exact (((H.fiber x hx).fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := a))).differentiableAt (by simp)

/-- The first spatial derivatives are continuous by the moving quotient
argument. Reassembling the real linear map gives continuity in operator norm. -/
theorem scalar (ho : IsOpen W) : Estimates U W := by
  have he (x : ℂ × ℂ) (hx : x ∈ W) (e : ℂ) (he : e ∈ ({1,I} : Set ℂ)) :
      Nonempty (MovingLimits U x e) := by
    obtain ⟨D,c,g,hop,hb,hw,Q⟩ := H.estimates x hx e he
    exact ⟨Q.moving hop hb hw⟩
  refine ⟨fun x hx => he x hx 1 (by simp),fun x hx => he x hx I (by simp),
    fun x hx => (H.fiber x hx).differentiableAt (by simp),?_⟩
  have hr := ((H.first 1 (by simp)).C1 ho).continuousOn
  have hi := ((H.first I (by simp)).C1 ho).continuousOn
  apply ((hr.smul (continuousOn_const (c := reCLM))).add
    (hi.smul (continuousOn_const (c := imCLM)))).congr
  intro x _
  ext v
  have hv : v.re • (1:ℂ) + v.im • I = v := by
    rw [real_smul,real_smul,mul_one,re_add_im]
  have h := congrArg (spatial U x) hv
  rw [map_add,map_smul,map_smul] at h
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    reCLM_apply,imCLM_apply] at h ⊢
  rw [← h,mul_comm v.re,mul_comm v.im]
  rfl

/-- The mixed regularity used to differentiate the cone equation,
from scalar quotient bounds in two parameter directions. -/
theorem mixed_regular (ho : IsOpen W) {z w : ℂ} (hw : (z,w) ∈ W) :
    MixedRegular (fun x => (U x.1 x.2 : ℂ)) z w :=
  MovingLimits.mixed_regular ho (H.scalar ho) (H.first 1 (by simp)) (H.first I (by simp)) hw

end ChamberBounds
end Levi.ConePencil
