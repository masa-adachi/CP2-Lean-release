import Levi.PencilIteration
import Levi.PencilSurvival
import Levi.FlatGradient
import Levi.GraphBootstrap
import Levi.GraphEquality
import Levi.DiagonalLimit

/-!
# Interior compactness for the planar Liouville equation

A function of one complex variable pulls back to a function on ℂ³ with
the same Laplacian. The flat gradient estimate gives equicontinuity, and
the closed graph of the flat Laplacian gives smoothness of the limits.
For the shifted iteration we extract all backward shifts simultaneously
so that the regularity induction also applies to their coupled equations.
-/

noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric Levi.Transverse Levi.CP2 Levi.CP2.ConeMetric
open Levi.Dirichlet
open scoped ContDiff

namespace PlanarCompact

private def pr : Vec →L[ℂ] ℂ := ContinuousLinearMap.proj 0
private def inc : ℂ →L[ℂ] Vec := ContinuousLinearMap.single ℂ (fun _ : Fin 3 => ℂ) 0

private theorem project (w : ℂ) : pr (inc w) = w := by simp [pr,inc]

private theorem lap_project {v : Vec} {f : ℂ → ℝ} (h : ContDiffAt ℝ ∞ f (pr v)) :
    flatLap (f ∘ pr) v = planarLap f (pr v) := by
  have he (j : Fin 3) :
      planarLap ((f ∘ pr) ∘ axis v j) 0 =
        ‖pr (Pi.single j 1)‖ ^ 2 * planarLap f (pr v) := by
    have hs : ContDiffAt ℝ 2 f ((pr ∘ axis v j) 0) := by
      rw [Function.comp_apply,axis_zero]
      exact h.of_le (WithTop.coe_le_coe.mpr le_top)
    rw [Function.comp_assoc,lap_comp hs ((pr.analyticAt _).comp (axis_analytic v j 0)),
      (pr.hasFDerivAt.comp_hasDerivAt 0 (axis_deriv v j 0)).deriv,Function.comp_apply,axis_zero]
  rw [flatLap,Fin.sum_univ_three,he,he,he]
  simp [pr,Pi.single_apply]

theorem gradient (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℂ) (f : ℂ → ℝ) (M : ℝ), 0 ≤ M →
      (∀ w ∈ ball z r, ContDiffAt ℝ ∞ f w ∧ |f w| ≤ M ∧ |planarLap f w| ≤ M) →
      ‖fderiv ℝ f z‖ ≤ C * M := by
  obtain ⟨C,hC,h⟩ := flat_gradient r hr
  refine ⟨C,hC,fun z f M hM hf => ?_⟩
  have hL : ‖fderiv ℝ (f ∘ pr) (inc z)‖ ≤ C * M := by
    apply h _ _ _ hM
    intro v hv
    have hd : dist (pr v) z ≤ dist v (inc z) := by
      conv_lhs => rhs; rw [← project z]
      rw [dist_eq_norm,← map_sub,dist_eq_norm]
      exact norm_le_pi_norm (v - inc z) (0 : Fin 3)
    obtain ⟨hs,hv',hl⟩ := hf (pr v) (hd.trans_lt (mem_ball.mp hv))
    exact ⟨hs.comp v (pr.contDiff.contDiffAt.restrict_scalars ℝ),hv',by rwa [lap_project hs]⟩
  have hd : DifferentiableAt ℝ f (pr (inc z)) := by
    rw [project]
    exact (hf z (mem_ball_self hr)).1.differentiableAt (by simp)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC.le hM)
  intro w
  have hu := (fderiv ℝ (f ∘ pr) (inc z)).le_of_opNorm_le hL (inc w)
  rw [(hd.hasFDerivAt.comp _ (pr.hasFDerivAt.restrictScalars ℝ)).fderiv,
    ContinuousLinearMap.comp_apply,project] at hu
  have hn : ‖inc w‖ = ‖w‖ := by
    change ‖(Pi.single (0 : Fin 3) w : Vec)‖ = _
    rw [Pi.norm_single]
  rw [show (pr.restrictScalars ℝ) (inc w) = w from project w,hn] at hu
  exact hu

variable {D : Set ℂ} {u : ℕ → ℂ → ℝ} {f g : ℂ → ℝ}

/-- Local bounds only on a tail. Early terms need no extension across the
frontiers of their individual truncations. -/
def BoundedTail (D : Set ℂ) (u : ℕ → ℂ → ℝ) : Prop :=
  ∀ x ∈ D, ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x,
    ContDiffAt ℝ ∞ (u p.1) p.2 ∧ |u p.1 p.2| ≤ M ∧ |planarLap (u p.1) p.2| ≤ M

private theorem BoundedTail.equi (h : BoundedTail D u) :
    TailEquicontinuous (fun n (x : D) => u n x.val) := by
  intro x ε hε
  obtain ⟨M,hM,hm⟩ := h x x.property
  obtain ⟨p,hp,V,hV,h⟩ := eventually_prod_iff.mp hm
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨C,hC,hg⟩ := gradient (r/2) (half_pos hr)
  have hd : 0 < min (r/2) (ε/(C*M)) := by positivity
  refine ⟨Subtype.val ⁻¹' ball x.val (min (r/2) (ε/(C*M))),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hd),?_⟩
  filter_upwards [hp] with n hn y hy
  have hb (z) (hz : z ∈ ball x.val (r/2)) : ‖fderiv ℝ (u n) z‖ ≤ C * M := by
    apply hg _ _ _ hM.le
    intro w hw
    exact h hn (hs (mem_ball.mpr ((dist_triangle w z x.val).trans_lt
      ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hz)).trans_eq (add_halves r)))))
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (mem_ball.mp
    (show y.val ∈ ball x.val (min (r/2) (ε/(C*M))) from hy))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((convex_ball x.val (r/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := u n) (C := C*M) (fun z hz => ?_) hb
    (mem_ball_self (half_pos hr)) (mem_ball.mpr hy₁)) ?_
  · exact (h hn (hs (ball_subset_ball (half_le_self hr.le) hz))).1.differentiableAt (by simp)
  · rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ (mul_pos hC hM)).mp hy₂

private theorem BoundedTail.atPoint (h : BoundedTail D u) (x : D) :
    ∃ t : Set ℝ, IsCompact t ∧ ∀ n, u n x.val ∈ t := by
  obtain ⟨M,_,hm⟩ := h x x.property
  obtain ⟨p,hp,V,hV,h⟩ := eventually_prod_iff.mp hm
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  refine ⟨Icc (-M) M ∪ ((fun n => u n x.val) '' Iio N),
    isCompact_Icc.union ((Set.finite_Iio _).image _).isCompact,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact Or.inr (mem_image_of_mem _ hn)
  · exact Or.inl (abs_le.mp (h (hN n hn) (mem_of_mem_nhds hV)).2.1)

/-- Local uniform convergence in joint-limit form. -/
structure Joint (D : Set ℂ) (u : ℕ → ℂ → ℝ) (f : ℂ → ℝ) : Prop where
  cont : ContinuousOn f D
  lim : ∀ x ∈ D, Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))

private theorem BoundedTail.joint (h : BoundedTail D u) (ho : IsOpen D)
    (ht : ∀ x ∈ D, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Joint D u f := by
  have hloc := h.equi.locally_uniform (u := f ∘ Subtype.val) (fun x => ht x x.property)
  have hc : ContinuousOn f D := continuousOn_iff_continuous_restrict.mpr hloc.1
  have hu : TendstoLocallyUniformlyOn u f atTop D :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr hloc.2
  refine ⟨hc, fun x hx => ?_⟩
  have hv := tendstoLocallyUniformlyOn_iff_filter.mp hu x hx
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at hv
  have hw := (hc.continuousAt (ho.mem_nhds hx)).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOnFilter_iff.mp hv _ (half_pos hε),
    Metric.tendsto_nhds.mp hw _ (half_pos hε)] with p hp hq
  exact (dist_triangle _ (f p.2) _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt hp) hq).trans_eq (add_halves ε))

private theorem BoundedTail.reindex (h : BoundedTail D u)
    {σ : ℕ → ℕ} (hs : Tendsto σ atTop atTop) : BoundedTail D (fun n => u (σ n)) := by
  intro x hx
  obtain ⟨M,hM,hm⟩ := h x hx
  exact ⟨M,hM,(hs.prodMap (tendsto_id (α := ℂ))).eventually hm⟩

private theorem Joint.values (h : Joint D u f) (x : ℂ) (hx : x ∈ D) :
    Tendsto (fun n => u n x) atTop (𝓝 (f x)) :=
  (h.lim x hx).comp (tendsto_id.prodMk tendsto_const_nhds)

private theorem Joint.uniform (h : Joint D u f) (ho : IsOpen D) :
    TendstoLocallyUniformlyOn u f atTop D := by
  apply tendstoLocallyUniformlyOn_iff_filter.mpr
  intro x hx
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)]
  have hc := (h.cont.continuousAt (ho.mem_nhds hx)).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  have hd := hc.dist (h.lim x hx)
  rw [dist_self] at hd
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε he => hd.eventually (gt_mem_nhds he)

/-- Extract all rows of a countable array of locally bounded Poisson
solutions together, using the disjoint union of copies of D. -/
theorem extract (ho : IsOpen D) (v : ℕ → ℕ → ℂ → ℝ) (h : ∀ j, BoundedTail D (v j)) :
    ∃ (σ : ℕ → ℕ) (F : ℕ → ℂ → ℝ), StrictMono σ ∧
      ∀ j, Joint D (fun n => v j (σ n)) (F j) := by
  classical
  let V := fun n (p : ℕ × D) => v p.1 n p.2.val
  have hv : TailEquicontinuous V := by
    rintro ⟨j,x⟩ ε hε
    obtain ⟨U,hU,hE⟩ := (h j).equi x ε hε
    refine ⟨({j} : Set ℕ) ×ˢ U, ?_, ?_⟩
    · rw [nhds_prod_eq]
      exact prod_mem_prod (isOpen_discrete _ |>.mem_nhds (mem_singleton j)) hU
    · filter_upwards [hE] with n hn y hy
      have he : y.1 = j := hy.1
      simp only [V,he]
      exact hn _ hy.2
  obtain ⟨σ,hσ,H,_,_,hH⟩ := hv.extract (fun p => (h p.1).atPoint p.2)
  let F (j : ℕ) (x : ℂ) := if hx : x ∈ D then H (j,⟨x,hx⟩) else 0
  refine ⟨σ,F,hσ,fun j => ((h j).reindex hσ.tendsto_atTop).joint ho ?_⟩
  intro x hx
  rw [show F j x = H (j,⟨x,hx⟩) from dif_pos hx]
  exact hH (j,⟨x,hx⟩)

private theorem graph (ho : IsOpen D) (hs : BoundedTail D u)
    (hu : Joint D u f) (hl : Joint D (fun n => planarLap (u n)) g) :
    GraphOn (pr ⁻¹' D) (f ∘ pr) (g ∘ pr) := by
  intro v hv
  obtain ⟨_,_,hh⟩ := hs (pr v) hv
  obtain ⟨p,hp,W,hW,hpW⟩ := eventually_prod_iff.mp hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨K,⟨hK,hc⟩,hk⟩ := (compact_basis_nhds _).mem_iff.mp
    (inter_mem (ho.mem_nhds (show pr v ∈ D from hv)) hW)
  have hd : K ⊆ D := hk.trans inter_subset_left
  let seq := fun n => u (n+N)
  have smooth (n : ℕ) (w : Vec) (hw : w ∈ pr ⁻¹' K) : ContDiffAt ℝ ∞ (seq n) (pr w) :=
    (hpW (hN _ (Nat.le_add_left N n)) (hk hw).2).1
  have tail {u' : ℕ → ℂ → ℝ} {f' : ℂ → ℝ} (H : Joint D u' f') :
      TendstoUniformlyOn (fun n => (u' (n+N)) ∘ pr) (f' ∘ pr) atTop (pr ⁻¹' K) := by
    have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (H.uniform ho) K hd hc
    refine TendstoUniformlyOn.comp (show TendstoUniformlyOn (fun n => u' (n+N)) f' atTop K
      from ?_) pr
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (tendsto_add_atTop_nat N).eventually (Metric.tendstoUniformlyOn_iff.mp hU ε hε)
  refine ⟨pr ⁻¹' K,pr.continuous.continuousAt.preimage_mem_nhds hK, preimage_mono hd,
    fun n => seq n ∘ pr,fun n w hw =>
      (smooth n w hw).comp w (pr.contDiff.contDiffAt.restrict_scalars ℝ),tail hu,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (tail hl) ε hε] with n hn w hw
  rw [lap_project (smooth n w hw)]
  exact hn w hw

/-- Simultaneous bootstrap for all rows in a limit system. The regularity
of each right side may depend on the regularity of any of the rows. -/
theorem smooth_limit (ho : IsOpen D) {v : ℕ → ℕ → ℂ → ℝ} {F G : ℕ → ℂ → ℝ}
    (hb : ∀ j, BoundedTail D (v j))
    (hv : ∀ j, Joint D (v j) (F j))
    (hg : ∀ j, Joint D (fun n => planarLap (v j n)) (G j))
    (step : ∀ n : ℕ, (∀ j, ContDiffOn ℝ n (F j) D) → ∀ j, ContDiffOn ℝ n (G j) D)
    (j : ℕ) (x : ℂ) (hx : x ∈ D) :
    ContDiffAt ℝ ∞ (F j) x ∧ planarLap (F j) x = G j x := by
  have hgraph (i : ℕ) := graph ho (hb i) (hv i) (hg i)
  have hu : IsOpen (pr ⁻¹' D) := ho.preimage pr.continuous
  have hm : MapsTo inc D (pr ⁻¹' D) := by
    intro z hz
    simpa only [mem_preimage,project] using hz
  have hF (n : ℕ) (i : ℕ) : ContDiffOn ℝ n (F i ∘ pr) (pr ⁻¹' D) := by
    induction n generalizing i with
    | zero =>
      rw [Nat.cast_zero,contDiffOn_zero]
      exact (hv i).cont.comp pr.continuous.continuousOn (fun _ h => h)
    | succ n ih =>
      rw [Nat.cast_succ]
      apply (hgraph i).gain flat_gradient hu n
      have hi (k : ℕ) : ContDiffOn ℝ n (F k) D := by
        have he := (ih k).comp ((inc.contDiff.restrict_scalars ℝ).contDiffOn) hm
        simpa only [Function.comp_def,project] using he
      exact (step n hi i).comp ((pr.contDiff.restrict_scalars ℝ).contDiffOn) (fun _ h => h)
  have hi : ContDiffOn ℝ ∞ (F j ∘ pr) (pr ⁻¹' D) :=
    contDiffOn_infty.mpr (fun n => hF n j)
  have hf : ContDiffAt ℝ ∞ (F j) x := by
    have he := (hi.comp ((inc.contDiff.restrict_scalars ℝ).contDiffOn) hm).contDiffAt (ho.mem_nhds hx)
    simpa only [Function.comp_def,project] using he
  have he := (hgraph j).eq hu (fun w hw => hi.contDiffAt (hu.mem_nhds hw))
    ((hg j).cont.comp pr.continuous.continuousOn (fun _ h => h)) (hm hx)
  rw [lap_project (by rwa [project]),Function.comp_apply,project] at he
  exact ⟨hf,he⟩


/-- A coupled system of scalar equations on a sequence of open sets.
With zero shift, each row may be identical, as on an exhaustion. With
positive shift, row j records the iterate j steps before the current one. -/
structure System (D : Set ℂ) where
  u : ℕ → ℕ → ℂ → ℝ
  weight : ℕ → ℂ → ℝ
  limit : ℂ → ℝ
  smooth : ∀ z ∈ D, ContDiffAt ℝ ∞ limit z
  coeff : ∀ x ∈ D, Tendsto (fun p : ℕ × ℂ => weight p.1 p.2)
    (atTop ×ˢ 𝓝 x) (𝓝 (limit x))
  shift : ℝ
  bound : ∀ j, ∀ x ∈ D, ∃ M : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x,
    |u j p.1 p.2| ≤ M
  equations : ∀ j, ∀ x ∈ D, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x,
    ContDiffAt ℝ ∞ (u j p.1) p.2 ∧
    planarLap (u j p.1) p.2 = weight p.1 p.2 * Real.exp (2 * u (j+1) p.1 p.2)
      + shift * (u j p.1 p.2 - u (j+1) p.1 p.2)

namespace System

variable (S : System D)

theorem bounded (j : ℕ) : BoundedTail D (S.u j) := by
  intro x hx
  obtain ⟨M,hM⟩ := S.bound j x hx
  obtain ⟨N,hN⟩ := S.bound (j+1) x hx
  let A := |S.limit x| + 1
  have hA : 0 < A := by unfold A; positivity
  let B := A * Real.exp (2*N) + |S.shift| * (M+N)
  refine ⟨max 1 (max M B),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  filter_upwards [S.equations j x hx,hM,hN,(S.coeff x hx).abs.eventually
    (gt_mem_nhds (show |S.limit x| < A by unfold A; linarith))] with p hp h₁ h₂ hw
  refine ⟨hp.1,h₁.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  rw [hp.2]
  refine (abs_add_le _ _).trans (le_trans (b := B) ?_
    ((le_max_right _ _).trans (le_max_right _ _)))
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact add_le_add (mul_le_mul hw.le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) zero_le_two))
    (Real.exp_pos _).le hA.le)
    (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _))

def rhs (F : ℕ → ℂ → ℝ) (j : ℕ) (z : ℂ) : ℝ :=
  S.limit z * Real.exp (2 * F (j+1) z) + S.shift * (F j z - F (j+1) z)

theorem step (F : ℕ → ℂ → ℝ) (n : ℕ) (h : ∀ j, ContDiffOn ℝ n (F j) D)
    (j : ℕ) : ContDiffOn ℝ n (S.rhs F j) D := by
  have hs : ContDiffOn ℝ n S.limit D := fun z hz => ((S.smooth z hz).of_le
    (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
  exact (hs.mul (contDiffOn_const.mul (h (j+1))).exp).add
    (contDiffOn_const.mul ((h j).sub (h (j+1))))

theorem lap_limit (F : ℕ → ℂ → ℝ) {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (h : ∀ j, Joint D (fun n => S.u j (σ n)) (F j)) (j : ℕ) :
    Joint D (fun n => planarLap (S.u j (σ n))) (S.rhs F j) := by
  have h₀ : ∀ j, ContDiffOn ℝ (↑(0:ℕ)) (F j) D := by
    intro i
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (h i).cont
  refine ⟨(S.step F 0 h₀ j).continuousOn,fun x hx => ?_⟩
  have hmap := hσ.tendsto_atTop.prodMap (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id)
  have hA := (S.coeff x hx).comp hmap
  have hu := (h j).lim x hx
  have hv := (h (j+1)).lim x hx
  have hl := (hA.mul ((hv.const_mul 2).rexp)).add ((hu.sub hv).const_mul S.shift)
  exact hl.congr' ((hmap.eventually (S.equations j x hx)).mono fun _ he => he.2.symm)

/-- Interior compactness yields a smooth limit and identifies the limit of
the Laplacians. Compactness of second derivatives is unnecessary. -/
theorem compact (ho : IsOpen D) :
    ∃ (H : ℂ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ z ∈ D, ContDiffAt ℝ ∞ H z) ∧
      Joint D (fun n => S.u 0 (σ n)) H ∧
      Joint D (fun n => planarLap (S.u 0 (σ n))) (planarLap H) := by
  obtain ⟨σ,F,hσ,hF⟩ := extract ho S.u S.bounded
  have hg := S.lap_limit F hσ hF
  have hs := smooth_limit ho (fun j => (S.bounded j).reindex hσ.tendsto_atTop)
    hF hg (S.step F) 0
  refine ⟨F 0,σ,hσ,fun z hz => (hs z hz).1,hF 0,?_⟩
  constructor
  · exact (hg 0).cont.congr (fun z hz => (hs z hz).2)
  · intro x hx
    rw [(hs x hx).2]
    exact (hg 0).lim x hx

end System
end PlanarCompact

open PlanarCompact

variable {D : Set ℂ} {P : ℂ → ℂ} {g : ℂ → ℝ}

private theorem smooth_coeff {z : ℂ} (hp : ContDiffAt ℝ ∞ P z) :
    ContDiffAt ℝ ∞ (fun w => 4 * ‖P w‖ ^ 2) z :=
  contDiffAt_const.mul (hp.norm_sq ℂ)

/-- The compactness input for a bounded shifted orbit follows from the
planar equation, even in the absence of monotonicity. -/
theorem interior_compact (ho : IsOpen D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z) :
    InteriorCompact D P ∞ := by
  rintro k _ v hreg ⟨M,hM⟩ hv
  let S : PlanarCompact.System D := {
    u := fun j n => v (n+1-j)
    weight := fun _ z => 4 * ‖P z‖ ^ 2
    limit := fun z => 4 * ‖P z‖ ^ 2
    smooth := fun z hz => smooth_coeff (hp z hz)
    coeff := fun z hz => (smooth_coeff (hp z hz)).continuousAt.tendsto.comp tendsto_snd
    shift := k
    bound := fun _ x hx => ⟨M, (tendsto_snd.eventually (ho.mem_nhds hx)).mono
      (fun _ h => hM _ _ h)⟩
    equations := by
      intro j x hx
      filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx),
        tendsto_fst.eventually (eventually_ge_atTop j)] with p h₁ h₂
      change p.2 ∈ D at h₁
      change j ≤ p.1 at h₂
      refine ⟨(hreg _).smooth _ h₁,?_⟩
      rw [show p.1 + 1 - j = p.1 - j + 1 by omega, Nat.add_sub_add_right]
      linarith only [hv (p.1 - j) p.2 h₁] }
  obtain ⟨H,σ,hσ,hs,hc,hl⟩ := S.compact ho
  exact ⟨H,σ,hσ,fun z hz => ⟨hs z hz,hc.values z hz,hl.values z hz⟩⟩

/-- Varying coefficients and changing domains. Smoothness and control of
the logarithmic density are needed only on a tail near each point. -/
theorem solution_compact (ho : IsOpen D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (v : ℕ → ℂ → ℝ) (Q : ℕ → ℂ → ℂ)
    (hc : ∀ x ∈ D, Tendsto (fun p : ℕ × ℂ => Q p.1 p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (P x)))
    (hb : ∀ x ∈ D, ∃ M : ℝ, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, |v p.1 p.2| ≤ M)
    (he : ∀ x ∈ D, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x,
      ContDiffAt ℝ ∞ (v p.1) p.2 ∧
      planarLap (v p.1) p.2 = 4 * ‖Q p.1 p.2‖ ^ 2 * Real.exp (2 * v p.1 p.2)) :
    ∃ (H : ℂ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ (∀ z ∈ D, ContDiffAt ℝ ∞ H z) ∧
      Joint D (fun n => v (σ n)) H ∧
      Joint D (fun n => planarLap (v (σ n))) (planarLap H) := by
  let S : PlanarCompact.System D := {
    u := fun _ => v
    weight := fun n z => 4 * ‖Q n z‖ ^ 2
    limit := fun z => 4 * ‖P z‖ ^ 2
    smooth := fun z hz => smooth_coeff (hp z hz)
    coeff := fun z hz => ((hc z hz).norm.pow 2).const_mul 4
    shift := 0
    bound := fun _ => hb
    equations := fun _ z hz => (he z hz).mono (fun _ h => ⟨h.1,by simpa using h.2⟩) }
  exact S.compact ho

/-- Interior compactness along an exhaustion is a consequence of the
bounds relative to a continuous background profile. -/
theorem exhaustion_compact (ho : IsOpen D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (hg : ContinuousOn g D) {T : ℕ → Set ℂ}
    (ht : ∀ x ∈ D, ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, p.2 ∈ T p.1) :
    ExhaustionCompact D P g T := by
  rintro v hreg hΔ ⟨M,hM⟩
  have hc (x) (hx : x ∈ D) : Tendsto (fun p : ℕ × ℂ => P p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (P x)) := (hp x hx).continuousAt.tendsto.comp tendsto_snd
  have hm (x) (hx : x ∈ D) : ∃ B : ℝ,
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 x, |v p.1 p.2| ≤ B := by
    refine ⟨M + (|g x| + 1),?_⟩
    have he := (hg.continuousAt (ho.mem_nhds hx)).abs.eventually
      (gt_mem_nhds (show |g x| < |g x| + 1 by linarith))
    filter_upwards [ht x hx,tendsto_snd.eventually he] with p h₁ h₂
    calc
      |v p.1 p.2| = |(v p.1 p.2 - g p.2) + g p.2| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hM _ _ h₁) h₂.le)
  obtain ⟨H,σ,hσ,hs,hu,hl⟩ := solution_compact ho hp v (fun _ => P) hc hm
    (fun x hx => (ht x hx).mono (fun _ h => ⟨hreg _ _ h,hΔ _ _ h⟩))
  exact ⟨H,σ,hσ,fun z hz => ⟨hs z hz,hu.values z hz,hl.values z hz⟩⟩

/-- Existence, uniqueness and the linear collar estimate in Section 2,
using only the shifted linear Dirichlet solvers on the truncations as
analytic input beyond the given smooth reference profile. -/
theorem ConeCollar.solve_of_linear (C : ConeCollar D P g) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : ∀ z ∈ D, ContDiffAt ℝ ∞ P z)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hzero : Tendsto ε atTop (𝓝 0))
    (solver : ∀ n, ShiftedDirichlet (C.truncate (ε n)) g) :
    ∃ H, ReducedSolution D P g H ∧
      (∃ b : ℝ, 0 ≤ b ∧ ∀ z ∈ D, |H z - g z| ≤ b * C.y z) ∧
      ∀ J, ReducedSolution D P g J → EqOn H J D := by
  apply C.solve ho hb hp ε hε hzero solver
  · exact fun n => interior_compact (C.open_truncate ho (ε n)) fun z hz => hp z hz.1
  apply exhaustion_compact ho hp (fun z hz => (C.smooth z hz).continuousAt.continuousWithinAt)
  intro x hx
  have hy := (C.cont.continuousAt (ho.mem_nhds hx)).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  have he := hzero.comp (tendsto_fst (g := 𝓝 x))
  filter_upwards [tendsto_snd.eventually (ho.mem_nhds hx),
    (hy.sub he).eventually (lt_mem_nhds (sub_pos.mpr (C.positive x hx)))] with p h₁ h₂
  exact ⟨h₁,sub_pos.mp h₂⟩

namespace Surviving
variable {ι : Type*} {l : Filter ι}

/-- Local C⁰ control and the differential equation on compact subsets.
Convergence of the coefficients is joint in the point and parameter. -/
structure InteriorBounds (S : Surviving l) : Prop where
  smoothP : ∀ w ∈ S.D, ContDiffAt ℝ ∞ S.P w
  jointP : ∀ w ∈ S.D, Tendsto (Function.uncurry S.Pn) (l ×ˢ 𝓝 w) (𝓝 (S.P w))
  regular : ∀ K : Set ℂ, IsCompact K → K ⊆ S.D → ∀ᶠ t in l, ∀ w ∈ K,
    ContDiffAt ℝ ∞ (S.U t) w ∧ planarLap (S.U t) w =
      4 * ‖S.Pn t w‖^2 * Real.exp (2 * S.U t w)
  bound : ∀ x ∈ S.D, ∃ M : ℝ, ∀ᶠ p in l ×ˢ 𝓝 x, |S.U p.1 p.2| ≤ M

end Surviving

namespace PlanarCompact

/-- A second use of the interior gradient estimate yields convergence of
the first derivatives at moving points, including across coalescing zeros. -/
theorem moving_gradient {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (ho : IsOpen D) (hf : ∀ z ∈ D, ContDiffAt ℝ ∞ f z)
    (hu : Joint D u f) (hl : Joint D (fun n => planarLap (u n)) (planarLap f))
    (hs : ∀ K : Set ℂ, IsCompact K → K ⊆ D → ∀ᶠ n in atTop, ∀ z ∈ K, ContDiffAt ℝ ∞ (u n) z)
    (z : ℂ) (hz : z ∈ D) {v : ℕ → ℂ} (hv : Tendsto v atTop (𝓝 z)) :
    Tendsto (fun n => fderiv ℝ (u n) (v n)) atTop (𝓝 (fderiv ℝ f z)) := by
  obtain ⟨r,hr,hK⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  obtain ⟨C,hC,est⟩ := gradient (r/2) (half_pos hr)
  have hc := isCompact_closedBall z r
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (hu.uniform ho) _ hK hc
  have hL := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp (hl.uniform ho) _ hK hc
  have hF := ((hf z hz).fderiv_right (m := 0) (by simp)).continuousAt.tendsto.comp hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε/3)/C
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hv.eventually (ball_mem_nhds z (half_pos hr)), hs _ hc hK,
    Metric.tendstoUniformlyOn_iff.mp hU δ hd, Metric.tendstoUniformlyOn_iff.mp hL δ hd,
    Metric.tendsto_nhds.mp hF _ (half_pos hε)] with n hn hs' h₁ h₂ h₃
  have hsub : ball (v n) (r/2) ⊆ closedBall z r := fun w hw =>
    mem_closedBall.mpr ((dist_triangle w (v n) z).trans_lt
      ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hn)).trans_eq (add_halves r))).le
  have hvn := hsub (mem_ball_self (half_pos hr))
  apply lt_of_le_of_lt (dist_triangle _ (fderiv ℝ f (v n)) _)
  refine (add_lt_add ?_ h₃).trans_eq (add_halves ε)
  rw [dist_comm,dist_eq_norm, ← fderiv_sub ((hf _ (hK hvn)).differentiableAt (by simp))
    ((hs' _ hvn).differentiableAt (by simp))]
  refine lt_of_le_of_lt (est _ (f - u n) δ hd.le ?_) ?_
  · intro w hw
    have hw' := hsub hw
    refine ⟨(hf _ (hK hw')).sub (hs' w hw'), ?_,?_⟩
    · rw [Pi.sub_apply,← Real.dist_eq]
      exact (h₁ w hw').le
    · change |planarLap (fun p => f p - u n p) w| ≤ δ
      rw [planarLap_sub (hf _ (hK hw')) (hs' w hw'),← Real.dist_eq]
      exact (h₂ w hw').le
  · rw [show C * δ = ε/3 from mul_div_cancel₀ _ hC.ne']
    linarith

end PlanarCompact

/-- Interior subsequences on a surviving component follow from local C⁰
bounds and convergence of the weights. No derivative bounds are assumed. -/
theorem Surviving.InteriorBounds.precompact {ι : Type*} {l : Filter ι}
    {S : Surviving l} (B : S.InteriorBounds) : S.Precompact := by
  intro t ht
  obtain ⟨H,σ,hσ,hs,hu,hl⟩ := solution_compact S.openD B.smoothP (fun n => S.U (t n))
    (fun n => S.Pn (t n))
    (fun x hx => (B.jointP x hx).comp (ht.prodMap (tendsto_id (α := ℂ))))
    (fun x hx => by
      obtain ⟨M,hM⟩ := B.bound x hx
      exact ⟨M,(ht.prodMap (tendsto_id (α := ℂ))).eventually hM⟩)
    (fun x hx => by
      obtain ⟨K,⟨hK,hc⟩,hsub⟩ := (compact_basis_nhds _).mem_iff.mp (S.openD.mem_nhds hx)
      filter_upwards [tendsto_fst.eventually (ht.eventually (B.regular K hc hsub)),
        tendsto_snd.eventually hK] with p hp hp' using hp _ hp')
  refine ⟨σ,H,hσ,hs,fun z hz => hl.values z hz,?_⟩
  intro z hz v hv
  exact ((hu.lim _ hz).comp (tendsto_id.prodMk hv)).prodMk_nhds
    (moving_gradient S.openD hs hu hl (fun K hc hk =>
      ((ht.comp hσ.tendsto_atTop).eventually (B.regular K hc hk)).mono
        (fun _ hn w hw => (hn w hw).1)) z hz hv)

end Levi.ConePencil
