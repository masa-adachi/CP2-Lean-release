import Levi.CompatibleRadius

/-!
# Uniform holomorphic overlap bounds over compact families

Strict contraction is needed only pointwise at the zero sections. Compactness
then gives a common margin and disk, and integration along segments gives
the full linear estimate there.
-/

noncomputable section
namespace Levi.CP2.Nine
open Set Filter Metric Topology

variable {X : Type*} [TopologicalSpace X] {s : Set X}

theorem compact_tube {V : Type*} [NormedAddCommGroup V]
    (hs : IsCompact s) {P : X × V → Prop}
    (h : ∀ x ∈ s, ∀ᶠ p in 𝓝 (x,(0 : V)), P p) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ y : V, ‖y‖ ≤ r → P (x,y) := by
  have ht : {p | P p} ∈ (𝓝ˢ s) ×ˢ (𝓝 (0 : V)) :=
    hs.mem_nhdsSet_prod_of_forall fun x hx => by rw [← nhds_prod_eq]; exact h x hx
  obtain ⟨U,hU,W,hW,hUW⟩ := Filter.mem_prod_iff.mp ht
  obtain ⟨r,hr,hw⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
  exact ⟨r,hr,fun _ hx _ hy => hUW ⟨subset_of_mem_nhdsSet hU hx,hw (mem_closedBall_zero_iff.mpr hy)⟩⟩

private theorem strict_margin (hs : IsCompact s) {f : X × ℂ → ℂ}
    (h : ∀ x ∈ s, ContinuousAt f (x,0)) (h1 : ∀ x ∈ s, ‖f (x,0)‖ < 1) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧ ∀ x ∈ s, ‖f (x,0)‖ < γ := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,le_rfl,zero_lt_one,by simp⟩
  have hf : ContinuousOn (fun x : X => ‖f (x,0)‖) s :=
    fun x hx => ((h x hx).norm.comp (f := fun t : X => (t,(0:ℂ))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨x,hx,hmax⟩ := hs.exists_isMaxOn hne hf
  obtain ⟨γ,hγ,hγ'⟩ := exists_between (h1 x hx)
  exact ⟨γ,(norm_nonneg _).trans hγ.le,hγ',fun _ hy => lt_of_le_of_lt (hmax hy) hγ⟩

private theorem strict_bound {V : Type*} [NormedAddCommGroup V]
    (hs : IsCompact s) {f : X × V → ℂ}
    (h : ∀ x ∈ s, ContinuousAt f (x,0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ s, ‖f (x,0)‖ < C := by
  have hf : ContinuousOn (fun x : X => f (x,0)) s :=
    fun x hx => ((h x hx).comp (f := fun t : X => (t,(0:V))) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hf
  exact ⟨|C|+1,by positivity,fun x hx => lt_of_le_of_lt ((hC x hx).trans (le_abs_self C))
    (lt_add_one _)⟩

private theorem segment_bound {f : ℂ → ℂ} {r C : ℝ} (hr : 0 < r)
    (h0 : f 0 = 0) (hd : ∀ z : ℂ, ‖z‖ ≤ r → DifferentiableAt ℂ f z)
    (h : ∀ z : ℂ, ‖z‖ ≤ r → ‖deriv f z‖ ≤ C) (y : ℂ) (hy : ‖y‖ ≤ r) :
    ‖f y‖ ≤ C * ‖y‖ := by
  simpa only [h0,sub_zero] using
    (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun z hz => hd z (mem_closedBall_zero_iff.mp hz))
      (fun z hz => h z (mem_closedBall_zero_iff.mp hz))
      (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.mpr hy)

/-- Uniform versions of the inequalities in (7.5), with a strictly
contracting estimate for the second transition coordinate. -/
theorem uniform_bounds (hs : IsCompact s) (Z Y : X → ℂ → ℂ)
    (Φ : X → ℂ × ℂ → ℂ)
    (h0 : ∀ x ∈ s, Z x 0 = 0 ∧ Y x 0 = 0)
    (hZ : ∀ x ∈ s, ContinuousAt (fun p : X × ℂ => deriv (Z p.1) p.2) (x,0))
    (hY : ∀ x ∈ s, ContinuousAt (fun p : X × ℂ => deriv (Y p.1) p.2) (x,0))
    (hd : ∀ x ∈ s, ∀ᶠ p : X × ℂ in 𝓝 (x,0),
      DifferentiableAt ℂ (Z p.1) p.2 ∧ DifferentiableAt ℂ (Y p.1) p.2)
    (hc : ∀ x ∈ s, ‖deriv (Y x) 0‖ < 1)
    (hΦ : ∀ x ∈ s, ContinuousAt (fun p : X × (ℂ × ℂ) => Φ p.1 p.2) (x,0))
    (he : ∀ x ∈ s, ∀ᶠ p : X × (ℂ × ℂ) in 𝓝 (x,0),
      DifferentiableAt ℂ (Φ p.1) p.2) :
    ∃ d γ C : ℝ, 0 < d ∧ 0 ≤ γ ∧ γ < 1 ∧ 0 < C ∧ ∀ x ∈ s,
      (∀ y : ℂ, ‖y‖ ≤ d → DifferentiableAt ℂ (Z x) y ∧ DifferentiableAt ℂ (Y x) y ∧
        ‖Z x y‖ ≤ C * ‖y‖ ∧ ‖Y x y‖ ≤ γ * ‖y‖ + C * ‖y‖ ^ 2) ∧
      (∀ y v : ℂ, ‖y‖ ≤ d → ‖v‖ ≤ d → DifferentiableAt ℂ (Φ x) (y,v) ∧
        ‖Φ x (y,v)‖ ≤ C) := by
  obtain ⟨γ,hγ,hγ',hY'⟩ := strict_margin hs hY hc
  obtain ⟨A,hA,hZ'⟩ := strict_bound hs hZ
  obtain ⟨B,_,hΦ'⟩ := strict_bound hs hΦ
  obtain ⟨r,hr,H⟩ := compact_tube hs (fun x hx => (hd x hx).and
    (((hZ x hx).norm.tendsto.eventually_lt_const (hZ' x hx)).and
      ((hY x hx).norm.tendsto.eventually_lt_const (hY' x hx))))
  obtain ⟨t,ht,T⟩ := compact_tube hs (fun x hx => (he x hx).and
    ((hΦ x hx).norm.tendsto.eventually_lt_const (hΦ' x hx)))
  refine ⟨min r t,γ,max A B,lt_min hr ht,hγ,hγ',hA.trans_le (le_max_left _ _),?_⟩
  intro x hx
  have h := H x hx
  constructor
  · intro y hy
    obtain ⟨hy',_⟩ := le_min_iff.mp hy
    obtain ⟨h₁,h₂⟩ := (h y hy').1
    refine ⟨h₁,h₂,?_,?_⟩
    · apply segment_bound hr (h0 x hx).1 (fun z hz => (h z hz).1.1) _ y hy'
      exact fun z hz => (h z hz).2.1.le.trans (le_max_left A B)
    · have H' := segment_bound hr (h0 x hx).2 (fun z hz => (h z hz).1.2)
        (fun z hz => (h z hz).2.2.le) y hy'
      exact H'.trans (le_add_of_nonneg_right
        (mul_nonneg (hA.le.trans (le_max_left _ _)) (sq_nonneg _)))
  · intro y v hy hv
    have ht' : ‖(y,v)‖ ≤ t := by
      rw [Prod.norm_def]
      exact max_le (le_min_iff.mp hy).2 (le_min_iff.mp hv).2
    obtain ⟨ha,hb⟩ := T x hx (y,v) ht'
    exact ⟨ha,hb.le.trans (le_max_right A B)⟩

private theorem uniform_event {V : Type*} [TopologicalSpace V] {s : Set V}
    (hs : IsCompact s) {P : X × V → Prop} {x : X}
    (h : ∀ y ∈ s, ∀ᶠ p in 𝓝 (x,y), P p) :
    ∀ᶠ q in 𝓝 x, ∀ y ∈ s, P (q,y) := by
  have ht : {p | P p} ∈ (𝓝 x) ×ˢ (𝓝ˢ s) :=
    hs.mem_prod_nhdsSet_of_forall fun y hy => by rw [← nhds_prod_eq]; exact h y hy
  obtain ⟨U,hU,W,hW,hUW⟩ := Filter.mem_prod_iff.mp ht
  exact Eventually.mono hU fun _ hq _ hy => hUW ⟨hq,subset_of_mem_nhdsSet hW hy⟩

/-- For holomorphic functions with continuous joint dependence on a parameter,
Cauchy's estimate upgrades continuity to continuity of the complex derivative.
No differentiable structure on the parameter space is needed. -/
theorem deriv_continuous {Y : X → ℂ → ℂ} {x : X}
    (h : ∀ᶠ p : X × ℂ in 𝓝 (x,0), DifferentiableAt ℂ (Y p.1) p.2 ∧
      ContinuousAt (fun q : X × ℂ => Y q.1 q.2) p) :
    ContinuousAt (fun p : X × ℂ => deriv (Y p.1) p.2) (x,0) := by
  let P : X × ℂ → Prop := fun p => DifferentiableAt ℂ (Y p.1) p.2 ∧
      ContinuousAt (fun q : X × ℂ => Y q.1 q.2) p
  have hh : ∀ᶠ z in 𝓝 (0:ℂ), ∀ᶠ p in 𝓝 (x,z), P p :=
    (continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (show ∀ᶠ p in 𝓝 (x,0), ∀ᶠ q in 𝓝 p, P q from h.eventually_nhds)
  obtain ⟨r,hr,hd⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hh
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F : (X × ℂ) × ℂ → X × ℂ := fun p => (p.1.1,p.1.2+p.2)
  let D : (X × ℂ) × ℂ → Prop := fun p => DifferentiableAt ℂ (Y p.1.1) (p.1.2+p.2) ∧
    ‖Y p.1.1 (p.1.2+p.2) - Y x p.2‖ ≤ (ε/2)*r
  have he : ∀ z ∈ closedBall (0:ℂ) r, ∀ᶠ p in 𝓝 ((x,(0:ℂ)),z), D p := by
    intro z hz
    have hf : Tendsto F (𝓝 ((x,0),z)) (𝓝 (x,z)) := by
      have hc : Continuous F := by unfold F; fun_prop
      simpa only [show F ((x,0),z) = (x,z) from Prod.ext rfl (zero_add _)] using hc.tendsto ((x,0),z)
    have hg : Tendsto (fun p : (X × ℂ) × ℂ => (x,p.2)) (𝓝 ((x,0),z)) (𝓝 (x,z)) :=
      tendsto_const_nhds.prodMk_nhds continuousAt_snd
    have hc := (hd hz).self_of_nhds.2
    have hs := ((hc.tendsto.comp hf).sub (hc.tendsto.comp hg)).norm
    have hm : ‖Y x z - Y x z‖ < (ε/2)*r := by rw [sub_self,norm_zero]; positivity
    filter_upwards [hf.eventually (hd hz),hs.eventually_lt_const hm] with p hp hq
    exact ⟨hp.1,hq.le⟩
  filter_upwards [uniform_event (isCompact_closedBall _ _) he] with p hp
  have h₁ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) :
      DifferentiableAt ℂ (fun z => Y p.1 (p.2 + z)) z :=
    (hp z hz).1.comp z (differentiableAt_const _ |>.add differentiableAt_id)
  have h₂ (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) :
      DifferentiableAt ℂ (Y x) z := (hd hz).self_of_nhds.1
  have hb : ‖deriv (fun z => Y p.1 (p.2 + z) - Y x z) 0‖ ≤ (ε/2)*r/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · apply DifferentiableOn.diffContOnCl_ball _ (Subset.refl _)
      exact fun z hz => ((h₁ z hz).sub (h₂ z hz)).differentiableWithinAt
    · exact fun z hz => (hp z (sphere_subset_closedBall hz)).2
  have h0 := mem_closedBall_self (x := (0:ℂ)) hr.le
  rw [deriv_sub (h₁ 0 h0) (h₂ 0 h0),deriv_comp_const_add,add_zero,mul_div_cancel_right₀ _ hr.ne'] at hb
  rw [dist_eq_norm]
  exact hb.trans_lt (half_lt_self hε)

end Levi.CP2.Nine
