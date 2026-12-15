import Levi.TenDualMove

/-!
# Uniform affine representatives for the moving dual points

For each fixed point choose a largest homogeneous coordinate of its
dual point. This bounds the normalized lift by one at the center, hence
by two in a product neighborhood. Compactness supplies a common range
of dilation parameters, even for centers near the hyperplane at infinity.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Metric Topology ConeMetric

variable {C U : Set P} {L : P → P} {j i : Fin 3} {o : D₂} {t : ℂ} {v : Vec}

private theorem bounded_rep (x : P) :
    ∃ j : Fin 3, x ∈ (chart j).source ∧ ‖rep j (chart j x)‖ < 2 := by
  obtain ⟨v,hv,rfl⟩ := mk_surjective x
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖)
    Finset.univ_nonempty
  obtain ⟨k,hk⟩ := nonzero_coord hv
  have hm := (norm_pos_iff.mpr hk).trans_le (hj k (Finset.mem_univ _))
  have hx := (chart_mem_iff hv).mpr (norm_pos_iff.mp hm)
  refine ⟨j,hx,lt_of_le_of_lt ?_ one_lt_two⟩
  change ‖rep j (lift j (mk v hv) (j+1),lift j (mk v hv) (j+2))‖ ≤ 1
  rw [rep_lift (p := mk v hv) (i := j) hx]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro n
  rw [lift_mk,norm_div,div_le_one hm]
  exact hj n (Finset.mem_univ _)

private theorem at_lift (hv : v ≠ 0) (hl : LineAt L (point v))
    (hj : L (point v) ∈ (chart j).source) :
    DifferentiableAt ℂ (chart j ∘ L ∘ point) v := by
  obtain ⟨k,hk⟩ := chart_cover (point v)
  apply ((hl.2.2 k j hk hj).comp (f := chart k ∘ point) v
    (chart_point hv hk).differentiableAt).congr_of_eventuallyEq
  filter_upwards [(continuousAt_point hv).preimage_mem_nhds ((chart k).open_source.mem_nhds hk)]
    with w hw
  simp only [Function.comp_apply, (chart k).left_inv (show point w ∈ _ from hw)]

theorem dual_diff (hv : v ≠ 0) (ht : t ≠ 0) (hl : LineAt L (moved i o t (point v)))
    (hj : dual L i o t (point v) ∈ (chart j).source) :
    DifferentiableAt ℂ (rep j ∘ chart j ∘ dual L i o t ∘ point) v := by
  unfold dual at hj
  rw [moved_point _ _ _ hv] at hl hj
  have hd := at_lift (dil_ne i o ht hv) hl hj
  have hc := hd.comp (f := dil i o t) v (dil_diff i o t v)
  apply ((rep_analytic j _).differentiableAt.comp v hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hv)] with w hw
  simp only [dual,Function.comp_apply,moved_point i o t (show w ≠ 0 from hw)]

private theorem local_read (ho : IsOpen U) (hl : ∀ x ∈ U, LineAt L x)
    (i : Fin 3) (o : D₂) (x : P) (hx : x ∈ U) :
    ∃ V ∈ 𝓝 x, ∃ d > 0, Readable (dual L i o) d V := by
  obtain ⟨j,hj,hb⟩ := bounded_rep (L x)
  have hm := moved_tendsto i o x
  have hd : Tendsto (fun p : P × ℂ => dual L i o p.2 p.1) (𝓝 (x,1)) (𝓝 (L x)) :=
    (hl x hx).2.1.tendsto.comp hm
  have hr := (((continuous_rep j).continuousAt.comp (f := chart j)
    ((chart j).continuousAt hj)).norm.tendsto.comp hd).eventually_lt_const hb
  have hn : ∀ᶠ p : P × ℂ in 𝓝 (x,1), p.2 ≠ 0 := continuousAt_snd.eventually_ne
    (show ((x,1):P × ℂ).2 ≠ 0 from one_ne_zero)
  have h : ∀ᶠ p : P × ℂ in 𝓝 (x,1), p.2 ≠ 0 ∧ moved i o p.2 p.1 ∈ U ∧
      dual L i o p.2 p.1 ∈ (chart j).source ∧ ‖rep j (chart j (dual L i o p.2 p.1))‖ < 2 :=
    hn.and ((hm.eventually (ho.eventually_mem hx)).and
      ((hd.eventually ((chart j).open_source.eventually_mem hj)).and hr))
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (eventually_iff.mp h)
  obtain ⟨d,hp,hs⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨V,hV,d,hp,j,?_⟩
  intro t ht y hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hVW (show (y,t) ∈ V ×ˢ W from ⟨hy,hs ht⟩)
  refine ⟨h₃,h₄.le,?_⟩
  intro u hu he
  subst y
  exact dual_diff hu h₁ (hl _ h₂) h₃

theorem readable (hc : IsCompact C) (ho : IsOpen U) (hs : C ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) (i : Fin 3) (o : D₂) :
    ∃ d > 0, ∃ V : P → Set P, (∀ x ∈ C, V x ∈ 𝓝 x) ∧
      ∀ x ∈ C, Readable (dual L i o) d (V x) := by
  classical
  let Q := fun p : P × ℝ => ∃ W ∈ 𝓝 p.1, Readable (dual L i o) p.2 W
  have h (x : P) (hx : x ∈ C) : ∀ᶠ p in 𝓝 (x,(0:ℝ)), Q p := by
    obtain ⟨V,hV,d,hd,j,hj⟩ := local_read ho hl i o x (hs hx)
    have h₁ : ∀ᶠ p : P × ℝ in 𝓝 (x,0), V ∈ 𝓝 p.1 := by
      have hu : ∀ᶠ y in 𝓝 x, y ∈ V := hV
      exact (show ContinuousAt (@Prod.fst P ℝ) (x,0) from continuousAt_fst).eventually hu.eventually_nhds
    have h₂ : ∀ᶠ p : P × ℝ in 𝓝 (x,0), p.2 < d :=
      continuousAt_snd.tendsto.eventually_lt_const hd
    filter_upwards [h₁,h₂] with p hp hp'
    exact ⟨V,hp,j,fun _ ht => hj _ (ball_subset_ball hp'.le ht)⟩
  obtain ⟨d,hd,H⟩ := Nine.compact_tube hc h
  have hQ (x : P) (hx : x ∈ C) : ∃ W ∈ 𝓝 x, Readable (dual L i o) d W :=
    H x hx d (le_of_eq (Real.norm_of_nonneg hd.le))
  choose! V hV hv using hQ
  exact ⟨d,hd,V,hV,hv⟩

end Levi.CP2.Ten
