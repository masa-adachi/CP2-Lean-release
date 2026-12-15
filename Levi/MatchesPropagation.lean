import Levi.DirectionAgreement

/-!
# Propagation of a projective conormal identity

Near each point, normalize the local dual lift at a fixed coordinate.
The proportionality identity then has no denominators. Its two sides
are holomorphic even at a zero of the homogeneous form. To continue
this identity in a ball we restrict to the complex lines joining two
nearby points and use the one-variable identity theorem.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric

private theorem continue_in_ball {f g : D₂ → Vec} {x : D₂}
    (hd : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z ∧ DifferentiableAt ℂ g z)
    (he : ∃ᶠ z in 𝓝 x, f =ᶠ[𝓝 z] g) : f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hd
  have small := ball_mem_nhds x (show 0 < r/6 by positivity)
  obtain ⟨a, ha, ha'⟩ := (he.and_eventually small).exists
  filter_upwards [small] with b hb
  let l := fun t : ℂ => a + t • (b-a)
  have h0 : l 0 = a := by simp [l]
  have h1 : l 1 = b := by simp [l]
  have hl : Differentiable ℂ l := (differentiable_const a).add
    (differentiable_id.smul (differentiable_const (b-a)))
  have hmem (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) : dist (l t) x < r := by
    rw [mem_ball, dist_zero_right] at ht
    rw [mem_ball] at hb
    have hba : ‖b-a‖ < r/3 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right b a x]
    apply lt_of_le_of_lt (dist_triangle (l t) a x)
    rw [show dist (l t) a = ‖t‖ * ‖b-a‖ by simp [l,dist_eq_norm,norm_smul]]
    nlinarith [norm_nonneg (b-a)]
  have hf : DifferentiableOn ℂ (f ∘ l) (ball 0 2) :=
    fun t ht => ((h (hmem t ht)).1.comp t (hl t)).differentiableWithinAt
  have hg : DifferentiableOn ℂ (g ∘ l) (ball 0 2) :=
    fun t ht => ((h (hmem t ht)).2.comp t (hl t)).differentiableWithinAt
  have ht := (hl 0).continuousAt.tendsto
  rw [h0] at ht
  have hc := (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected
    (mem_ball_self (by norm_num)) (ht.eventually ha)
  simpa only [Function.comp_apply,h1] using hc (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by
    norm_num [mem_ball])

variable {d : ℕ} {F : Form d} {L : P → P} {S V : Set P}

private def agrees (F : Form d) (L : P → P) (x : P) : Prop :=
  ∀ v : Vec, v ≠ 0 → point v = x → F.A v ≠ 0 → point (F.A v) = L x

private theorem agrees_iff {x : P} {u w : Vec} {j : Fin 3}
    (hu : u ≠ 0) (hp : point u = x) (hj : w j = 1) (hw : point w = L x) :
    agrees F L x ↔ F.A u = F.A u j • w := by
  have hn := nonzero_of_coord (ne_of_eq_of_ne hj one_ne_zero)
  constructor
  · intro he
    by_cases h : F.A u = 0
    · simp [h]
    have hm : mk w hn = mk (F.A u) h := by
      rw [← point_eq hn,← point_eq h,hw,he u hu hp h]
    obtain ⟨c,_,hc⟩ := (mk_eq_iff hn h).mp hm
    rw [hc,Pi.smul_apply,hj,smul_eq_mul,mul_one]
  · intro h v hv e hv'
    have hm : mk u hu = mk v hv := by rw [← point_eq hu,← point_eq hv,hp,e]
    obtain ⟨c,_,hc⟩ := (mk_eq_iff hu hv).mp hm
    have hcv : F.A v = (c ^ (d+1) * F.A u j) • w := by
      calc
        F.A v = c ^ (d+1) • F.A u := by rw [hc]; exact funext (F.hom c u)
        _ = _ := by rw [← smul_smul]; exact congrArg _ h
    have hne : c ^ (d+1) * F.A u j ≠ 0 := by
      intro hzero
      exact hv' (by rw [hcv,hzero,zero_smul])
    rw [← hw,point_eq hn,point_eq hv']
    exact ((mk_eq_iff hn hv').mpr ⟨_,hne,hcv⟩).symm

/-- A projective direction identity on an open patch extends over the
connected domain, including through the singular locus of the form. -/
theorem MatchesOn.propagate (hm : MatchesOn F L S) (ho : IsOpen S)
    (hn : S.Nonempty) (hs : S ⊆ V) (hv : IsOpen V) (hc : IsConnected V)
    (hl : ∀ y ∈ V, LineAt L y) : MatchesOn F L V := by
  let U := {x | ∀ᶠ y in 𝓝 x, agrees F L y}
  suffices h : V ⊆ U from fun x hx => (show ∀ᶠ y in 𝓝 x, agrees F L y from h hx).self_of_nhds
  apply hc.isPreconnected.subset_of_closure_inter_subset
    (show IsOpen U from isOpen_setOf_eventually_nhds)
  · obtain ⟨x,hx⟩ := hn
    exact ⟨x,hs hx,(ho.eventually_mem hx).mono (fun y hy => hm y hy)⟩
  rintro x ⟨hcl,hx⟩
  obtain ⟨i,hi⟩ := chart_cover x
  obtain ⟨j,hj⟩ := chart_cover (L x)
  let e := chart i
  let f := chart j ∘ L ∘ e.symm
  let w := rep j ∘ f
  let A := F.A ∘ rep i
  let B := fun z : D₂ => A z j • w z
  have ht : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    simpa only [e,(chart i).left_inv hi] using
      ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto
  have hdom : ∀ᶠ z in 𝓝 (e x), e.symm z ∈ V ∧ L (e.symm z) ∈ (chart j).source :=
    ht.eventually ((hv.eventually_mem hx).and
      ((hl x hx).2.1.tendsto.eventually ((chart j).open_source.eventually_mem hj)))
  have iff' (z : D₂) (hz : L (e.symm z) ∈ (chart j).source) :
      agrees F L (e.symm z) ↔ A z = B z :=
    agrees_iff (rep_ne i z) (point_eq (rep_ne i z)) (rep_self j (f z))
      ((point_eq (rep_ne j (f z))).trans ((chart j).left_inv hz))
  have he : A =ᶠ[𝓝 (e x)] B := by
    apply continue_in_ball
    · filter_upwards [hdom] with z hz
      have htr : z ∈ e.target := mem_univ z
      have hf := (hl _ hz.1).2.2 i j (e.map_target htr) hz.2
      change DifferentiableAt ℂ f (e (e.symm z)) at hf
      rw [e.right_inv htr] at hf
      have hw : DifferentiableAt ℂ w z := (rep_analytic j (f z)).differentiableAt.comp z hf
      have hA : DifferentiableAt ℂ A z := differentiableAt_pi.mpr fun k =>
        (F.entire k _).comp z (rep_analytic i z).differentiableAt
      exact ⟨hA,(differentiableAt_pi.mp hA j).smul hw⟩
    · apply (e.continuousAt hi).tendsto.frequently
      apply ((mem_closure_iff_frequently.mp hcl).and_eventually
        ((e.open_source.eventually_mem hi).and
          ((e.continuousAt hi).tendsto.eventually hdom.eventually_nhds))).mono
      rintro y ⟨hy,hy',hy''⟩
      have hs' := (e.continuousAt_symm (e.map_source hy')).tendsto
      rw [e.left_inv hy'] at hs'
      filter_upwards [hs'.eventually (show ∀ᶠ u in 𝓝 y, agrees F L u from hy),hy'']
        with z hz hz'
      exact (iff' z hz'.2).mp hz
  show ∀ᶠ y in 𝓝 x, agrees F L y
  filter_upwards [e.open_source.eventually_mem hi,
    (e.continuousAt hi).tendsto.eventually (hdom.and he)] with y hy hy'
  have h : agrees F L (e.symm (e y)) := (iff' _ hy'.1.2).mpr hy'.2
  rwa [e.left_inv hy] at h

end Levi.CP2
