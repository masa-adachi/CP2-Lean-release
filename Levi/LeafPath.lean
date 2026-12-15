import Levi.TangentPath
import Levi.GermDarboux

/-!
# Flow-box leaves are covered by paths tangent to the homogeneous form

For a local lift of a plaque, restrict the longitudinal coordinate to a
short segment. The resulting real paths can be followed in either
direction. Connectedness then propagates reachability to the whole plaque.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {I : Type*} {d : ℕ} {F : Form d} {B : Boxes P I}

private theorem go_back {u : ℝ → Vec} (h : TangentPath F u) :
    TangentPath F (fun t => u (1-t)) := by
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1 - t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  refine ⟨fun t ht => h.reg _ (hmem t ht),?_⟩
  intro t ht
  obtain ⟨w,hw,hzero⟩ := h.tangent _ (hmem t ht)
  have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  refine ⟨(-1:ℝ) • w,hw.scomp t ha,?_⟩
  simp only [neg_one_smul,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,hzero,neg_zero]

private theorem two_way {u : ℝ → Vec} (h : TangentPath F u) :
    Travel F (point (u 0)) (point (u 1)) ∧ Travel F (point (u 1)) (point (u 0)) := by
  refine ⟨.next h .start,?_⟩
  have h' := Travel.next (go_back h) .start
  simpa only [sub_zero,sub_self] using h'

private theorem near_plaque (h : Presents F B) {p : P} {i : I} (hi : p ∈ (B.e i).source) :
    ∀ᶠ y in 𝓝 p, B.t i y = B.t i p → Travel F p y ∧ Travel F y p := by
  obtain ⟨v,ha,_,h0,hm,he,_,hd⟩ := h.plaque_germ hi
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (hm.and hd))
  have hstep (z : ℂ) (hz : dist z 0 < r) :
      Travel F p (point (v z)) ∧ Travel F (point (v z)) p := by
    let u := fun t : ℝ => v ((t:ℂ) * z)
    have hb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : dist ((t:ℂ) * z) 0 < r := by
      rw [dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
      rw [dist_zero_right] at hz
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hz
    have hp : TangentPath F u := by
      constructor
      · intro t ht
        obtain ⟨hn,hk⟩ := (hball (hb t ht)).2.1
        exact ⟨hn,(h.regular _ hn).mp (B.atlas.regular_of_leaf hk)⟩
      · intro t ht
        obtain ⟨hat,_,htan⟩ := hball (hb t ht)
        have ht' : HasDerivAt (fun s : ℂ => s*z) z (t:ℂ) := by
          simpa using (hasDerivAt_id' (t:ℂ)).mul_const z
        have hx := hat.differentiableAt.hasDerivAt.scomp (t:ℂ) ht'
        refine ⟨z • deriv v ((t:ℂ) * z),hasDerivAt_pi.mpr (fun j => ?_),?_⟩
        · exact (hasDerivAt_pi.mp hx j).comp_ofReal
        · simp only [u,Pi.smul_apply,smul_eq_mul]
          simp_rw [mul_left_comm ((F.A _) _) z]
          rw [← Finset.mul_sum,htan,mul_zero]
    simpa only [u,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,h0] using two_way hp
  have ht : Tendsto (fun y => (B.e i y).1 - (B.e i p).1) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self] using (((B.e i).continuousAt hi).fst.tendsto.sub_const (B.e i p).1)
  filter_upwards [ht.eventually he,ht (Metric.ball_mem_nhds (0:ℂ) hr),
    (B.e i).open_source.mem_nhds hi] with y hye hyb hyi hyt
  have hy := hstep ((B.e i y).1 - (B.e i p).1) hyb
  change (B.e i y).2 = (B.e i p).2 at hyt
  rw [hye,add_sub_cancel,← hyt,Prod.mk.eta,(B.e i).left_inv hyi] at hy
  exact hy

theorem Presents.path_saturated (h : Presents F B) (p : P) :
    B.atlas.Saturated (F.pathLeaf p) := by
  apply B.atlas.saturated_of_step
  rintro x y hx ⟨i,hix,hiy,he⟩
  let D := B.plaque i x
  let S := F.pathLeaf p
  have local_const (z : P) (hz : z ∈ D) :
      ∀ᶠ w in 𝓝 z, w ∈ D → (w ∈ S ↔ z ∈ S) := by
    filter_upwards [near_plaque h (i := i) hz.1] with w hw hwd
    obtain ⟨hzw,hwz⟩ := hw (hwd.2.trans hz.2.symm)
    exact ⟨fun hw' => Travel.trans hw' hwz,fun hz' => Travel.trans hz' hzw⟩
  let U := (closure (D \ S))ᶜ
  let V := (closure (D ∩ S))ᶜ
  have cover' : D ⊆ U ∪ V := by
    intro z hz
    by_cases hzs : z ∈ S
    · left
      intro h'
      obtain ⟨w,⟨hw,hn⟩,hh⟩ := ((mem_closure_iff_frequently.mp h').and_eventually
        (local_const z hz)).exists
      exact hn ((hh hw).mpr hzs)
    · right
      intro h'
      obtain ⟨w,⟨hw,hn⟩,hh⟩ := ((mem_closure_iff_frequently.mp h').and_eventually
        (local_const z hz)).exists
      exact hzs ((hh hw).mp hn)
  have dis : D ∩ (U ∩ V) = ∅ := by
    apply eq_empty_of_forall_not_mem
    rintro z ⟨hz,hu,hv⟩
    by_cases hzs : z ∈ S
    · exact hv (subset_closure ⟨hz,hzs⟩)
    · exact hu (subset_closure ⟨hz,hzs⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp (B.plaque_connected hix)
      U V isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl cover' dis with hu | hv
  · have hy : y ∈ D := ⟨hiy,he.symm⟩
    exact by_contra fun hn => hu hy (subset_closure ⟨hy,hn⟩)
  · exact False.elim (hv ⟨hix,rfl⟩ (subset_closure ⟨⟨hix,rfl⟩,hx⟩))

theorem Presents.leaf_subset_path (h : Presents F B) (p : P) :
    B.atlas.leaf p ⊆ F.pathLeaf p :=
  fun _ hy => h.path_saturated p (show p ∈ F.pathLeaf p from Travel.start) hy

end Levi.CP2
