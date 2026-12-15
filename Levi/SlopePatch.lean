import Levi.DirectionAgreement
import Levi.Source

/-!
# A connected collar and an affine slope patch

Incidence ensures that a base point and a dual direction have distinct
nonzero homogeneous coordinates. The two coordinates remain nonzero on
an open set after one simultaneous permutation of the three indices.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology

theorem slope_patch {V : Set P} {L : P → P} (hv : IsOpen V) (hn : V.Nonempty)
    (hl : ∀ y ∈ V, LineAt L y) :
    ∃ (τ : Equiv.Perm (Fin 3)) (S : Set P), IsOpen S ∧ S.Nonempty ∧ S ⊆ V ∧
      ∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := chart_cover x
  obtain ⟨k,hk⟩ := chart_cover (L x)
  let u := rep i (chart i x)
  let v := rep k (chart k (L x))
  have hu : u ≠ 0 := rep_ne _ _
  have hv' : v ≠ 0 := rep_ne _ _
  have hux : mk u hu = x := (chart i).left_inv hi
  have hvx : mk v hv' = L x := (chart k).left_inv hk
  have hui : u i ≠ 0 := (chart_mem_iff hu).mp (by rwa [hux])
  have he := (hl x hx).1 u v hu hv' ((point_eq hu).trans hux) ((point_eq hv').trans hvx)
  obtain ⟨j,hij,hj⟩ : ∃ j, i ≠ j ∧ v j ≠ 0 := by
    by_contra! h
    have hzero (j) (hji : j ≠ i) : v j = 0 := h j (Ne.symm hji)
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [hzero j hji,zero_mul]) (by simp)] at he
    have hvi := (mul_eq_zero.mp he).resolve_right hui
    apply hv'
    funext j
    by_cases hji : j = i
    · subst j
      exact hvi
    · exact hzero j hji
  have hj' : L x ∈ (chart j).source := by
    rw [← hvx]
    exact (chart_mem_iff hv').mpr hj
  let e := Equiv.swap (0 : Fin 3) i
  let τ : Equiv.Perm (Fin 3) := e.trans (Equiv.swap (e 2) j)
  have he0 : e 0 = i := Equiv.swap_apply_left _ _
  have hτ0 : τ 0 = i := by
    change Equiv.swap (e 2) j (e 0) = i
    rw [Equiv.swap_apply_of_ne_of_ne (e.injective.ne (by decide : (0 : Fin 3) ≠ 2))
      (by rw [he0]; exact hij),he0]
  have hτ2 : τ 2 = j := Equiv.swap_apply_left _ _
  obtain ⟨S,hS,hopen,hxS⟩ := mem_nhds_iff.mp (inter_mem (hv.mem_nhds hx)
    (inter_mem ((chart i).open_source.mem_nhds hi)
      ((hl x hx).2.1.preimage_mem_nhds ((chart j).open_source.mem_nhds hj'))))
  refine ⟨τ,S,hopen,⟨x,hxS⟩,fun _ h => (hS h).1,?_⟩
  rw [hτ0,hτ2]
  exact fun _ h => (hS h).2

theorem connected_collar {K U : Set P} (hc : IsConnected K) (ho : IsOpen U) (hs : K ⊆ U) :
    ∃ V : Set P, IsOpen V ∧ IsConnected V ∧ K ⊆ V ∧ V ⊆ U := by
  letI := ChartedSpace.locallyConnectedSpace (ℂ × ℂ) P
  obtain ⟨x,hx⟩ := hc.nonempty
  exact ⟨connectedComponentIn U x,ho.connectedComponentIn,
    ⟨⟨x,mem_connectedComponentIn (hs hx)⟩, isPreconnected_connectedComponentIn⟩,
    hc.isPreconnected.subset_connectedComponentIn hx hs, connectedComponentIn_subset U x⟩

end Levi.CP2
