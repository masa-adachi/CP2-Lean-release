import Levi.NineBounds
import Levi.NineGauge

/-!
# Uniform plaque disks and compact families of recenterings

For each closed graph box a tube argument provides a positive radius on
which the holomorphic gauge never vanishes. One common smaller radius
works for the whole finite cover. Matching graph points at the chosen
circle then parameterize compact families of admissible changes of chart.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets
variable {K : Set P} {C D : Patch K} {R : ℝ}

theorem disk_compact (C : Patch K) : IsCompact (disk C) := isCompact_closedBall _ _

theorem valid_radius (C : Patch K) : ∃ R > 0, valid C R := by
  let H (p : X × ℂ) := (∀ᶠ u in 𝓝 (shift p.1 p.2), good C.A u) ∧ gauge C.A p.1 p.2 ≠ 0
  have h : ∀ q ∈ disk C, ∀ᶠ p in 𝓝 (q,(0 : ℂ)), H p := by
    intro q hq
    have hg := C.reg q hq
    have hg' : ∀ᶠ u in 𝓝 (shift q 0), good C.A u := by rwa [shift_zero]
    have hc := gauge_cont C.strong hg.self_of_nhds hg'.self_of_nhds
    exact (continuous_shift.continuousAt.eventually hg'.eventually_nhds).and
      (hc.eventually_ne (gauge_ne C.strong hg.self_of_nhds))
  obtain ⟨R,hR,hm⟩ := compact_tube (disk_compact C) h
  exact ⟨R,hR,fun q hq z hz => hm q hq z (mem_closedBall_zero_iff.mp hz)⟩

theorem disks {I : Type} [Finite I] [Nonempty I] (D : I → Patch K) :
    ∃ R > 0, ∀ i, valid (D i) R := by
  choose r hr hv using fun i => valid_radius (D i)
  obtain ⟨i,hi⟩ := Finite.exists_min r
  exact ⟨r i,hr i,fun j q hq z hz => hv j q hq z (closedBall_subset_closedBall (hi j) hz)⟩

def pairs (C D : Patch K) (R : ℝ) : Set Data :=
  {r | ∃ q ∈ disk C, ∃ z ∈ sphere (0:ℂ) R, ∃ p ∈ disk D,
    loc C.A (shift q z) = loc D.A p ∧ r = (shift q z,p,gauge C.A q z)}

theorem pairs_compact (h : valid C R) : IsCompact (pairs C D R) := by
  let S := (disk C ×ˢ sphere (0:ℂ) R) ×ˢ disk D
  let F (u : (X × ℂ) × X) := loc C.A (shift u.1.1 u.1.2)
  let G (u : (X × ℂ) × X) := loc D.A u.2
  let B := {u ∈ S | F u = G u}
  let J (u : (X × ℂ) × X) : Data :=
    (shift u.1.1 u.1.2,u.2,gauge C.A u.1.1 u.1.2)
  have hs : IsCompact S :=
    ((disk_compact C).prod (isCompact_sphere _ _)).prod (disk_compact D)
  have ha (u) (hu : u ∈ S) : good C.A (shift u.1.1 u.1.2) :=
    (h _ hu.1.1 _ (sphere_subset_closedBall hu.1.2)).1.self_of_nhds
  have hf : ContinuousOn F S := by
    intro u hu
    exact ((cont_loc (ha u hu)).comp (f := fun u : (X × ℂ) × X => shift u.1.1 u.1.2)
      (continuous_shift.comp continuous_fst).continuousAt).continuousWithinAt
  have hg : ContinuousOn G S := by
    intro u hu
    exact ((cont_loc (D.reg _ hu.2).self_of_nhds).comp (f := Prod.snd)
      continuousAt_snd).continuousWithinAt
  have hb : IsCompact B := hs.of_isClosed_subset (hs.isClosed.isClosed_eq hf hg)
    (fun _ hu => hu.1)
  have hj : ContinuousOn J B := by
    intro u hu
    have hc := gauge_cont C.strong (C.reg _ hu.1.1.1).self_of_nhds (ha u hu.1)
    exact ((continuous_shift.comp continuous_fst).continuousAt.prodMk
      (continuousAt_snd.prodMk (hc.comp (f := Prod.fst) continuousAt_fst))).continuousWithinAt
  have he : pairs C D R = J '' B := by
    ext r
    constructor
    · rintro ⟨q,hq,z,hz,p,hp,e,rfl⟩
      exact ⟨((q,z),p),⟨⟨⟨hq,hz⟩,hp⟩,e⟩,rfl⟩
    · rintro ⟨⟨⟨q,z⟩,p⟩,⟨⟨⟨hq,hz⟩,hp⟩,e⟩,rfl⟩
      exact ⟨q,hq,z,hz,p,hp,e,rfl⟩
  exact he.symm ▸ hb.image_of_continuousOn hj

theorem pairs_admissible (h : valid C R) (hr : 0 < R) {r : Data} (hu : r ∈ pairs C D R) :
    admissible C.A D.A r := by
  obtain ⟨q,hq,z,hz,p,hp,he,rfl⟩ := hu
  obtain ⟨ha,hn⟩ := h q hq z (sphere_subset_closedBall hz)
  have hz' : z ≠ 0 := norm_pos_iff.mp ((mem_sphere_zero_iff_norm.mp hz).symm ▸ hr)
  exact ⟨⟨ha,D.reg p hp,he,hn⟩,gauge_lt C.strong (C.reg q hq).self_of_nhds
    ha.self_of_nhds hz'⟩

end Levi.CP2.Nine
