import Levi.JBase
import Levi.Realize
import Levi.PerfectSection

/-!
# From a Jouanolou presentation to a closed homogeneous set

The cross product of the radial field and the cyclic monomial field
is an Euler-horizontal homogeneous form. Its kernel contains every
complex multiple of the latter field. A hypothetical exceptional set
meets the middle coordinate line away from the two vertices.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Levi.FlowBox

def form (d : ℕ) : Form d where
  A v i := v (i+1) * J d v (i+2) - v (i+2) * J d v (i+1)
  entire i := by unfold J; fun_prop
  hom c v i := by
    simp only [J, Pi.smul_apply, smul_eq_mul, mul_pow, pow_succ]
    ring
  radial v := by
    rw [Fin.sum_univ_three]
    change (v 1 * J d v 2 - v 2 * J d v 1) * v 0 +
      (v 2 * J d v 0 - v 0 * J d v 2) * v 1 +
      (v 0 * J d v 1 - v 1 * J d v 0) * v 2 = 0
    ring

variable {I : Type*} {B : Boxes P I} {d : ℕ} {K : Set P}

theorem annihilates (d : ℕ) (v : Vec) (a : ℂ) :
    (∑ i, (form d).A v i * (a • J d v) i) = 0 := by
  rw [Fin.sum_univ_three]
  change (v 1 * J d v 2 - v 2 * J d v 1) * (a * J d v 0) +
    (v 2 * J d v 0 - v 0 * J d v 2) * (a * J d v 1) +
    (v 0 * J d v 1 - v 1 * J d v 0) * (a * J d v 2) = 0
  ring

theorem zero_of_radial {v : Vec} {a : ℂ} (he : J d v = a • v) :
    (form d).A v = 0 := by
  funext i
  change v (i+1) * J d v (i+2) - v (i+2) * J d v (i+1) = 0
  rw [he, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

def fullCone (K : Set P) : Set Vec := insert 0 (cone K)

theorem cone_closed (hK : IsClosed K) : IsClosed (fullCone K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro v hv
  have hn : v ≠ 0 := fun h => hv (Or.inl h)
  have hi : point v ∈ Kᶜ := by
    rw [point_eq hn]
    exact fun hh => hv (Or.inr ⟨hn,hh⟩)
  filter_upwards [continuousAt_id.eventually_ne (show id v ≠ 0 from hn),
    (continuousAt_point hn).preimage_mem_nhds (hK.isOpen_compl.mem_nhds hi)] with w hw hk
  rintro (he | ⟨hn',hp⟩)
  · exact hw he
  · exact hk ((point_eq hn').symm ▸ hp : point w ∈ K)

theorem trapped (h : Presents (form d) B) (hK : B.atlas.RegularCompact K) :
    Trapped d (fullCone K) where
  closed := cone_closed hK.compact.isClosed
  scale := by
    rintro v (he|hv) c
    · subst v; exact Or.inl (smul_zero _)
    by_cases hz : c = 0
    · subst c; exact Or.inl (zero_smul _ _)
    exact Or.inr (cone_smul hv hz)
  regular := by
    intro v hmem hv a he
    obtain ⟨_,hp⟩ := (show v ∈ cone K from Or.resolve_left hmem hv)
    exact (h.regular v hv).mp (hK.regular hp) (zero_of_radial he)
  arc := by
    intro v hmem hv a
    obtain ⟨_,hp⟩ := (show v ∈ cone K from Or.resolve_left hmem hv)
    obtain ⟨u,hu,hd,ht⟩ := h.realize hK.saturated hv hp (hK.regular hp) _ (annihilates d v a)
    exact ⟨u,hu,hd,ht.mono fun _ hh => Or.inr hh⟩

private theorem axis {v : Vec} (hv : v ≠ 0) (hy : v 1 = 0) (hx : v 0 = 0) :
    mk v hv = point ![0,0,1] := by
  have hz : v 2 ≠ 0 := by
    intro hn
    apply hv
    funext i
    fin_cases i
    · exact hx
    · exact hy
    · exact hn
  have he : (![0,0,1] : Vec) ≠ 0 := nonzero_of_coord (i := 2) one_ne_zero
  rw [point_eq he,eq_comm,mk_eq_iff]
  refine ⟨v 2,hz,?_⟩
  funext i
  fin_cases i <;> simp [hx,hy]

private theorem other_axis {v : Vec} (hv : v ≠ 0) (hy : v 1 = 0) (hz : v 2 = 0) :
    mk v hv = point ![1,0,0] := by
  have hx : v 0 ≠ 0 := by
    intro hn
    apply hv
    funext i
    fin_cases i
    · exact hn
    · exact hy
    · exact hz
  have he : (![1,0,0] : Vec) ≠ 0 := nonzero_of_coord (i := 0) one_ne_zero
  rw [point_eq he,eq_comm,mk_eq_iff]
  refine ⟨v 0,hx,?_⟩
  funext i
  fin_cases i <;> simp [hz,hy]

theorem line_point (h : Presents (form d) B) (hK : B.atlas.Exceptional K) :
    ∃ v ∈ fullCone K, v 0 ≠ 0 ∧ v 1 = 0 ∧ v 2 ≠ 0 := by
  have hi := (h.perfect_section (q := 0) (g := fun v => v 1) hK
    (differentiable_apply 1) (by intros; simp)).2
  by_contra hno
  apply hi
  apply (finite_singleton (point ![0,0,1]) |>.insert (point ![1,0,0])).subset
  rintro p ⟨hp,v,hv,rfl,hy⟩
  by_cases hx : v 0 = 0
  · exact Or.inr (axis hv hy hx)
  by_cases hz : v 2 = 0
  · exact Or.inl (other_axis hv hy hz)
  exact False.elim (hno ⟨v,Or.inr ⟨hv,hp⟩,hx,hy,hz⟩)

end Levi.CP2.Jouanolou
