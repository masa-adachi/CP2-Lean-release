import Levi.ConePotential
import Levi.PencilParameter

/-!
# A difference estimate without extending the leafwise motion

On the core we compare the reduced logarithms at the same fiber
coordinate. In the collar we compare the log densities pulled back by
holomorphic leaf transport. Only the two level curves of the overlap
are used for matching. The harmonic height is rescaled to have values
one and three on these curves.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set Metric Levi.Transverse
open scoped ContDiff Classical

/-- The height is zero outside the reference domain. -/
structure HeightRegions (D : Set ℂ) where
  y : ℂ → ℝ
  cont : Continuous y
  positive : ∀ w, w ∈ D ↔ 0 < y w
  bounded : Bornology.IsBounded D
  smooth : ∀ w ∈ D, y w < 3 → ContDiffAt ℝ ∞ y w
  harmonic : ∀ w ∈ D, y w < 3 → planarLap y w = 0

namespace HeightRegions
variable {D : Set ℂ} (Y : HeightRegions D)

def core := {w | 1 ≤ Y.y w}
def collar := {w | 0 < Y.y w ∧ Y.y w < 3}

theorem core_inside : Y.core ⊆ D :=
  fun w hw => (Y.positive w).mpr (lt_of_lt_of_le zero_lt_one hw)

theorem compact : IsCompact Y.core :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const Y.cont)
    (Y.bounded.subset Y.core_inside)

theorem inner_open : IsOpen Y.collar :=
  (isOpen_lt continuous_const Y.cont).inter (isOpen_lt Y.cont continuous_const)

theorem collar_inside : Y.collar ⊆ D := fun w hw => (Y.positive w).mpr hw.1

theorem edge {w : ℂ} (hw : w ∈ frontier Y.collar) : w ∈ frontier D ∨ Y.y w = 3 := by
  have hh : Y.y w ≤ 3 :=
    closure_minimal (show Y.collar ⊆ {p | Y.y p ≤ 3} from fun _ h => h.2.le)
      (isClosed_le Y.cont continuous_const) hw.1
  by_cases h : w ∈ D
  · right
    exact hh.eq_or_lt.resolve_right fun h' =>
      hw.2 (Y.inner_open.interior_eq.symm ▸ (show w ∈ Y.collar from ⟨(Y.positive w).mp h,h'⟩))
  · exact Or.inl ⟨closure_mono Y.collar_inside hw.1,fun h' => h (interior_subset h')⟩

/-- An estimate with two changes of coordinates. The comparison errors
are needed only on the levels 1 and 3. -/
structure Pair (f g : ℂ → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  core_smooth : ∀ x ∈ Y.core, ContDiffAt ℝ ∞ f x
  core_equation : ∀ x ∈ Y.core, ∃ c : ℝ, 0 ≤ c ∧ |planarLap f x - c * f x| ≤ 4 * B
  collar_smooth : ∀ w ∈ Y.collar, ContDiffAt ℝ ∞ g w
  collar_equation : ∀ w ∈ Y.collar, ∃ c : ℝ, 0 ≤ c ∧ planarLap g w = c * g w
  trace : ∀ w ∈ frontier D, Tendsto g (𝓝[Y.collar] w) (𝓝 0)
  edge_cont : ∀ w, Y.y w = 3 → ContinuousAt g w
  upper : ∀ w, Y.y w = 3 → ∃ x ∈ Y.core, |g w| ≤ |f x| + B
  lower : ∀ x, Y.y x = 1 → ∃ w ∈ Y.collar, Y.y w ≤ 2 ∧ |f x| ≤ |g w| + B

namespace Pair
variable {Y : HeightRegions D} {f g : ℂ → ℝ} {B : ℝ} (P : Y.Pair f g B)

include P in
theorem collar_bound {M : ℝ} (hm : 0 ≤ M) (hf : ∀ x ∈ Y.core, |f x| ≤ M) :
    ∀ w ∈ Y.collar, |g w| ≤ ((M+B)/3) * Y.y w := by
  choose c hc he using P.collar_equation
  let C (w : ℂ) := if h : w ∈ Y.collar then c w h else 0
  have heq (w : ℂ) (hw : w ∈ Y.collar) : C w = c w hw := dif_pos hw
  have hn (w : ℂ) (hw : w ∈ Y.collar) : 0 ≤ C w := (heq w hw).symm ▸ hc w hw
  let A := (M+B)/3
  let v (w : ℂ) := A * Y.y w
  have ha : 0 ≤ A := div_nonneg (add_nonneg hm P.nonneg) (by norm_num)
  have hv (w : ℂ) (hw : w ∈ Y.collar) : ContDiffAt ℝ ∞ v w :=
    contDiffAt_const.mul (Y.smooth w (Y.collar_inside hw) hw.2)
  have hv₀ (w : ℂ) (hw : w ∈ Y.collar) : 0 ≤ v w := mul_nonneg ha hw.1.le
  refine linear_barrier Y.inner_open (Y.bounded.subset Y.collar_inside) hn
    P.collar_smooth hv ?_ ?_
  · intro w hw
    have hy := Y.smooth w (Y.collar_inside hw) hw.2
    have hv' : planarLap v w = 0 := by
      unfold v
      rw [Levi.CP2.ConeMetric.lap_const_mul A hy,Y.harmonic w (Y.collar_inside hw) hw.2,mul_zero]
    rw [he w hw,heq w hw,sub_self,abs_zero,hv',sub_zero]
    exact mul_nonneg (hc w hw) (hv₀ w hw)
  · intro w hw δ hδ
    rcases Y.edge hw with h|h
    · have hh := (P.trace w h).abs
      rw [abs_zero] at hh
      filter_upwards [hh.eventually (gt_mem_nhds hδ),self_mem_nhdsWithin] with x hx hx'
      exact (sub_le_self _ (hv₀ x hx')).trans_lt hx
    · obtain ⟨x,hx,hx'⟩ := P.upper w h
      have hh : |g w| - v w < δ := by
        unfold v A
        rw [h]
        linarith [hf x hx]
      have hv' : ContinuousAt v w := continuousAt_const.mul Y.cont.continuousAt
      exact (((P.edge_cont w h).abs.sub hv').eventually (gt_mem_nhds hh)).filter_mono
        nhdsWithin_le_nhds

include P in
theorem core_bound {L R : ℝ} (hl : 0 ≤ L)
    (hR : ∀ w ∈ Y.core, ‖w‖ ≤ R)
    (hl' : ∀ w, Y.y w = 1 → |f w| ≤ L) : ∀ x ∈ Y.core, |f x| ≤ L + B * R^2 := by
  let E := {w | 1 < Y.y w}
  have ho : IsOpen E := isOpen_lt continuous_const Y.cont
  have hs : E ⊆ Y.core := fun _ h => show 1 ≤ Y.y _ from le_of_lt h
  have hb := Y.bounded.subset (hs.trans Y.core_inside)
  have hcl : closure E ⊆ Y.core := closure_minimal hs Y.compact.isClosed
  have hed (w : ℂ) (hw : w ∈ frontier E) : Y.y w = 1 :=
    le_antisymm (not_lt.mp (fun he => hw.2 (ho.interior_eq.symm ▸ (show w ∈ E from he)))) (hcl hw.1)
  choose c hc he using P.core_equation
  let C (w : ℂ) := if h : w ∈ Y.core then c w h else 0
  let v := fun w : ℂ => (L+B*R^2) + (-B)*‖w‖^2
  have hv (w : ℂ) : ContDiffAt ℝ ∞ v w :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have hv' (w : ℂ) (hw : w ∈ Y.core) : L ≤ v w := by
    unfold v
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (hR w hw) 2) P.nonneg]
  have hc' (w : ℂ) (hw : w ∈ E) : 0 ≤ C w := by simpa [C,hs hw] using hc w (hs hw)
  have he' (w : ℂ) (hw : w ∈ E) :
      |planarLap f w - C w * f w| ≤ C w * v w - planarLap v w := by
    have hd : C w = c w (hs hw) := dif_pos (hs hw)
    rw [show planarLap v w = 4 * (-B) from planarLap_quadratic _ _ _]
    have h₁ := mul_nonneg (hc' w hw) (hl.trans (hv' w (hs hw)))
    rw [hd] at h₁ ⊢
    linarith [he w (hs hw)]
  have htr (w : ℂ) (hw : w ∈ frontier E) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ x in 𝓝[E] w, |f x| - v x < δ := by
    have hh := ((P.core_smooth w (hcl hw.1)).continuousAt.abs.sub (hv w).continuousAt)
    have hh' : |f w| - v w < δ :=
      (sub_nonpos.mpr ((hl' w (hed w hw)).trans (hv' w (hcl hw.1)))).trans_lt hδ
    exact (hh.eventually (gt_mem_nhds hh')).filter_mono nhdsWithin_le_nhds
  intro x hx
  rcases (show 1 ≤ Y.y x from hx).eq_or_lt with h|h
  · exact (hl' _ h.symm).trans (le_add_of_nonneg_right (mul_nonneg P.nonneg (sq_nonneg _)))
  apply (linear_barrier ho hb hc' (fun w hw => P.core_smooth w (hs hw))
    (fun w _ => hv w) he' htr x h).trans
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr P.nonneg) (sq_nonneg _))

include P in
/-- The level 1 estimate feeds back at most two thirds of the core
maximum. Thus both bounds depend only on B and the size of D. -/
theorem estimates {R : ℝ} (hR : ∀ w ∈ Y.core, ‖w‖ ≤ R) :
    (∀ x ∈ Y.core, |f x| ≤ 5*B + 3*B*R^2) ∧
    ∀ x ∈ Y.collar, |g x| ≤ (2*B + B*R^2) * Y.y x := by
  have hB := P.nonneg
  have hm : ∀ x ∈ Y.core, |f x| ≤ 5*B + 3*B*R^2 := by
    intro x hx
    obtain ⟨w,hw,hmax⟩ := Y.compact.exists_isMaxOn ⟨x,hx⟩
      (show ContinuousOn (fun x => |f x|) Y.core from fun v hv =>
        (P.core_smooth v hv).continuousAt.abs.continuousWithinAt)
    have h₁ := P.collar_bound (abs_nonneg (f w)) (fun _ hv => hmax hv)
    have hx' := P.core_bound (L := 2*((|f w|+B)/3)+B) (by positivity) hR (by
      intro p hp
      obtain ⟨v,hv,h₂,h₃⟩ := P.lower p hp
      linarith [h₁ v hv,mul_le_mul_of_nonneg_left h₂
        (show 0 ≤ (|f w|+B)/3 by positivity)]) w hw
    exact (show |f x| ≤ |f w| from hmax hx).trans (by linarith)
  refine ⟨hm,?_⟩
  have h := P.collar_bound (show 0 ≤ 5*B + 3*B*R^2 by positivity) hm
  rwa [show (5*B + 3*B*R^2 + B)/3 = 2*B+B*R^2 by ring] at h

end Pair
end HeightRegions
end Levi.ConePencil
