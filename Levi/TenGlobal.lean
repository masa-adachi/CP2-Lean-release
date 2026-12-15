import Levi.TenIndependent
import Levi.TenGrid
import Levi.TenDual
import Levi.TenAtlas
import Levi.TenSlope
import Levi.TenMaximum
import Levi.TenCount
import Levi.TenRational
import Levi.TenTube

/-!
# Rationality on an affine ball via compact neighborhoods and dilations

The line field need only be holomorphic near a compact set supporting
inward disks. No topological separation or extension through the two
sides is used. All the dilations are selected after the fixed cover and
the numerical dimensions have been chosen.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

open DiscCover
variable {C U K : Set P} {L : P → P} {r : ℝ} {τ : Equiv.Perm (Fin 3)} {o : D₂}

private theorem normalized_over {x : P} (hx : x ∈ (chart (τ 2)).source) :
    Over (normalizedDual τ x) x := by
  refine ⟨rep_ne _ _,?_⟩
  exact (point_eq (rep_ne _ _)).trans ((chart (τ 2)).left_inv hx)

private theorem block_relation {m n : ℕ} {t : Fin m → ℂ}
    (hr : 0 < r) (ht : ∀ j, t j ∈ ball (0:ℂ) 2)
    (hp : ∀ z ∈ ball (0:D₂) (2*r),
      (chart (τ 0)).symm (o+z) ∈ C ∧ L ((chart (τ 0)).symm (o+z)) ∈ (chart (τ 2)).source)
    {a : Fin m × Grid n → ℂ}
    (ha : Vanish C (fun j => dual L (τ 0) o (t j)) (component τ o) a) :
    ∀ z ∈ ball (0:D₂) r, ∑ k, a k * blocks (slope τ L o) n t k z = 0 := by
  intro z hz
  let x := (chart (τ 0)).symm (o+z)
  let w (j : Fin m) := normalizedDual τ (L ((chart (τ 0)).symm (o+t j • z)))
  have hx : x ∈ C := (hp z (ball_subset_ball (by linarith : r ≤ 2*r) hz)).1
  have hv : Over (rep (τ 0) (o+z)) x := ⟨rep_ne _ _,point_eq (rep_ne _ _)⟩
  have hw (j) : Over (w j) (dual L (τ 0) o (t j) x) := by
    unfold dual x
    rw [moved_affine]
    exact normalized_over (hp _ (smul_disk hr hz (ht j))).2
  have hn (j) : w j (τ 2) = 1 := rep_self _ _
  refine Eq.trans (Finset.sum_congr rfl ?_) (ha x hx _ hv w hw)
  intro k _
  rw [component_eq τ o k z w hn]
  rfl

/-- Fix the cover before choosing the number and degree of the blocks.
The section bound then rules out independence for *every* tuple of
dilations in the allowed neighborhood. -/
private theorem dependent_blocks {I : Type} [Fintype I] {V : P → Set P} {d : ℝ}
    (A : Atlas C V I) (hR : ∀ x ∈ C, Readable (dual L (τ 0) o) d (V x))
    (hr : 0 < r) (hp : ∀ z ∈ ball (0:D₂) (2*r),
      (chart (τ 0)).symm (o+z) ∈ C ∧ L ((chart (τ 0)).symm (o+z)) ∈ (chart (τ 2)).source) :
    ∃ m n : ℕ, ∀ t : Fin m → ℂ, (∀ j, t j ∈ ball (1:ℂ) d ∩ ball (0:ℂ) 2) →
      ¬ Independent r (blocks (slope τ L o) n t) := by
  obtain ⟨m,n,N,hcard,hsmall⟩ := count I
  refine ⟨m,n,?_⟩
  intro t ht hind
  let G (j : Fin m) := dual L (τ 0) o (t j)
  have hG : ∀ x ∈ C, ∀ j, LocalLift (G j) (V x) := by
    intro x hx j
    obtain ⟨i,hi⟩ := hR x hx
    exact ⟨i,hi _ (ht j).1⟩
  obtain ⟨a,ha,hvanish⟩ := dim_section A G hG
    (component τ o : Fin m × Grid n → Section m (n+n)) N hcard hsmall
  have hrel := block_relation (τ := τ) (o := o) (t := t) (L := L)
    hr (fun j => (ht j).2) hp hvanish
  exact ha (funext (hind a hrel))

/-- Local rationality follows by comparing the geometric upper bound on
independent blocks with the lower bound for a nonrational function. -/
theorem rational_slope (hc : IsCompact C) (hd : Pushed C)
    (ho : IsOpen U) (hs : C ⊆ U) (hl : ∀ x ∈ U, LineAt L x)
    (hr : 0 < r) (hp : ∀ z ∈ ball (0:D₂) (2*r),
      (chart (τ 0)).symm (o+z) ∈ C ∧ L ((chart (τ 0)).symm (o+z)) ∈ (chart (τ 2)).source ∧
      DifferentiableAt ℂ (slope τ L o) z) : RationalOn r (slope τ L o) := by
  obtain ⟨d,hd',V,hV,hR⟩ := readable hc ho hs hl (τ 0) o
  obtain ⟨I,hI,⟨A⟩⟩ := atlas hc hd V hV
  obtain ⟨m,n,hdep⟩ := dependent_blocks (τ := τ) A hR hr
    (fun z hz => ⟨(hp z hz).1,(hp z hz).2.1⟩)
  by_contra h
  have hn : (ball (1:ℂ) d ∩ ball (0:ℂ) 2).Nonempty :=
    ⟨1,mem_ball_self hd',mem_ball_zero_iff.mpr (by norm_num)⟩
  obtain ⟨t,ht,hi⟩ := many_blocks hr (fun z hz => (hp z hz).2.2) h
    (isOpen_ball.inter isOpen_ball) hn inter_subset_right n m
  exact hdep t ht hi

/-- Local rationality of the slope near a nonempty compact set carrying discs. -/
theorem slope_germs_of_discs (hk : HasDiscs K) (hcK : IsCompact K) (hnK : K.Nonempty)
    (ho : IsOpen U) (hs : K ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) :
    ∃ (τ : Equiv.Perm (Fin 3)) (S : Set P), IsOpen S ∧ S.Nonempty ∧ S ⊆ U ∧
      (∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source) ∧ SlopeGerms τ S L := by
  obtain ⟨C,hc,hkC,hCU,hd⟩ := tube_of_discs hk hcK ho hs
  obtain ⟨τ,o,r,hr,hp⟩ := slope_ball ho (hnK.mono hkC) hCU hl
  obtain ⟨s,_,hsr,p,q,hp',hq,he,hn⟩ := rational_slope hc hd ho hCU hl hr hp
  let W := {x | x ∈ U ∧ x ∈ (chart (τ 0)).source ∧ L x ∈ (chart (τ 2)).source}
  have hW (z) (hz : z ∈ ball (0:D₂) s) : (chart (τ 0)).symm (o+z) ∈ W :=
    have hz' := hp z (ball_subset_ball hsr hz)
    ⟨hCU hz'.1,(chart (τ 0)).map_target (mem_univ _),hz'.2.1⟩
  obtain ⟨T,hT,hTn,hTW,hg⟩ := rational_germs (τ := τ) (L := L) hW hp' hq he hn
  exact ⟨τ,T,hT,hTn,fun _ ht => (hTW ht).1,fun _ ht => (hTW ht).2,hg⟩

theorem slope_germs (hk : SmoothLeviFlat K) (ho : IsOpen U) (hs : K ⊆ U)
    (hl : ∀ x ∈ U, LineAt L x) :
    ∃ (τ : Equiv.Perm (Fin 3)) (S : Set P), IsOpen S ∧ S.Nonempty ∧ S ⊆ U ∧
      (∀ y ∈ S, y ∈ (chart (τ 0)).source ∧ L y ∈ (chart (τ 2)).source) ∧ SlopeGerms τ S L :=
  slope_germs_of_discs hk.discs hk.compact hk.nonempty ho hs hl

end Levi.CP2.Ten
