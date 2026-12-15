import Levi.PencilProjective
import Levi.PencilGeometry

/-!
# A canonical sum in the affine pencil frame

After normalization the distinguished tangent line has parameter ∞.
On the complement use [z : 1 : w]. The leading coefficient of the
vertical polynomial does not vanish because the line is transverse
to the foliation at the center. In particular d distinct contacts
exhaust the fiber. No enumeration enters the definition of the sum.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ}

/-- At a normalized center we use these three conditions only. -/
structure AtCenter (F : Form d) : Prop where
  tangent : centerA F.A 0 = 0
  regular : centerC F.A 0 ≠ 0
  simple : fderiv ℂ (centerA F.A) 0 (1,0) ≠ 0

theorem NormalizedCenter.atCenter {v w u : Vec} (h : NormalizedCenter F v w u) :
    AtCenter (centeredForm F v w u) := ⟨h.tangent,h.regular,h.simple⟩

/-- The affine base chart [z : 1 : w]. -/
def affineFamily (F : Form d) (U : ℂ × ℂ → ℝ) : MetricFamily :=
  ⟨fun p => F.A ![p.1,1,p.2] 2, fun p => F.A ![p.1,1,p.2] 0, U⟩

/-- The second chart [1 : t : w], away from its point at infinity. -/
def finiteFamily (F : Form d) (U : ℂ × ℂ → ℝ) : MetricFamily :=
  ⟨fun p => F.A ![1,p.1,p.2] 2, fun p => F.A ![1,p.1,p.2] 1, U⟩

theorem affine_diff (F : Form d) (p : ℂ × ℂ) (j : Fin 3) :
    DifferentiableAt ℂ (fun x : ℂ × ℂ => F.A ![x.1,1,x.2] j) p := by
  apply (F.entire j _).comp (f := fun x : ℂ × ℂ => ![x.1,1,x.2]) p
  apply differentiableAt_pi.mpr
  intro i
  match i with
  | 0 => exact differentiableAt_fst
  | 1 => exact differentiableAt_const _
  | 2 => exact differentiableAt_snd

theorem affine_contact (F : Form d) (U : ℂ × ℂ → ℝ) (z w : ℂ) :
    (affineFamily F U).p z w = contact F ![z,1,0] ![0,0,1] w := by
  have he : w • (![0,0,1] : Vec) + ![z,1,0] = ![z,1,w] := by
    funext i
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
  simp [contact,he,pairing,Fin.sum_univ_three,MetricFamily.p,affineFamily]

theorem AtCenter.nonzero (h : AtCenter F) (z : ℂ) :
    ¬ ∀ w, (affineFamily F U).p z w = 0 := by
  intro hz
  let x : Vec := ![z,1,0]
  let y : Vec := ![0,0,1]
  have ht : contact F y x =ᶠ[𝓝[≠] (0:ℂ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    rw [contact_transition F y x ht]
    exact mul_eq_zero_of_right _ ((affine_contact F U z _).symm.trans (hz _))
  have hn : contact F y x 0 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((contact_diff F y x).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ht
  have ha : F.A (![0,0,1] : Vec) 0 = 0 := h.tangent
  apply h.regular
  change F.A (![0,0,1] : Vec) 1 = 0
  simpa [contact,pairing,x,y,Fin.sum_univ_three,ha] using hn

/-- The contact set and the sum use the point of the divisor as the index. -/
abbrev RootsAt (G : MetricFamily) (z : ℂ) := {w : ℂ // G.p z w = 0}

def contribution (G : MetricFamily) (z w : ℂ) := (G.root (fun _ => w)).B z

def baseSum (G : MetricFamily) (z : ℂ) :=
  ∑ᶠ w : RootsAt G z, contribution G z w.1

theorem AtCenter.card_bound (h : AtCenter F) (U : ℂ × ℂ → ℝ) (z : ℂ) :
    ∃ s : Finset ℂ, s.card ≤ d ∧ ∀ w, w ∈ s ↔ (affineFamily F U).p z w = 0 := by
  classical
  obtain ⟨p,hp,he⟩ := contact_polynomial F ![z,1,0] ![0,0,1]
  have hn : p ≠ 0 := by
    intro h₀
    exact h.nonzero (U := U) z fun w => by rw [affine_contact,← he,h₀,Polynomial.eval_zero]
  refine ⟨p.roots.toFinset,p.roots.toFinset_card_le.trans ((Polynomial.card_roots' p).trans hp),?_⟩
  intro w
  rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,he,affine_contact]

/-- In a regular fiber, once d distinct roots have been found, no extra
coverage condition is required. This also deals with d = 0. -/
theorem AtCenter.sum_eq (h : AtCenter F) (U : ℂ × ℂ → ℝ) (z : ℂ)
    {ι : Type*} [Fintype ι] (a : ι → ℂ) (hc : Fintype.card ι = d)
    (hi : Function.Injective a) (hz : ∀ i, (affineFamily F U).p z (a i) = 0) :
    baseSum (affineFamily F U) z = ∑ i, contribution (affineFamily F U) z (a i) := by
  classical
  obtain ⟨s,hs,he⟩ := h.card_bound U z
  let G := affineFamily F U
  let b : RootsAt G z ≃ ↥s := Equiv.subtypeEquivRight (fun w => (he w).symm)
  letI : Fintype (RootsAt G z) := Fintype.ofEquiv ↥s b.symm
  let e : ι → RootsAt G z := fun i => ⟨a i,hz i⟩
  have hin : Function.Injective e := fun i j hij => hi (congrArg Subtype.val hij)
  have hle : Fintype.card (RootsAt G z) ≤ d := by
    rw [Fintype.card_congr b,Fintype.card_coe]
    exact hs
  have hb := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨hin,le_antisymm (Fintype.card_le_of_injective _ hin) (hc.symm ▸ hle)⟩
  change (∑ᶠ w : RootsAt G z, contribution G z w.1) = _
  rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (Equiv.ofBijective e hb) _ _ (fun _ => rfl)).symm

/-- Changing the local frame by a vertical unit can add a holomorphic
function to (7). This term drops out of (9). -/
theorem positive_of_holomorphic_difference {B A H : ℂ → ℂ} {z : ℂ}
    (ha : PositiveAt A z) (hh : AnalyticAt ℂ H z)
    (he : B =ᶠ[𝓝 z] fun t => A t - H t) : PositiveAt B z := by
  have hd : ContDiffAt ℝ 1 H z := hh.contDiffAt.restrict_scalars ℝ
  refine ⟨(ha.1.sub hd).congr_of_eventuallyEq he,?_⟩
  rw [dbar_congr he,dbar_sub (ha.1.differentiableAt le_rfl) (hd.differentiableAt le_rfl),
    dbar_hol hh.differentiableAt,sub_zero]
  exact ha.2

end Levi.ConePencil
