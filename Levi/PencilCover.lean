import Levi.PencilDivisor

/-!
# Persistence of a cover of the tangency divisor

In the normalized pencil, a finite parameter describes a line transverse
to the foliation at the center. Its contact polynomial in the reciprocal
coordinate is therefore nonzero at the origin. This bounds all nearby
affine roots in a common compact disk. Local information at the limiting
roots then controls every nearby contact, including colliding roots.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

variable {d : ℕ} {F : Form d}

/-- Write the contact in the other fiber coordinate. Its direction
depends on the base parameter. -/
private def reciprocalContact (F : Form d) (x : ℂ × ℂ) : ℂ :=
  contact F ![0,0,1] ![x.1,1,0] x.2

private theorem reciprocal_continuous (F : Form d) : Continuous (reciprocalContact F) := by
  let v := fun x : ℂ × ℂ => (![x.1,1,0] : Vec)
  have hv : Continuous v := by
    apply continuous_pi
    intro j
    match j with
    | 0 => exact continuous_fst
    | 1 => exact continuous_const
    | 2 => exact continuous_const
  have hp : Continuous (fun x : ℂ × ℂ => x.2 • v x + ![0,0,1]) :=
    (continuous_snd.smul hv).add continuous_const
  unfold reciprocalContact contact pairing
  apply continuous_finset_sum
  intro i _
  exact ((F.entire i).continuous.comp hp).mul ((continuous_apply i).comp hv)

private theorem reciprocal_nonzero (h : AtCenter F) (z : ℂ) :
    reciprocalContact F (z,0) ≠ 0 := by
  have ha : F.A (![0,0,1] : Vec) 0 = 0 := h.tangent
  have hc : F.A (![0,0,1] : Vec) 1 ≠ 0 := h.regular
  simpa [reciprocalContact,contact,pairing,Fin.sum_univ_three,ha] using hc

/-- A uniform bound on all affine contacts of nearby lines. -/
theorem AtCenter.bounded_roots (h : AtCenter F) (U : ℂ × ℂ → ℝ) (z : ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 z, ∀ w, (affineFamily F U).p t w = 0 → ‖w‖ ≤ R := by
  have hn := (reciprocal_continuous F).continuousAt.eventually_ne (reciprocal_nonzero h z)
  rw [nhds_prod_eq] at hn
  obtain ⟨A,hA,B,hB,hAB⟩ := eventually_prod_iff.mp hn
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨r⁻¹,inv_pos.mpr hr,?_⟩
  filter_upwards [hA] with t ht
  intro w hw
  by_contra! hlarge
  have hw0 := (inv_pos.mpr hr).trans hlarge
  have hi : B w⁻¹ := hsub (show w⁻¹ ∈ ball (0 : ℂ) r by
    rw [mem_ball,dist_zero_right,norm_inv]
    simpa using (inv_lt_inv₀ hw0 (inv_pos.mpr hr)).mpr hlarge)
  have hw' := norm_pos_iff.mp hw0
  apply hAB ht hi
  change contact F ![0,0,1] ![t,1,0] w⁻¹ = 0
  rw [contact_transition F _ _ (inv_ne_zero hw'),inv_inv,← affine_contact F U t w,hw,mul_zero]

/-- A property can be checked separately near each limiting contact,
and only at approaching roots. The parameter filter may restrict to
regular lines on either side of a change of topology. -/
theorem AtCenter.cluster_roots_filter (h : AtCenter F) (U : ℂ × ℂ → ℝ)
    {z : ℂ} {l : Filter ℂ} (hl : l ≤ 𝓝 z) {O : ℂ × ℂ → Prop}
    (hc : ∀ w, (affineFamily F U).p z w = 0 → ∀ᶠ x in l ×ˢ 𝓝 w,
      (affineFamily F U).p x.1 x.2 = 0 → O x) :
    ∀ᶠ t in l, ∀ w, (affineFamily F U).p t w = 0 → O (t,w) := by
  let A := (affineFamily F U).P
  have ht (w : ℂ) : ∀ᶠ x in l ×ˢ 𝓝 w, A x = 0 → O x := by
    by_cases hw : A (z,w) = 0
    · exact hc w hw
    have hd : ContinuousAt A (z,w) := (affine_diff F _ 2).continuousAt
    have ha := hd.eventually_ne hw
    rw [nhds_prod_eq] at ha
    exact (ha.filter_mono (Filter.prod_mono hl le_rfl)).mono fun _ hn h₀ => (hn h₀).elim
  obtain ⟨R,_,hR⟩ := h.bounded_roots U z
  have hu : ∀ᶠ t in l, ∀ w ∈ closedBall (0 : ℂ) R, A (t,w) = 0 → O (t,w) := by
    refine (isCompact_closedBall (0 : ℂ) R).induction_on
      (p := fun V => ∀ᶠ t in l, ∀ w ∈ V, A (t,w) = 0 → O (t,w)) (by simp) ?_ ?_ ?_
    · intro s u hsu hu
      exact hu.mono fun t ht w hw => ht w (hsu hw)
    · intro s u hs hu
      filter_upwards [hs,hu] with t ht ht' w hw using
        hw.elim (ht w) (ht' w)
    · intro w _
      obtain ⟨P,hP,Q,hQ,hPQ⟩ := eventually_prod_iff.mp (ht w)
      exact ⟨{v | Q v}, mem_nhdsWithin_of_mem_nhds hQ,
        hP.mono fun _ hp _ hq => hPQ hp hq⟩
  filter_upwards [hu,hR.filter_mono hl] with t ht hrt w hw
  exact ht w (by simpa [mem_closedBall] using hrt w hw) hw

theorem AtCenter.cluster_roots (h : AtCenter F) (U : ℂ × ℂ → ℝ) {z : ℂ}
    {O : ℂ × ℂ → Prop}
    (hc : ∀ w, (affineFamily F U).p z w = 0 → ∀ᶠ x in 𝓝 (z,w), O x) :
    ∀ᶠ t in 𝓝 z, ∀ w, (affineFamily F U).p t w = 0 → O (t,w) := by
  refine h.cluster_roots_filter U le_rfl ?_
  intro w hw
  rw [← nhds_prod_eq]
  exact (hc w hw).mono fun _ hO _ => hO

/-- Any open cover of the limiting divisor captures the full divisor of
all sufficiently close affine fibers. No bound on the separation or
multiplicity of the limiting contacts is required. -/
theorem AtCenter.cover_roots (h : AtCenter F) (U : ℂ × ℂ → ℝ) {z : ℂ}
    {O : Set (ℂ × ℂ)} (ho : IsOpen O)
    (hc : ∀ w, (affineFamily F U).p z w = 0 → (z,w) ∈ O) :
    ∀ᶠ t in 𝓝 z, ∀ w, (affineFamily F U).p t w = 0 → (t,w) ∈ O :=
  h.cluster_roots U (O := fun x => x ∈ O) (fun w hw => ho.mem_nhds (hc w hw))

end Levi.ConePencil
