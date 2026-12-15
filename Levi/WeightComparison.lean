import Levi.GlobalWeight

/-!
# Uniform comparison of the two weights in §§3–5

The elementary sum of squared densities can be used for the zeroth-order
energy even if the differential theory of the reference metric is not yet
available. The constants need not be independent of the foliation.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology Levi.FlowBox Levi.Transverse MeasureTheory Levi.Reference
open scoped Manifold ContDiff

variable {I : Type*} {B : Boxes P I} {K : Set P} {Δ : Operator}
    {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}

private theorem compact_ratio_bound {f g : P → ℝ}
    (hK : IsClosed K) (hc : ContinuousOn f Kᶜ) (hd : ContinuousOn g Kᶜ)
    (hp : ∀ y, 0 < g y)
    (hr : ∀ x ∈ K, ∃ a, Tendsto (fun y => f y / g y) (𝓝[Kᶜ] x) (𝓝 a)) :
    ∃ c > 0, ∀ y ∈ Kᶜ, f y ≤ c * g y := by
  classical
  have hb (x : P) : ∃ a : ℝ, ∀ᶠ y in 𝓝 x, y ∈ Kᶜ → f y / g y ≤ a := by
    by_cases hx : x ∈ K
    · obtain ⟨a,ha⟩ := hr x hx
      exact ⟨_,eventually_inf_principal.mp (ha.eventually (ge_mem_nhds (lt_add_one a)))⟩
    · have ht := (hc.div hd (fun y _ => (hp y).ne')).continuousAt (hK.isOpen_compl.mem_nhds hx)
      exact ⟨_,(ht.eventually (ge_mem_nhds (lt_add_one _))).mono (fun _ h _ => h)⟩
  choose a ha using hb
  choose U hU ho hx using fun x => eventually_nhds_iff.mp (ha x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,hx x⟩)
  obtain ⟨c,hc'⟩ := (s.finite_toSet.image a).bddAbove
  refine ⟨max 1 c,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro y hy
  obtain ⟨x,hxs,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  apply (div_le_iff₀ (hp y)).mp
  exact (hU x y hxy hy).trans ((hc' (mem_image_of_mem _ hxs)).trans (le_max_right _ _))

namespace Background
variable (D : Background B Δ)

theorem continuous_offset (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    ContinuousOn (D.offset K j χ) Kᶜ := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  unfold offset BoxPartition.average ContinuousAt
  apply tendsto_finset_sum (f := fun l y => χ l y • frameLog B K D.b (j l) y) (a := fun l => χ l x • frameLog B K D.b (j l) x) Finset.univ
  intro l _
  by_cases hs : x ∈ tsupport (χ l)
  · have hi := A.sub l hs
    have ht := (boxDensity_continuousAt hk hi hx).log (boxDensity_pos hk hi hx).ne'
    exact (A.smooth l x).continuousAt.smul (ht.sub (D.smooth_b _ _ hi).continuousAt)
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hs] with y hy
    simp [hy]

/-- Both comparison constants hold on the entire open complement. -/
theorem uniform_comparison (hk : B.atlas.Witness K) (A : BoxPartition B K j χ) :
    let m₂ := fun y => 1 + D.E (D.offset K j χ) y
    ∃ C > 0, ∀ y ∈ Kᶜ, envelope B K j χ y ≤ C * m₂ y ∧ m₂ y ≤ C * envelope B K j χ y := by
  let m₂ := fun y => 1 + D.E (D.offset K j χ) y
  have hp (y : P) : 0 < m₂ y :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (D.nonneg y) (Real.exp_pos _).le)
  have hW (y : P) := zero_lt_one.trans_le (A.envelope_ge_one y)
  have hm : ContinuousOn m₂ Kᶜ := continuousOn_const.add
    (D.cont_mass.continuousOn.mul ((continuousOn_const.mul (D.continuous_offset hk A)).rexp))
  have hr (x : P) (hx : x ∈ K) :
      ∃ a > 0, Tendsto (fun y => envelope B K j χ y / m₂ y) (𝓝[Kᶜ] x) (𝓝 a) := by
    obtain ⟨i,hi⟩ := hk.regular hx
    obtain ⟨a,ha,ht⟩ := A.envelope_ratio hk hx hi
    have he := D.length_ratio hk A hx hi
    have hd := D.pos i x hi
    have hρ : Tendsto (boxDensity B K i) (𝓝[Kᶜ] x) atTop := offTrace_density_top hk hx hi
    have hz := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hρ).inv_tendsto_atTop
    have h₀ : Tendsto (fun y => m₂ y / boxDensity B K i y ^ 2) (𝓝[Kᶜ] x) (𝓝 (D.a i x)) := by
      simpa only [m₂,add_div,one_div,Pi.inv_apply,Function.comp_apply,zero_add] using hz.add he
    refine ⟨a / D.a i x,div_pos ha hd,(ht.div h₀ hd.ne').congr' ?_⟩
    filter_upwards [hρ.eventually (eventually_gt_atTop 0)] with y hy
    exact div_div_div_cancel_right₀ (pow_ne_zero 2 hy.ne') _ _
  obtain ⟨a,ha,hu⟩ := compact_ratio_bound hk.compact.isClosed (A.envelope_continuous hk) hm hp
    (fun x hx => ⟨_,(hr x hx).choose_spec.2⟩)
  obtain ⟨b,_,hv⟩ := compact_ratio_bound hk.compact.isClosed hm (A.envelope_continuous hk) hW
    (by
      intro x hx
      obtain ⟨c,hc,ht⟩ := hr x hx
      exact ⟨c⁻¹,by simpa only [Pi.inv_apply,inv_div] using ht.inv₀ hc.ne'⟩)
  exact ⟨max a b,ha.trans_le (le_max_left _ _),fun y hy =>
    ⟨(hu y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hp y).le),
     (hv y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hW y).le)⟩⟩

end Background
end Levi.CP2
