import Levi.JUpperArc
import Levi.JNear
import Levi.JLimit

/-!
# Kernels converge at regular points

Choose a nonzero component of the limiting covector. Correct one
coordinate of the proposed velocity, to obtain an exactly tangent
vector for each nearby form. The correction tends to zero.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric

variable {d : ℕ} {F : ℕ → Form d} {e : ℕ → ℝ} {S : ℕ → Set Vec}

private theorem correct_kernel (A w : Vec) (hn : A ≠ 0) (hw : ∑ j, A j * w j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ B : Vec, ‖B-A‖ < ρ →
    ∃ b : Vec, (∑ j, B j * b j) = 0 ∧ ‖b-w‖ ≤ ε := by
  obtain ⟨i,hi⟩ := nonzero_coord hn
  let u : Vec := Pi.single i 1
  let g : Vec → ℂ := fun B => (∑ j, B j * w j) / B i
  have hg : ContinuousAt g A := by
    exact (continuous_finset_sum _ (fun j _ => (continuous_apply j).mul continuous_const)).continuousAt.div (continuous_apply i).continuousAt hi
  have h0 : g A = 0 := by simp [g,hw]
  have hm : ∀ᶠ B in 𝓝 A, ‖g B • u‖ < ε :=
    (hg.smul continuousAt_const).norm.tendsto.eventually
      (gt_mem_nhds (show ‖g A • u‖ < ε by simpa [h0]))
  have hn' : ∀ᶠ B in 𝓝 A, B i ≠ 0 := (continuous_apply i).continuousAt.eventually_ne hi
  obtain ⟨ρ,hρ,hs⟩ := Metric.eventually_nhds_iff.mp (hm.and hn')
  refine ⟨ρ,hρ,fun B hB => ?_⟩
  rw [← dist_eq_norm] at hB
  obtain ⟨h₁,h₂⟩ := hs hB
  refine ⟨w - g B • u,?_,by simpa using h₁.le⟩
  have hsingle : ∑ j, B j * (g B • u) j = ∑ j, if j = i then g B * B i else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases he : j = i
    · subst j; simp [u,mul_comm]
    · simp [u,he,Pi.single_apply]
  simp only [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,hsingle,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ h₂).symm

theorem nearby_arcs (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    (hs : ∀ n, Admissible (F n) (S n)) {x : Vec} (hx : ‖x‖ < 2) (hne : x ≠ 0)
    (hr : (form d).A x ≠ 0) {w : Vec} (hw : ∑ j, (form d).A x j * w j = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ y ∈ S n, ‖y-x‖ ≤ δ →
      ∃ u : ℂ → Vec, u 0 = y ∧ (∀ᶠ t in 𝓝 (0:ℂ), u t ∈ S n) ∧
        ∃ b : Vec, HasDerivAt u b 0 ∧ ‖b-w‖ ≤ ε := by
  obtain ⟨ρ,hρ,hb⟩ := correct_kernel _ _ hr hw hε
  have hcont := (form d).diff.continuous.continuousAt (x := x)
  have hmem := (hcont.tendsto.eventually (ball_mem_nhds _ (half_pos hρ))).and
    (((continuous_norm.tendsto x).eventually (gt_mem_nhds hx)).and
      (continuousAt_id.eventually_ne (show id x ≠ 0 from hne)))
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hmem
  refine ⟨δ,hδ,?_⟩
  filter_upwards [he.eventually_lt_const (half_pos hρ)] with n hsmall
  intro y hy hdist
  rw [← dist_eq_norm] at hdist
  obtain ⟨hy',hm,hy0⟩ := hsub (mem_closedBall.mpr hdist)
  have hclose : ‖(F n).A y - (form d).A x‖ < ρ := by
    rw [← dist_eq_norm]
    apply lt_of_le_of_lt (dist_triangle _ ((form d).A y) _)
    have hbound := ((hn n y hm.le).1).trans_lt hsmall
    rw [← dist_eq_norm] at hbound
    exact (add_lt_add hbound (mem_ball.mp hy')).trans_eq (add_halves ρ)
  obtain ⟨b,hb',hne'⟩ := hb _ hclose
  obtain ⟨u,h0,hd,ht⟩ := (hs n).arc hy hy0 b hb'
  exact ⟨u,h0,ht,b,hd,hne'⟩

/-- Remove the restriction on the norm by scaling the base point and the
target vector simultaneously. -/
theorem limit_direction (he : Tendsto e atTop (𝓝 0)) (hn : ∀ n, Near (F n) (e n))
    (hs : ∀ n, Admissible (F n) (S n)) {x : Vec} (hx : x ∈ upperLimit S)
    (hne : x ≠ 0) (hr : (form d).A x ≠ 0) {w : Vec} (hw : ∑ j, (form d).A x j * w j = 0) :
    ∃ u : ℂ → Vec, u 0 = x ∧ HasDerivAt u w 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ upperLimit S := by
  let c := (‖x‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hx' : ‖c • x‖ < 2 := by
    rw [norm_smul, show c = (‖x‖ : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    norm_num
  have hr' : (form d).A (c • x) ≠ 0 := by
    obtain ⟨i,hi⟩ := nonzero_coord hr
    apply nonzero_of_coord (i := i)
    rw [(form d).hom]
    exact mul_ne_zero (pow_ne_zero _ hc) hi
  have hw' : ∑ j, (form d).A (c • x) j * (c • w) j = 0 := by
    calc
      _ = (c^(d+1) * c) * ∑ j, (form d).A x j * w j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [(form d).hom,Pi.smul_apply,smul_eq_mul]
        ring
      _ = 0 := by rw [hw,mul_zero]
  have hne' := smul_ne_zero hc hne
  obtain ⟨f,h0,hf,hmem⟩ := upper_arc (upper_scale hs hx c) hne' (fun n => (hs n).closed)
    (nearby_arcs he hn hs hx' hne' hr' hw')
  refine ⟨fun z => c⁻¹ • f z,by simp only [h0,inv_smul_smul₀ hc],?_,
    hmem.mono fun _ h => upper_scale hs h _⟩
  simpa only [inv_smul_smul₀ hc] using hf.const_smul c⁻¹

end Levi.CP2.Jouanolou
