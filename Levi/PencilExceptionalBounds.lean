import Levi.PencilExceptional
import Levi.PencilInterior
import Levi.PencilSideBounds

/-!
# A punctured family estimate at an isolated limiting zero

Disk comparison gives upper bounds on a circle in the limiting
coordinate. A lower barrier and the interior gradient estimate then
bound the vertical differential. No boundary profile for the limiting
domain is needed.
-/

noncomputable section
namespace Levi.ConePencil.SolvedPencil
open Levi.CP2 Levi.Transverse Filter Topology Set Metric
open scoped ContDiff Classical

variable {H : ℂ × ℂ → ℝ} {A : ℂ × ℂ → ℂ} {x : ℂ}

namespace Exceptional

def Regular (H : ℂ × ℂ → ℝ) (A : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : Prop :=
  ContDiffAt ℝ ∞ (fun w => H (p.1,w)) p.2 ∧
  planarLap (fun w => H (p.1,w)) p.2 = 4 * ‖A p‖^2 * Real.exp (2 * H p)

private theorem away (ha : Continuous A) (hn : A (0,x) ≠ 0)
    (hs : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → Regular H A p) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → H p ≤ M := by
  let m := ‖A (0,x)‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hn)
  have hb : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), m < ‖A p‖ :=
    (ha.norm.tendsto _).eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hn)))
  rw [nhds_prod_eq] at hs hb
  obtain ⟨P,hP,Q,hQ,he⟩ := eventually_prod_iff.mp (hs.and hb)
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hQ
  have hc : ContinuousAt (diskUpper x r m) x := by
    unfold diskUpper
    exact continuousAt_const.sub ((continuousAt_const.sub
      ((continuousAt_id.sub continuousAt_const).norm.pow 2)).log (by simp [hr.ne']))
  refine ⟨diskUpper x r m x + 1,?_⟩
  have hM : ∀ᶠ v in 𝓝 x, diskUpper x r m v < diskUpper x r m x + 1 :=
    hc.eventually (gt_mem_nhds (lt_add_one _))
  have hball : ∀ᶠ v in 𝓝 x, v ∈ ball x r := ball_mem_nhds x hr
  rw [nhds_prod_eq]
  filter_upwards [hP.prod_mk (hball.and hM)] with p hp ht
  have hg (w : ℂ) (hw : w ∈ closedBall x r) := he hp.1 (hsub hw)
  exact (disk_upper_compare (c := x) (u := fun v => H (p.1,v)) (P := fun v => A (p.1,v))
    hr hm (fun w hw => (hg w (ball_subset_closedBall hw)).2.le)
      (fun w hw => ((hg w hw).1 ht).1)
      (fun w hw => ((hg w (ball_subset_closedBall hw)).1 ht).2) _ hp.2.1).trans hp.2.2.le

private theorem uniform_circle {K : Set ℂ} (hk : IsCompact K)
    (hb : ∀ x ∈ K, ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → H p ≤ M) :
    ∃ M : ℝ, ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 → ∀ x ∈ K, H (t,x) ≤ M := by
  refine hk.induction_on (p := fun V => ∃ M : ℝ, ∀ᶠ t in 𝓝 (0:ℂ),
    t ≠ 0 → ∀ x ∈ V, H (t,x) ≤ M) ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M,hm⟩
    exact ⟨M,hm.mono fun _ h ht x hx => h ht x (hst hx)⟩
  · rintro s t ⟨M,hm⟩ ⟨N,hn⟩
    refine ⟨max M N,?_⟩
    filter_upwards [hm,hn] with i hi hj ht
    rintro x (hx | hx)
    · exact (hi ht x hx).trans (le_max_left _ _)
    · exact (hj ht x hx).trans (le_max_right _ _)
  · intro x hx
    obtain ⟨M,h⟩ := hb x hx
    rw [nhds_prod_eq] at h
    obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp h
    exact ⟨{v | q v},mem_nhdsWithin_of_mem_nhds hq,M,
      hp.mono fun _ ht hn _ hw => he ht hw hn⟩

private theorem upper (ha : Continuous A) (hn : ∀ᶠ v in 𝓝[≠] x, A (0,v) ≠ 0)
    (hs : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → Regular H A p) :
    ∃ M : ℝ, ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → H p ≤ M := by
  have hi := eventually_nhdsWithin_iff.mp hn
  rw [nhds_prod_eq] at hs
  obtain ⟨P,hP,Q,hQ,he⟩ := eventually_prod_iff.mp hs
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (eventually_eventually_nhds.mpr hQ) hi)
  have hfree (w) (hw : w ∈ sphere x r) : A (0,w) ≠ 0 := by
    apply (hs (sphere_subset_closedBall hw)).2
    intro he
    change w = x at he
    have hd := mem_sphere.mp hw
    rw [he,dist_self] at hd
    exact hr.ne hd
  obtain ⟨M,hM⟩ := uniform_circle (H := H) (isCompact_sphere x r)
    (fun w hw => away ha (hfree w hw) (by
      rw [nhds_prod_eq]
      exact (hP.prod_mk (hs (sphere_subset_closedBall hw)).1).mono fun _ h => he h.1 h.2))
  refine ⟨M,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [(hM.and hP).prod_mk
    (eventually_mem_set.mpr (ball_mem_nhds x hr))] with p hp ht
  have hg (w : ℂ) (hw : w ∈ closedBall x r) := he hp.1.2 ((hs hw).1.self_of_nhds) ht
  refine maximum_from_circle (u := fun v => H (p.1,v)) (c := x) (r := r)
    (fun w hw => (hg w hw).1) ?_ (hp.1.1 ht) _ hp.2
  intro w hw
  rw [(hg w (ball_subset_closedBall hw)).2]
  positivity

/-- A punctured-base gradient bound in the moving bounded chart. -/
theorem gradient (ha : Continuous A) (hn : ∀ᶠ v in 𝓝[≠] x, A (0,v) ≠ 0)
    (hs : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → Regular H A p)
    {m : ℝ} (hm : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 → m ≤ H p) :
    ∃ K : ℝ, ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), p.1 ≠ 0 →
      DifferentiableAt ℝ (fun w => H (p.1,w)) p.2 ∧
        ‖fderiv ℝ (fun w => H (p.1,w)) p.2‖ ≤ K := by
  obtain ⟨U,hU⟩ := upper ha hn hs
  let B := ‖A (0,x)‖ + 1
  let L := 4 * B^2 * Real.exp (2 * U)
  let M := max (max (-m) U) L
  have hM : 0 ≤ M := le_trans (show 0 ≤ L by unfold L; positivity) (le_max_right _ _)
  have hb : ∀ᶠ p in 𝓝 ((0,x) : ℂ × ℂ), ‖A p‖ < B :=
    (ha.norm.tendsto _).eventually (gt_mem_nhds (lt_add_one _))
  have h := hs.and (hU.and (hm.and hb))
  rw [nhds_prod_eq] at h
  obtain ⟨P,hP,Q,hQ,he⟩ := eventually_prod_iff.mp h
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hQ
  obtain ⟨C,_,est⟩ := PlanarCompact.gradient (r/2) (half_pos hr)
  refine ⟨C*M,?_⟩
  rw [nhds_prod_eq]
  filter_upwards [hP.prod_mk (eventually_mem_set.mpr
    (ball_mem_nhds x (half_pos hr)))] with p hp ht
  have hs' : ball p.2 (r/2) ⊆ closedBall x r := fun w hw =>
    mem_closedBall.mpr ((dist_triangle w p.2 x).trans_lt
      ((add_lt_add (mem_ball.mp hw) (mem_ball.mp hp.2)).trans_eq (add_halves r))).le
  have hg (w : ℂ) (hw : w ∈ ball p.2 (r/2)) := he hp.1 (hsub (hs' hw))
  refine ⟨((hg _ (mem_ball_self (half_pos hr))).1 ht).1.differentiableAt (by simp),
    est _ _ _ hM ?_⟩
  intro w hw
  obtain ⟨hd,hu,hl,hb'⟩ := hg w hw
  refine ⟨(hd ht).1,abs_le.mpr ⟨?_,(hu ht).trans (le_trans (le_max_right _ _) (le_max_left _ _))⟩,?_⟩
  · exact (neg_le.mpr (le_trans (le_max_left _ _) (le_max_left _ _))).trans (hl ht)
  · rw [(hd ht).2,abs_of_nonneg (by positivity)]
    refine le_trans ?_ (le_max_right _ _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb'.le 2)
      (by norm_num)) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu ht) (by norm_num)))
        (by positivity) (by positivity)


private theorem norm_fiberU (H : ℂ × ℂ → ℝ) (p : ℂ × ℂ)
    (hd : DifferentiableAt ℝ (fun w => H (p.1,w)) p.2) :
    ‖fiberU H p.1 p.2‖ ≤ ‖fderiv ℝ (fun w => H (p.1,w)) p.2‖ := by
  unfold fiberU
  rw [← fiberGradient_eq hd,fiberGradient,norm_div]
  let D := fderiv ℝ (fun w => H (p.1,w)) p.2
  have h₁ := D.le_opNorm 1
  have h₂ := D.le_opNorm Complex.I
  simp only [norm_one,Complex.norm_I,mul_one] at h₁ h₂
  have h := norm_sub_le (D 1 : ℂ) (Complex.I * (D Complex.I : ℂ))
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real] at h
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (h.trans ((add_le_add h₁ h₂).trans_eq (mul_two _).symm))

/-- Transport an interior differential bound using a fixed change of
fiber coordinates and a fixed change of logarithmic frame. -/
theorem transfer {V : ℂ × ℂ → ℝ} {g : ℂ → ℂ} {f : ℂ → ℝ}
    (hg : ContDiffAt ℝ 1 g x) (hf : ContDiffAt ℝ 1 f x)
    (he : ∀ᶠ v in 𝓝 x, ∀ t : ℂ, t ≠ 0 → V (t,v) = H (t,g v) - f v)
    (hb : ∃ K : ℝ, ∀ᶠ p in 𝓝 ((0,g x) : ℂ × ℂ), p.1 ≠ 0 →
      DifferentiableAt ℝ (fun w => H (p.1,w)) p.2 ∧
        ‖fderiv ℝ (fun w => H (p.1,w)) p.2‖ ≤ K) : GradientBound V x := by
  obtain ⟨K,hK⟩ := hb
  let B := max K 0
  let G := ‖fderiv ℝ g x‖ + 1
  let D := ‖fderiv ℝ f x‖ + 1
  have hc : ContinuousAt (fun p : ℂ × ℂ => (p.1,g p.2)) (0,x) :=
    continuousAt_fst.prodMk (hg.continuousAt.comp (f := Prod.snd) continuousAt_snd)
  have h₁ : ∀ᶠ v in 𝓝 x, ‖fderiv ℝ g v‖ < G :=
    (hg.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have h₂ : ∀ᶠ v in 𝓝 x, ‖fderiv ℝ f v‖ < D :=
    (hf.fderiv_right (m := 0) (by simp)).continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hv := (eventually_eventually_nhds.mpr he).and ((hg.eventually (by simp)).and
    ((hf.eventually (by simp)).and (h₁.and h₂)))
  refine ⟨B * G + D,?_⟩
  filter_upwards [hc.tendsto.eventually hK,(continuous_snd.tendsto ((0,x) : ℂ × ℂ)).eventually hv]
    with p hp hv' ht
  obtain ⟨hd,hn⟩ := hp ht
  obtain ⟨he',hg',hf',h₁',h₂'⟩ := hv'
  have heq : (fun w => V (p.1,w)) =ᶠ[𝓝 p.2] fun w => H (p.1,g w) - f w :=
    he'.mono fun _ h => h _ ht
  have h := ((hd.hasFDerivAt.comp p.2 (hg'.differentiableAt le_rfl).hasFDerivAt).sub
    (hf'.differentiableAt le_rfl).hasFDerivAt).congr_of_eventuallyEq heq
  refine (norm_fiberU V p h.differentiableAt).trans ?_
  rw [h.fderiv]
  exact (norm_sub_le _ _).trans (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hn.trans (le_max_left _ _)) h₁'.le (norm_nonneg _) (le_max_right _ _))) h₂'.le)

end Exceptional

end Levi.ConePencil.SolvedPencil

namespace Levi.ConePencil
open Levi.CP2 Levi.FlowBox

/-- The missing member of the affine pencil also meets the hypersurface. -/
theorem GenericCenter.distinguished_meets {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}
    {ι : Type*} {B : Boxes P ι} (hc : GenericCenter F K v w u) (h : Presents F B)
    (hK : B.atlas.RegularCompact K) :
    ∃ z, point ![1,0,z] ∈ recenter K v w u := by
  obtain ⟨L,hL,hw,hv⟩ := equation_through_pair w v
  have hf : LineFrame L w v := by
    refine ⟨hL,hw,hv,linearIndependent_fin2.mpr ⟨hc.nonzero,?_⟩⟩
    intro b he
    change b • v = w at he
    have he' : centeredMap v w u ![0,0,b] = centeredMap v w u ![1,0,0] := by
      simp [centeredMap_apply,he]
    exact zero_ne_one (α := ℂ) (congrFun (hc.normalized.invertible.1 he') 0)
  obtain ⟨y,hy,hk,hl⟩ := (h.discs hK).meets_line hK.nonempty hK.compact L
  rw [← point_eq hy] at hk
  obtain ⟨a,b,he⟩ := hf.span hl
  have ha : a ≠ 0 := by
    intro he'
    rw [he',zero_smul,zero_add] at he
    have hb : b ≠ 0 := fun h₀ => hy (by rw [← he,h₀,zero_smul])
    exact hc.outside (by rwa [← he,point_smul hc.nonzero hb] at hk)
  refine ⟨b/a,(hc.normalized.mem_recenter (nonzero_of_coord (i := 0) one_ne_zero)).mpr ?_⟩
  have h₀ : y = a • centeredMap v w u ![1,0,b/a] := by
    rw [← he]
    simp [centeredMap_apply,smul_add,smul_smul,mul_div_cancel₀ _ ha]
  rw [h₀,point_smul (fun h₁ => hy (by rw [h₀,h₁,smul_zero])) ha] at hk
  exact hk

end Levi.ConePencil
