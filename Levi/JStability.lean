import Levi.JDirections
import Levi.JCritical
import Levi.JMinimizer
import Levi.SmoothRealize

/-!
# Exclusion persists for homogeneous forms close to Jouanolou

If invariant regular compacta existed for a sequence of nearby forms,
their upper limit would still carry the limiting directions at all
regular points. To prevent collision with a singularity, take local
minima of the squared affine field on the moving compacta, normalize
the nonzero velocities, and pass the critical-point identity to the
limit. At a Jouanolou singularity a suitable phase of the linearized
field is strictly dissipative, a contradiction.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Metric Levi.FlowBox

variable {d : ℕ} {F : ℕ → Form d} {e : ℕ → ℝ} {S : ℕ → Set Vec}

/-- Local compactness and strict contraction exclude a sequence of
constrained minima with nonzero field tending to an affine zero. -/
private theorem no_minima (hd : 2 ≤ d) (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ n, Near (F n) (e n)) (hs : ∀ n, Admissible (F n) (S n))
    {x : Vec} (hx : x 2 = 1) (hz : (form d).A x = 0)
    {y : ℕ → Vec} (hy : Tendsto y atTop (𝓝 x))
    (hm : ∀ n, y n ∈ S n ∧ y n 2 = 1 ∧ ∀ᶠ z in 𝓝 (y n), z ∈ S n → z 2 = 1 →
      pair (field (F n) (y n)) (field (F n) (y n)) ≤ pair (field (F n) z) (field (F n) z)) :
    False := by
  let u := fun n => unitField (F n) (y n)
  have hu (n : ℕ) : u n ∈ sphere (0 : Vec) 1 := by
    have hy' : y n ≠ 0 := nonzero_of_coord (i := 2) (by rw [(hm n).2.1]; exact one_ne_zero)
    have hg : field (F n) (y n) ≠ 0 :=
      fun h => (hs n).reg (hm n).1 hy' (field_zero (hm n).2.1 h)
    apply mem_sphere_zero_iff_norm.mpr
    unfold u unitField
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  obtain ⟨w,hw,φ,hφ,ht⟩ := (isCompact_sphere 0 1).tendsto_subseq hu
  have hw2 : w 2 = 0 := by
    apply tendsto_nhds_unique ((continuous_apply 2).continuousAt.tendsto.comp ht)
    have h2 : (fun n => (u (φ n)) 2) = fun _ => (0:ℂ) := by
      funext n
      simp [u,unitField,field]
    change Tendsto (fun n => (u (φ n)) 2) atTop (𝓝 (0:ℂ))
    rw [h2]
    exact tendsto_const_nhds
  obtain ⟨a,ha⟩ := linear_sink hd hx hz
  have hx' : ‖x‖ < 2 := by rw [singular_norm hx hz]; norm_num
  have hd' := (near_df he hn hx' hy).comp hφ.tendsto_atTop
  have hc : Continuous (fun z : (Vec →L[ℂ] Vec) × Vec => pair z.2 (z.1 (a • z.2))) :=
    pair_continuous.comp (continuous_snd.prodMk
      (continuous_fst.clm_apply (continuous_const.smul continuous_snd)))
  have hp := hc.continuousAt.tendsto.comp (hd'.prodMk_nhds ht)
  apply (ha w hw2 (sphere_ne hw)).ne
  refine tendsto_nhds_unique hp ?_
  apply (tendsto_const_nhds (x := (0:ℝ))).congr'
  exact Eventually.of_forall fun n => (critical_unit (hs (φ n)) (hm (φ n)).1
    (hm (φ n)).2.1 (hm (φ n)).2.2 a).symm

theorem upper_regular (hd : 2 ≤ d) (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ n, Near (F n) (e n)) (hs : ∀ n, Admissible (F n) (S n))
    {x : Vec} (hx : x ∈ upperLimit S) (hne : x ≠ 0) : (form d).A x ≠ 0 := by
  intro hz
  have hx2 : x 2 ≠ 0 := fun h => regular_infinity d hne h hz
  let z := (x 2)⁻¹ • x
  have hz2 : z 2 = 1 := inv_mul_cancel₀ hx2
  have hzero : (form d).A z = 0 := by
    funext i
    rw [show z = (x 2)⁻¹ • x from rfl,(form d).hom,hz,Pi.zero_apply,mul_zero]
  obtain ⟨φ,hφ,v,hm,hv⟩ := upper_scale hs hx (x 2)⁻¹
  obtain ⟨ψ,hψ,y,hy,hmin⟩ := affine_minima (F := F ∘ φ) (S := S ∘ φ)
    (he.comp hφ.tendsto_atTop) (fun n => hn (φ n)) (fun n => hs (φ n)) hz2 hzero hv hm
  exact no_minima hd (F := (F ∘ φ) ∘ ψ) (S := (S ∘ φ) ∘ ψ)
    ((he.comp hφ.tendsto_atTop).comp hψ.tendsto_atTop)
    (fun n => hn (φ (ψ n))) (fun n => hs (φ (ψ n))) hz2 hzero hy hmin

theorem upper_trapped (hd : 2 ≤ d) (he : Tendsto e atTop (𝓝 0))
    (hn : ∀ n, Near (F n) (e n)) (hs : ∀ n, Admissible (F n) (S n)) :
    Trapped d (upperLimit S) where
  closed := upper_closed S
  scale := fun hx => upper_scale hs hx
  regular := fun hx hne _ h => upper_regular hd he hn hs hx hne (zero_of_radial h)
  arc := fun hx hne a => limit_direction he hn hs hx hne
    (upper_regular hd he hn hs hx hne) (annihilates d _ a)

/-- The radius depends only on d, before choosing any compact set,
ambient foliation atlas, or smooth hypersurface. -/
theorem stable_exclusion (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ G : Form d, Near G ε →
      ∀ T : Set Vec, Admissible G T → ∀ v ∈ T, v = 0 := by
  by_contra! h
  let b := fun n : ℕ => (1:ℝ) / (n+1)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose G hG T hT v hv hne using fun n => h (b n) (by unfold b; positivity)
  obtain ⟨x,hx,hx'⟩ := upper_nontrivial hT (fun n => ⟨v n,hv n,hne n⟩)
  exact hx' ((upper_trapped hd hb hG hT).only_zero hd hx)

end Levi.CP2.Jouanolou
