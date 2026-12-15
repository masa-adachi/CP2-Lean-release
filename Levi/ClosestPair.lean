import Levi.Closest
import Levi.ProjectiveFoliation
import Levi.Ratio
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Two compact sets carrying holomorphic discs in the projective plane

The local lift through each point is first normalized in one nonzero
coordinate. Its first nonconstant Taylor term is therefore independent
of the radial vector. Two such pairs of vectors in ℂ³ span planes with
a common nonzero direction. Multiplying the lifts by scalar germs and
reparametrizing the discs realizes that direction at a common order,
even for ramified discs.
-/

noncomputable section
namespace Levi.CP2

open Set Filter Topology Module
open scoped ComplexConjugate

namespace ClosestPair

variable {K L : Set P} {x y : Vec}

/-- A nonzero term of the expansion in a fixed affine chart. -/
structure Lead (K : Set P) (x : Vec) where
  U : ℂ → Vec
  hol : AnalyticAt ℂ U 0
  nonzero : U 0 ≠ 0
  index : Fin 3
  pivot : x index ≠ 0
  fixed : U 0 index = 0
  n : ℕ
  pos : 0 < n
  inside : ∀ᶠ z in 𝓝 (0 : ℂ), x + z ^ n • U z ∈ cone K

theorem lead (hK : HasDiscs K) (hx : x ∈ cone K) : Nonempty (Lead K x) := by
  obtain ⟨hn,hp⟩ := hx
  obtain ⟨v,hv,he,ha,hin,hnc⟩ := hK _ hp
  obtain ⟨c,hc,hx⟩ := (mk_eq_iff hv hn).mp he
  obtain ⟨i,hi⟩ := nonzero_coord hv
  have hxi : x i ≠ 0 := by rw [hx,Pi.smul_apply,smul_eq_mul]; exact mul_ne_zero hc hi
  let f : ℂ → Vec := fun z => (x i / v z i) • v z
  have hf0 : f 0 = x := by
    dsimp [f]
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hi]
  have hc' : AnalyticAt ℂ (fun z => v z i) 0 :=
    ((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).analyticAt _).comp ha
  have hf : AnalyticAt ℂ f 0 := ((analyticAt_const.div hc' hi).smul ha)
  have hins : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ cone K ∧ f z i = x i := by
    filter_upwards [hin,hc'.continuousAt.eventually_ne hi] with z hz hzi
    refine ⟨cone_smul (show v z ∈ cone K from hz) (div_ne_zero hxi hzi), ?_⟩
    dsimp only [f]; rw [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hzi]
  have hnon : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), f z - x = 0 := by
    intro hg
    apply hnc
    filter_upwards [hin,hg,hc'.continuousAt.eventually_ne hi] with z hz hg' hzi
    exact ⟨hz.choose,(mk_eq_iff hz.choose hn).mpr
      ⟨x i / v z i,div_ne_zero hxi hzi,(sub_eq_zero.mp hg').symm⟩⟩
  obtain ⟨n,U,hU,hne,heq⟩ :=
    (hf.sub (analyticAt_const (v := x))).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnon
  simp only [Pi.sub_apply,sub_zero] at heq
  have hn' : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hne (by simpa [h,hf0] using heq.self_of_nhds.symm)
  have hzero : ∀ᶠ z in 𝓝[≠] (0 : ℂ), U z i = 0 := by
    filter_upwards [eventually_mem_nhdsWithin,heq.filter_mono nhdsWithin_le_nhds,
      hins.filter_mono nhdsWithin_le_nhds] with z hz hz' hzi
    have h := congrFun hz'.symm i
    rw [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,hzi.2,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)
  have hfixed : U 0 i = 0 := tendsto_nhds_unique
    ((((continuous_apply i).continuousAt.comp hU.continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds).congr' hzero) tendsto_const_nhds
  refine ⟨U,hU,hne,i,hxi,hfixed,n,hn',?_⟩
  filter_upwards [heq,hins] with z hz hz'
  rw [← hz,add_sub_cancel]
  exact hz'.1

theorem Lead.independent (A : Lead K x) {a b : ℂ} (h : a • x + b • A.U 0 = 0) :
    a = 0 ∧ b = 0 := by
  have he := congrFun h A.index
  rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,A.fixed,smul_zero,add_zero,Pi.zero_apply] at he
  have ha := (smul_eq_zero.mp he).resolve_right A.pivot
  rw [ha,zero_smul,zero_add] at h
  exact ⟨ha,(smul_eq_zero.mp h).resolve_right A.nonzero⟩

/-- The complex planes spanned by the radial and first nonradial terms
of the two lifts intersect in a nonzero complex vector. -/
theorem match_vectors (A : Lead K x) (B : Lead L y) :
    ∃ a b c d : ℂ, a • x + b • A.U 0 = c • y + d • B.U 0 ∧
      a • x + b • A.U 0 ≠ 0 := by
  let T : (Fin 4 → ℂ) →ₗ[ℂ] Vec :=
    { toFun := fun z => (z 0 • x + z 1 • A.U 0) - (z 2 • y + z 3 • B.U 0)
      map_add' := by intros; simp only [Pi.add_apply,add_smul]; abel
      map_smul' := by intros; simp only [Pi.smul_apply,smul_sub,smul_add,smul_smul,
        smul_eq_mul,RingHom.id_apply] }
  have dim : finrank ℂ Vec < finrank ℂ (Fin 4 → ℂ) := by
    simp only [Vec, finrank_pi, Fintype.card_fin]
    decide
  obtain ⟨z,hz,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T) dim)
  have e : z 0 • x + z 1 • A.U 0 = z 2 • y + z 3 • B.U 0 :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
  refine ⟨z 0,z 1,z 2,z 3,e,?_⟩
  intro h
  obtain ⟨h₀,h₁⟩ := A.independent h
  obtain ⟨h₂,h₃⟩ := B.independent (e.symm.trans h)
  apply hne
  funext i
  match i with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂
  | 3 => exact h₃

/-- Reparametrize by a monomial and adjust the radial coefficient.
There is no need to assume the coefficient b is nonzero. -/
theorem Lead.realize (A : Lead K x) {m : ℕ} (hm : 0 < m) (a b : ℂ) :
    ∃ f U : ℂ → Vec, AnalyticAt ℂ f 0 ∧ f 0 = x ∧
      ContinuousAt U 0 ∧ U 0 = a • x + b • A.U 0 ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), f z - f 0 = z ^ (m * A.n) • U z) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ cone K := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq b A.pos
  let u := fun z : ℂ => c * z ^ m
  let s := fun z : ℂ => 1 + z ^ (m * A.n) * a
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.mul (analyticAt_id.pow _)
  have hs : AnalyticAt ℂ s 0 :=
    analyticAt_const.add ((analyticAt_id.pow _).mul analyticAt_const)
  have hu0 : u 0 = 0 := by simp [u, zero_pow hm.ne']
  have hs0 : s 0 = 1 := by simp [s, zero_pow (Nat.mul_pos hm A.pos).ne']
  let f := fun z => s z • (x + u z ^ A.n • A.U (u z))
  let U := fun z => a • x + (s z * b) • A.U (u z)
  have hf0 : f 0 = x := by simp [f,hu0,hs0,zero_pow A.pos.ne']
  have hU : AnalyticAt ℂ (A.U ∘ u) 0 :=
    AnalyticAt.comp (f := u) (by rw [hu0]; exact A.hol) hu
  refine ⟨f,U,hs.smul (analyticAt_const.add ((hu.pow _).smul hU)), hf0,
    continuousAt_const.add ((hs.continuousAt.mul continuousAt_const).smul hU.continuousAt),
    by simp [U,hu0,hs0], ?_, ?_⟩
  · apply Eventually.of_forall
    intro z
    rw [hf0]
    have he : u z ^ A.n = b * z ^ (m * A.n) := by
      dsimp [u]
      rw [mul_pow,hc,pow_mul]
    dsimp only [f,U]
    rw [he, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      show s z * (b * z ^ (m * A.n)) = z ^ (m * A.n) * (s z * b) by ring]
    simp only [s, add_smul, one_smul]
    abel
  · have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
    filter_upwards [ht.eventually A.inside,hs.continuousAt.eventually_ne
      (ne_of_eq_of_ne hs0 one_ne_zero)] with z hz hz'
    exact cone_smul hz hz'


/-- All unit representatives, with the Euclidean length on ℂ³. -/
def sphere (K : Set P) := {v ∈ cone K | weight v = 1}

theorem sphere_compact (hc : IsCompact K) : IsCompact (sphere K) := by
  let T : Set Vec := {v | weight v = 1}
  have hT : IsClosed T := isClosed_eq continuous_weight continuous_const
  have hne (v : Vec) (hv : v ∈ T) : v ≠ 0 := by
    intro h
    change weight v = 1 at hv
    simp [h,weight] at hv
  have hS : sphere K = T ∩ point ⁻¹' K := by
    ext v
    constructor
    · rintro ⟨⟨hn,hk⟩,hw⟩
      exact ⟨hw,show point v ∈ K by rwa [point_eq hn]⟩
    · rintro ⟨h,hk⟩
      exact ⟨⟨hne v h,show mk v (hne v h) ∈ K by rwa [← point_eq (hne v h)]⟩,h⟩
  have cp : ContinuousOn point T :=
    fun v hv => (continuousAt_point (hne v hv)).continuousWithinAt
  have hs : IsClosed (sphere K) := by
    rw [hS]; exact cp.preimage_isClosed_of_isClosed hT hc.isClosed
  refine (isCompact_closedBall (0 : Vec) 1).of_isClosed_subset hs ?_
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  have hl : ‖v i‖ ^ 2 ≤ weight v :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [hv.2]

theorem normalize (hx : x ∈ cone K) :
    ∃ u ∈ sphere K, ∃ a : ℝ, 0 < a ∧ x = (a : ℂ) • u := by
  have hp := weight_pos hx.choose
  let a : ℝ := Real.sqrt (weight x)
  have ha : 0 < a := Real.sqrt_pos.mpr hp
  have hn : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  refine ⟨(a : ℂ)⁻¹ • x,⟨cone_smul hx (inv_ne_zero hn),?_⟩,a,ha,
    (smul_inv_smul₀ hn x).symm⟩
  rw [weight_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    inv_pow, show a ^ 2 = weight x from Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

theorem sphere_nonempty (hn : K.Nonempty) : (sphere K).Nonempty := by
  obtain ⟨v,hv⟩ := hn
  obtain ⟨x,hx,rfl⟩ := mk_surjective v
  obtain ⟨w,hw,_⟩ := normalize (show x ∈ cone K from ⟨hx,hv⟩)
  exact ⟨w,hw⟩

/-- Lift the maximum over unit representatives to a homogeneous
quadratic inequality on both punctured cones. -/
theorem maximum (nk : K.Nonempty) (nl : L.Nonempty) (ck : IsCompact K) (cl : IsCompact L) :
    ∃ x ∈ sphere K, ∃ y ∈ sphere L, ∀ u ∈ cone K, ∀ v ∈ cone L,
      (dot u v).re ≤ (dot x y).re / 2 * (weight u + weight v) := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hmax⟩ :=
    ((sphere_compact ck).prod (sphere_compact cl)).exists_isMaxOn
      ((sphere_nonempty nk).prod (sphere_nonempty nl))
      (Complex.continuous_re.comp continuous_dot).continuousOn
  have hm (a : Vec) (ha : a ∈ sphere K) (b : Vec) (hb : b ∈ sphere L) :
      (dot a b).re ≤ (dot x y).re := hmax (show (a,b) ∈ sphere K ×ˢ sphere L from ⟨ha,hb⟩)
  have hneg : (-1 : ℂ) • x ∈ sphere K := by
    refine ⟨cone_smul hx.1 (by norm_num),?_⟩
    rw [weight_smul, hx.2, norm_neg, norm_one, one_pow, one_mul]
  have hr : 0 ≤ (dot x y).re := by
    have h := hm _ hneg _ hy
    rw [dot_smul_left,neg_one_mul,Complex.neg_re] at h
    linarith
  refine ⟨x,hx,y,hy,?_⟩
  intro u hu v hv
  obtain ⟨a,ha,s,hs,rfl⟩ := normalize hu
  obtain ⟨b,hb,t,ht,rfl⟩ := normalize hv
  rw [weight_smul, weight_smul, ha.2, hb.2, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, dot_smul_left, dot_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (hm _ ha _ hb) (mul_pos hs ht).le,
    mul_nonneg hr (sq_nonneg (s - t))]

end ClosestPair
open ClosestPair

/-- Two nonempty compact subsets carrying nonconstant holomorphic disc
germs in the projective plane intersect. Immersions are not required. -/
theorem HasDiscs.intersects {K L : Set P} (hK : HasDiscs K) (hL : HasDiscs L)
    (nk : K.Nonempty) (nl : L.Nonempty) (ck : IsCompact K) (cl : IsCompact L) :
    (K ∩ L).Nonempty := by
  obtain ⟨x,hx,y,hy,hmax⟩ := maximum nk nl ck cl
  by_cases h : x = y
  · subst y
    exact ⟨mk x hx.1.choose,hx.1.choose_spec,hy.1.choose_spec⟩
  have hr : (dot x y).re < 1 := by
    have hp := weight_pos (sub_ne_zero.mpr h)
    rw [weight_sub, hx.2, hy.2] at hp
    linarith
  obtain ⟨A⟩ := lead hK hx.1
  obtain ⟨B⟩ := lead hL hy.1
  obtain ⟨a,b,c,d,he,hn⟩ := match_vectors A B
  obtain ⟨f,U,hf,hf0,hU,hU0,hfU,hfk⟩ := A.realize B.pos a b
  obtain ⟨g,V,hg,hg0,hV,hV0,hgV,hgl⟩ := B.realize A.pos c d
  rw [Nat.mul_comm A.n B.n] at hgV
  exact False.elim (no_matching_lead hf hg (by rw [hf0]; exact hx.2)
    (by rw [hg0]; exact hy.2) (by rw [hf0,hg0]) hr hU hV
    (by rw [hU0,hV0,he]) (by rwa [hU0]) hfU hgV
    ((hfk.and hgl).mono (fun z hz => hmax _ hz.1 _ hz.2)))

end Levi.CP2
