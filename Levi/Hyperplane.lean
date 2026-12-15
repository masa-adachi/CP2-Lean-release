import Levi.Projective
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact sets carrying holomorphic discs in the projective plane

A nonempty compact set containing a nonconstant germ of a holomorphic
disc through each of its points meets every positive-degree projective
hypersurface. We use only local lifts of the discs. In particular, no global
lift of the compact set, foliation extension, or smooth boundary is assumed.
-/

noncomputable section
open Filter Set
open scoped Topology ComplexConjugate

namespace Levi.CP2

/-- The germ through each point can be lifted using nonzero homogeneous
coordinates and is nonconstant after projectivization. -/
def HasDiscs (K : Set P) : Prop :=
  ∀ p ∈ K, ∃ (v : ℂ → Vec) (h : v 0 ≠ 0), mk (v 0) h = p ∧ AnalyticAt ℂ v 0 ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : v z ≠ 0, mk (v z) hz ∈ K) ∧
    ¬ (∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : v z ≠ 0, mk (v z) hz = p)

private def supportForm (x y : Vec) : ℂ := ∑ i, conj (x i) * y i

private theorem support_identity (x y : Vec) :
    weight (y - x) = weight y + weight x - 2 * (supportForm x y).re := by
  simp only [supportForm, weight, Pi.sub_apply, Complex.re_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem weight_nn (x : Vec) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem wt_zero {x : Vec} (h : weight x = 0) : x = 0 := by
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun i => ‖x i‖ ^ 2) (fun _ _ => sq_nonneg _)).mp h
  funext i
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h' i (Finset.mem_univ i)))

/-- Strict maximum principle for the Euclidean squared length of a
holomorphic vector. We use a supporting functional and the scalar maximum
principle, since the norm on `Vec` itself is the sup norm. -/
theorem constant_of_weight_max {u : ℂ → Vec}
    (hol : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ u z)
    (hm : ∀ᶠ z in 𝓝 (0 : ℂ), weight (u z) ≤ weight (u 0)) :
    ∀ᶠ z in 𝓝 (0 : ℂ), u z = u 0 := by
  let g := fun z => Complex.exp (supportForm (u 0) (u z))
  have h0 : (supportForm (u 0) (u 0)).re = weight (u 0) := by
    have h := support_identity (u 0) (u 0)
    rw [sub_self, show weight 0 = 0 by simp [weight]] at h
    linarith
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ g z := by
    filter_upwards [hol] with z hz
    apply DifferentiableAt.cexp
    exact DifferentiableAt.sum (fun i _ =>
      (differentiableAt_const _).mul (differentiableAt_pi.mp hz i))
  have hmax : IsLocalMax (norm ∘ g) 0 := by
    show ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ ‖g 0‖
    filter_upwards [hm] with z hz
    simp only [g, Complex.norm_exp, Real.exp_le_exp, h0]
    linarith [weight_nn (u z - u 0), support_identity (u 0) (u z)]
  filter_upwards [hm, Complex.eventually_eq_of_isLocalMax_norm hd hmax] with z hz he
  have he' := congrArg norm he
  simp only [g, Complex.norm_exp, Real.exp_injective.eq_iff, h0] at he'
  apply sub_eq_zero.mp
  apply wt_zero
  linarith [weight_nn (u z - u 0), support_identity (u 0) (u z)]

/-- `gauge` is invariant under changing homogeneous representatives. Its
value is a vector in the represented line, possibly the zero vector. -/
private def gauge (F : Vec → ℂ) (d : ℕ) (j : Fin 3) (v : Vec) : Vec :=
  (v j ^ d / F v) • v

private theorem gauge_eq {F : Vec → ℂ} {d : ℕ}
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v)
    (j : Fin 3) {v w : Vec} {hv : v ≠ 0} {hw : w ≠ 0}
    (he : mk v hv = mk w hw) : gauge F d j v = gauge F d j w := by
  obtain ⟨c, hc, rfl⟩ := (mk_eq_iff hv hw).mp he
  unfold gauge
  rw [hom, Pi.smul_apply, smul_eq_mul, mul_pow, smul_smul, div_mul_eq_mul_div,
    show c ^ d * v j ^ d * c = c ^ (d+1) * v j ^ d by rw [pow_succ]; ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private theorem mk_gauge {F : Vec → ℂ} {d : ℕ} {j : Fin 3} {v : Vec}
    (hv : v ≠ 0) (hn : gauge F d j v ≠ 0) : mk v hv = mk (gauge F d j v) hn := by
  refine (mk_eq_iff hv hn).mpr ⟨v j ^ d / F v, ?_, rfl⟩
  intro hz
  exact hn (by rw [gauge, hz, zero_smul])

/-- A compact set carrying discs meets every hypersurface cut out by a
homogeneous holomorphic function of positive degree. The proof takes a
maximum of `‖vⱼᵈ v / F(v)‖₂²` on the compact preimage in the unit sphere.
Choose `j` so that the maximum is strictly positive. -/
theorem HasDiscs.meets {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) {d : ℕ} (F : Vec → ℂ) (hol : Differentiable ℂ F)
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v) :
    ∃ v : Vec, ∃ hv : v ≠ 0, mk v hv ∈ K ∧ F v = 0 := by
  by_contra h
  have nz (v : Vec) (hv : v ≠ 0) (hK' : mk v hv ∈ K) : F v ≠ 0 :=
    fun e => h ⟨v, hv, hK', e⟩
  let T := unit ⁻¹' K
  have hcT : IsCompact T := (hc.isClosed.preimage continuous_unit).isCompact
  obtain ⟨p,hp⟩ := hne
  obtain ⟨w,rfl⟩ := unit_surjective p
  have hw : w ∈ T := hp
  have hw' := sphere_ne w.property
  obtain ⟨j,hj⟩ := nonzero_coord hw'
  let g := gauge F d j
  have hpos : 0 < weight (g w.val) :=
    weight_pos (smul_ne_zero (div_ne_zero (pow_ne_zero d hj) (nz _ hw' hp)) hw')
  have hg : ContinuousOn (fun x : Metric.sphere (0 : Vec) 1 => g x.val) T := by
    have hnum : Continuous (fun x : Metric.sphere (0 : Vec) 1 => x.val j ^ d) :=
      ((continuous_apply j).comp continuous_subtype_val).pow d
    exact (hnum.continuousOn.div (hol.continuous.comp continuous_subtype_val).continuousOn
      (fun x hx => nz x.val (sphere_ne x.property) hx)).smul continuous_subtype_val.continuousOn
  obtain ⟨x,hx,hmax⟩ := hcT.exists_isMaxOn ⟨w, hw⟩ (continuous_weight.comp_continuousOn hg)
  have hmax' (v : Vec) (hv : v ≠ 0) (hvK : mk v hv ∈ K) :
      weight (g v) ≤ weight (g x.val) := by
    obtain ⟨y,hy⟩ := unit_surjective (mk v hv)
    have hyT : y ∈ T := show unit y ∈ K by rw [hy]; exact hvK
    have hgy : g y.val = g v := gauge_eq hom j hy
    rw [← hgy]
    exact hmax hyT
  obtain ⟨v,hv,e,ha,hin,hnc⟩ := hK (unit x) hx
  have he : g (v 0) = g x.val := gauge_eq hom j e
  have hg0 : g (v 0) ≠ 0 := by
    rw [he]
    have hpx : 0 < weight (g x.val) := hpos.trans_le (hmax hw)
    intro hz
    simp [hz, weight] at hpx
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun t => g (v t)) z := by
    filter_upwards [ha.eventually_analyticAt, hin] with z hz hk
    obtain ⟨hz',hzK⟩ := hk
    have hvd := hz.differentiableAt
    exact (((differentiableAt_pi.mp hvd j).pow d).div ((hol _).comp z hvd)
      (nz _ hz' hzK)).smul hvd
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), weight (g (v z)) ≤ weight (g (v 0)) := by
    filter_upwards [hin] with z hk
    obtain ⟨hz,hzK⟩ := hk
    rw [he]
    exact hmax' _ hz hzK
  apply hnc
  filter_upwards [hin, constant_of_weight_max hd hm] with z hk heq
  obtain ⟨hz,_⟩ := hk
  have hgz : g (v z) ≠ 0 := heq ▸ hg0
  exact ⟨hz, (mk_gauge hz hgz).trans ((show mk (g (v z)) hgz = mk (g (v 0)) hg0 from
    Subtype.ext (congrArg proj heq)).trans ((mk_gauge hv hg0).symm.trans e))⟩

/-- In particular such a set cannot lie in any affine chart. -/
theorem HasDiscs.meets_line {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) (L : Vec →L[ℂ] ℂ) :
    ∃ v : Vec, ∃ hv : v ≠ 0, mk v hv ∈ K ∧ L v = 0 := by
  apply hK.meets hne hc (d := 0) L L.differentiable
  intro c v
  rw [L.map_smul, smul_eq_mul, pow_one]

end Levi.CP2
