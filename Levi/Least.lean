import Levi.Retain
import Levi.EntirePolynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-!
# A least-degree equation of a minimal set is irreducible

First, scaling the variables by an indeterminate turns a homogeneous
polynomial into a monomial. Additivity of both the highest and the lowest
degrees shows that its factors inherit homogeneity.

Second, a homogeneous equation holding on a relatively open patch of a
minimal set holds everywhere on it. This follows from the one-variable
identity theorem on each plaque, openness of the transverse projections
and minimality. Thus one factor of a vanishing product already vanishes.
-/

noncomputable section
namespace Levi.CP2
open Filter Set Topology
open Levi.FlowBox
open MvPolynomial

namespace Least

abbrev R := MvPolynomial (Fin 3) ℂ

/-- Scale all coordinates by the polynomial indeterminate. -/
def scale : R →+* Polynomial R :=
  eval₂Hom (Polynomial.C.comp C) (fun i => Polynomial.C (X i) * Polynomial.X)

theorem ev_scale (p : R) (c : ℂ) (v : Vec) :
    eval v (Polynomial.eval (C c) (scale p)) = eval (c • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scale]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, map_add, hp, hq, map_add]
  | mul_X p i =>
    rename_i hp
    rw [map_mul, Polynomial.eval_mul, map_mul, hp, map_mul]
    simp only [scale, eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem scale_ne {p : R} (hp : p ≠ 0) : scale p ≠ 0 := by
  intro he
  apply hp
  apply MvPolynomial.funext
  intro v
  have h := ev_scale p 1 v
  simpa [he] using h.symm

theorem scale_monomial {p : R} {n : ℕ}
    (hom : ∀ (c : ℂ) v, eval (c • v) p = c ^ n * eval v p) :
    scale p = Polynomial.C p * Polynomial.X ^ n := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (infinite_range_of_injective (C_injective (Fin 3) ℂ)).mono ?_
  rintro _ ⟨c,rfl⟩
  apply MvPolynomial.funext
  intro v
  rw [ev_scale, hom]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, eval_C, map_pow, mul_comm]

theorem homogeneous_of_width_zero {p : R}
    (hw : (scale p).natTrailingDegree = (scale p).natDegree) (c : ℂ) (v : Vec) :
    eval (c • v) p = c ^ (scale p).natDegree * eval v p := by
  have he : scale p = Polynomial.monomial (scale p).natDegree (scale p).leadingCoeff := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · rw [← h]; rfl
    · rcases lt_or_gt_of_ne h with h'|h'
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt h'
      · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by rwa [hw])
  rw [← Polynomial.C_mul_X_pow_eq_monomial] at he
  have h (a : ℂ) : eval (a • v) p = a ^ (scale p).natDegree * eval v (scale p).leadingCoeff := by
    rw [← ev_scale]
    conv_lhs => rw [he]
    simp [mul_comm]
  have h1 : eval v p = eval v (scale p).leadingCoeff := by simpa using h 1
  rw [h, h1]

/-- Each factor has one scaling degree and the degrees add. -/
theorem homogeneous_factors {a b : R} {n : ℕ} (hn : a * b ≠ 0)
    (hom : ∀ (c : ℂ) v, eval (c • v) (a*b) = c ^ n * eval v (a*b)) :
    ∃ r s : ℕ, r + s = n ∧
      (∀ (c : ℂ) v, eval (c • v) a = c ^ r * eval v a) ∧
      (∀ (c : ℂ) v, eval (c • v) b = c ^ s * eval v b) := by
  have ha := scale_ne (left_ne_zero_of_mul hn)
  have hb := scale_ne (right_ne_zero_of_mul hn)
  have h := scale_monomial hom
  rw [map_mul] at h
  have hd := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul ha hb, Polynomial.natDegree_C_mul_X_pow _ _ hn] at hd
  have ht := congrArg Polynomial.natTrailingDegree h
  rw [Polynomial.natTrailingDegree_mul ha hb, Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.natTrailingDegree_monomial hn] at ht
  have h1 := (scale a).natTrailingDegree_le_natDegree
  have h2 := (scale b).natTrailingDegree_le_natDegree
  exact ⟨_, _, hd, homogeneous_of_width_zero (by omega), homogeneous_of_width_zero (by omega)⟩

theorem unit_of_degree_zero {a : R} (ha : a ≠ 0)
    (hom : ∀ (c : ℂ) v, eval (c • v) a = c ^ (0 : ℕ) * eval v a) : IsUnit a := by
  have he : a = C (eval (0 : Vec) a) := by
    apply MvPolynomial.funext
    intro v
    simpa using (hom 0 v).symm
  have hn : eval (0 : Vec) a ≠ 0 := by
    intro hz
    apply ha
    rw [he, hz, map_zero]
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map C

/-- A closed projective level set, described using the unit sphere. -/
def locus (a : R) : Set P :=
  unit '' {v : Metric.sphere (0 : Vec) 1 | eval v.val a = 0}

theorem closed_locus (a : R) : IsClosed (locus a) := by
  have h : Continuous (fun v : Vec => eval v a) :=
    continuous_iff_continuousAt.mpr fun v => (EntirePolynomial.eval_analyticAt a v).continuousAt
  exact ((isClosed_eq (h.comp continuous_subtype_val) continuous_const).isCompact.image
    continuous_unit).isClosed

theorem mk_locus {a : R} {n : ℕ}
    (hom : ∀ (c : ℂ) v, eval (c • v) a = c ^ n * eval v a)
    {v : Vec} (hv : v ≠ 0) : mk v hv ∈ locus a ↔ eval v a = 0 := by
  constructor
  · rintro ⟨w,hw,e⟩
    obtain ⟨c,_,he⟩ := (mk_eq_iff (sphere_ne w.property) hv).mp e
    rw [he, hom, show eval w.val a = 0 from hw, mul_zero]
  · intro he
    obtain ⟨w,e⟩ := unit_surjective (mk v hv)
    obtain ⟨c,_,he'⟩ := (mk_eq_iff hv (sphere_ne w.property)).mp e.symm
    refine ⟨w,show eval w.val a = 0 from ?_,e⟩
    rw [he', hom, he, mul_zero]

variable {I : Type*} {B : Boxes P I} {K : Set P}

/-- A nonempty open piece of a plaque inside a hypersurface forces the
entire plaque into it. Local holomorphic lifts suffice for the identity
theorem, independently of their transition factors. -/
theorem plaque_in_locus (h : LiftedBoxes B) {a : R} {n : ℕ}
    (hom : ∀ (c : ℂ) v, eval (c • v) a = c ^ n * eval v a)
    {i : I} {p q : P} (hp : p ∈ (B.e i).source) (hq : q ∈ (B.e i).source)
    (he : B.t i p = B.t i q)
    (loc : ∀ᶠ y in 𝓝 p, y ∈ (B.e i).source → B.t i y = B.t i p → y ∈ locus a) :
    q ∈ locus a := by
  let D := Metric.ball (0 : ℂ) 1
  let j : ℂ → ℂ × ℂ := fun t => (t,B.t i p)
  let f : ℂ → P := (B.e i).symm ∘ j
  let U := {t | ∀ᶠ z in 𝓝 t, f z ∈ locus a}
  have hj (t : ℂ) : AnalyticAt ℂ j t := analyticAt_id.prod analyticAt_const
  have hp' := (B.e i).map_source hp
  have hq' := (B.e i).map_source hq
  rw [B.target] at hp' hq'
  have ht (t : ℂ) (hd : t ∈ D) : j t ∈ (B.e i).target := by
    rw [B.target]
    exact ⟨hd,hp'.2⟩
  have h0 : f (B.e i p).1 = p := (B.e i).left_inv hp
  have h1 : f (B.e i q).1 = q := by
    change (B.e i).symm ((B.e i q).1,B.t i p) = q
    rw [he]
    exact (B.e i).left_inv hq
  have hu : (B.e i p).1 ∈ U := by
    have hf : ContinuousAt f (B.e i p).1 :=
      ((B.e i).continuousAt_symm (ht _ hp'.1)).comp (hj _).continuousAt
    have htend : Tendsto f (𝓝 (B.e i p).1) (𝓝 p) := by simpa only [h0] using hf.tendsto
    filter_upwards [htend.eventually loc, Metric.isOpen_ball.eventually_mem hp'.1] with z hz hzd
    apply hz ((B.e i).map_target (ht _ hzd))
    change (B.e i ((B.e i).symm (j z))).2 = B.t i p
    rw [(B.e i).right_inv (ht _ hzd)]
  have hsub : D ⊆ U := by
    apply (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      isOpen_setOf_eventually_nhds ⟨_,hp'.1,hu⟩
    rintro t ⟨htc,htd⟩
    obtain ⟨v,ha,hev⟩ := h i _ ((B.e i).map_target (ht t htd))
    rw [(B.e i).right_inv (ht t htd)] at ha hev
    have hv := (hj t).continuousAt.tendsto.eventually hev
    have hana : AnalyticAt ℂ (fun z => eval (v (j z)) a) t :=
      (EntirePolynomial.eval_analyticAt a (v (j t))).comp (f := v ∘ j) (ha.comp (hj t))
    rcases hana.eventually_eq_zero_or_eventually_ne_zero with hzero|hne
    · show ∀ᶠ z in 𝓝 t, f z ∈ locus a
      filter_upwards [hv,hzero] with z hz hez
      obtain ⟨hn,he'⟩ := hz
      exact (show mk (v (j z)) hn = f z from he') ▸ (mk_locus hom hn).mpr hez
    · classical
      by_contra htu
      obtain ⟨z,hzu,hz,hnz⟩ := ((mem_closure_iff_frequently.mp htc).and_eventually
        (hv.and (eventually_nhdsWithin_iff.mp hne))).exists
      obtain ⟨hn,he'⟩ := hz
      have hz' : f z ∈ locus a := (show ∀ᶠ u in 𝓝 z, f u ∈ locus a from hzu).self_of_nhds
      have hzt : z ≠ t := fun e => htu (e ▸ hzu)
      exact hnz hzt ((mk_locus hom hn).mp ((show mk (v (j z)) hn = f z from he').symm ▸ hz'))
  have hu' : ∀ᶠ z in 𝓝 (B.e i q).1, f z ∈ locus a := hsub hq'.1
  exact h1 ▸ hu'.self_of_nhds

/-- Relative interior propagates: a single patch in a minimal set suffices. -/
theorem locus_of_patch (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    {a : R} {n : ℕ} (hom : ∀ (c : ℂ) v, eval (c • v) a = c ^ n * eval v a)
    {p : P} (hp : p ∈ K) (hpatch : ∀ᶠ y in 𝓝 p, y ∈ K → y ∈ locus a) :
    K ⊆ locus a := by
  let U := {x | ∀ᶠ y in 𝓝 x, y ∈ K → y ∈ locus a}
  have hop : IsOpen U := isOpen_setOf_eventually_nhds
  have hs : B.atlas.Saturated U := by
    apply B.atlas.saturated_of_step
    rintro x y hx ⟨i,hxi,hyi,e⟩
    let V := B.atlas.coord i '' (B.atlas.U i ∩ U)
    have hv : IsOpen V := B.atlas.image_open i U hop
    have hy : B.atlas.U i ∩ B.atlas.coord i ⁻¹' V ∈ 𝓝 y :=
      (B.atlas.preimage_open i V hv).mem_nhds ⟨hyi,x,⟨hxi,hx⟩,e⟩
    show ∀ᶠ q in 𝓝 y, q ∈ K → q ∈ locus a
    filter_upwards [hy] with q hq hqK
    obtain ⟨hqi,w,⟨hwi,hw⟩,hew⟩ := hq
    have hwK := hK.saturated hqK (B.atlas.step_leaf ⟨i,hqi,hwi,hew.symm⟩)
    apply plaque_in_locus h hom hwi hqi hew
    filter_upwards [show ∀ᶠ t in 𝓝 w, t ∈ K → t ∈ locus a from hw] with t ht hti het
    exact ht (hK.saturated hwK (B.atlas.step_leaf ⟨i,hwi,hti,het.symm⟩))
  intro q hq
  have hqu : q ∈ U := by
    by_contra hn
    have hr : B.atlas.RegularCompact (K ∩ Uᶜ) :=
      ⟨⟨q,hq,hn⟩,hK.compact.inter_right hop.isClosed_compl,
      fun _ hx => hK.regular hx.1,
      fun _ _ hx hy => ⟨hK.saturated hx.1 hy,B.atlas.saturated_compl hs hx.2 hy⟩⟩
    exact (hK.minimal hr inter_subset_left hp).2 hpatch
  exact (show ∀ᶠ y in 𝓝 q, y ∈ K → y ∈ locus a from hqu).self_of_nhds hq

/-- A homogeneous product vanishing on the cone over a minimal set has a
factor vanishing on that entire cone. -/
theorem vanishing_factor (h : LiftedBoxes B) (hK : B.atlas.Exceptional K)
    {a b : R} {m n : ℕ}
    (ha : ∀ (c : ℂ) v, eval (c • v) a = c ^ m * eval v a)
    (hb : ∀ (c : ℂ) v, eval (c • v) b = c ^ n * eval v b)
    (hz : ∀ v ∈ cone K, eval v (a*b) = 0) :
    (∀ v ∈ cone K, eval v a = 0) ∨ (∀ v ∈ cone K, eval v b = 0) := by
  classical
  by_cases he : ∀ v ∈ cone K, eval v b = 0
  · exact Or.inr he
  left
  obtain ⟨v,hv⟩ := not_forall.mp he
  obtain ⟨⟨hn,hk⟩,hne⟩ := exists_prop.mp (not_forall.mp hv)
  have hopen : (locus b)ᶜ ∈ 𝓝 (mk v hn) :=
    (closed_locus b).isOpen_compl.mem_nhds (fun ht => hne ((mk_locus hb hn).mp ht))
  have hpatch : ∀ᶠ y in 𝓝 (mk v hn), y ∈ K → y ∈ locus a := by
    filter_upwards [hopen] with y hy hyK
    obtain ⟨u,hu,rfl⟩ := mk_surjective y
    apply (mk_locus ha hu).mpr
    have he' := hz u ⟨hu,hyK⟩
    rw [map_mul] at he'
    exact (mul_eq_zero.mp he').resolve_right (fun ht => hy ((mk_locus hb hu).mpr ht))
  rintro w ⟨hw,hwK⟩
  exact (mk_locus ha hw).mp (locus_of_patch h hK ha hk hpatch hwK)

end Least

/-- Every exceptional minimal set satisfying a nontrivial homogeneous
equation admits an irreducible polynomial equation of least degree, even
when one minimizes over all entire homogeneous functions. -/
theorem LiftedBoxes.least {I : Type*} {B : Boxes P I} {K : Set P}
    (h : LiftedBoxes B) (hK : B.atlas.Exceptional K) {d : ℕ}
    (g : Vec → ℂ) (hg : Differentiable ℂ g)
    (hom : ∀ (c : ℂ) v, g (c • v) = c ^ (d+1) * g v)
    (hn : ∃ v, g v ≠ 0) (hz : ∀ v ∈ cone K, g v = 0) :
    ∃ (q : ℕ) (G : MvPolynomial (Fin 3) ℂ), Irreducible G ∧
      (∀ (c : ℂ) v, eval (c • v) G = c ^ (q+1) * eval v G) ∧
      (∀ v ∈ cone K, eval v G = 0) ∧
      ∀ (n : ℕ) (f : Vec → ℂ), Differentiable ℂ f →
        (∀ (c : ℂ) v, f (c • v) = c ^ n * f v) →
        (∀ v ∈ cone K, f v = 0) → n < q+1 → ∀ v, f v = 0 := by
  classical
  let good := fun n : ℕ => ∃ f : Vec → ℂ, Differentiable ℂ f ∧
    (∀ (c : ℂ) v, f (c • v) = c ^ n * f v) ∧
    (∀ v ∈ cone K, f v = 0) ∧ ∃ v, f v ≠ 0
  have hex : ∃ n, good n := ⟨d+1,g,hg,hom,hz,hn⟩
  obtain ⟨f,hf,hdeg,hzero,w,hw⟩ := Nat.find_spec hex
  obtain ⟨p,hp⟩ := hK.nonempty
  obtain ⟨v,hv,rfl⟩ := mk_surjective p
  have hvf := hzero v ⟨hv,hp⟩
  have hdegpos : Nat.find hex ≠ 0 := by
    intro he
    apply hw
    have h1 := hdeg 0 w
    have h2 := hdeg 0 v
    simp only [he,pow_zero,one_mul,zero_smul,hvf] at h1 h2
    exact h1.symm.trans h2
  obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero hdegpos
  rw [hq] at hdeg
  have hmin (n : ℕ) (u : Vec → ℂ) (hu : Differentiable ℂ u)
      (e : ∀ (c : ℂ) t, u (c • t) = c ^ n * u t) (z : ∀ t ∈ cone K, u t = 0)
      (lt : n < q+1) (t : Vec) : u t = 0 := by
    by_contra hnt
    have hm := Nat.find_min' hex (m := n) ⟨u,hu,e,z,t,hnt⟩
    rw [hq] at hm
    exact Nat.not_le_of_lt lt hm
  obtain ⟨G,hG⟩ := EntirePolynomial.exists_eval f hf hdeg
  have H (c : ℂ) (x : Vec) : eval (c • x) G = c ^ (q+1) * eval x G := by
    rw [hG,hdeg,hG]
  have Z (x : Vec) (hx : x ∈ cone K) : eval x G = 0 := (hG x).trans (hzero x hx)
  have GN : G ≠ 0 := by
    intro he
    exact hw ((hG w).symm.trans (by rw [he,map_zero]))
  refine ⟨q,G,⟨?_,?_⟩,H,Z,hmin⟩
  · intro hu
    exact (hu.map (eval v)).ne_zero ((hG _).trans hvf)
  · intro a b e
    rw [e] at H Z GN
    obtain ⟨r,s,hrs,ha,hb⟩ := Least.homogeneous_factors GN H
    have nonzero (p : Least.R) (hne : p ≠ 0) : ∃ t : Vec, eval t p ≠ 0 := by
      by_contra hno
      apply hne
      apply MvPolynomial.funext
      intro t
      rw [map_zero]
      exact by_contra fun hnt => hno ⟨t,hnt⟩
    rcases Least.vanishing_factor h hK ha hb Z with za | zb
    · right
      have hs : s = 0 := by
        by_contra hns
        obtain ⟨t,ht⟩ := nonzero a (left_ne_zero_of_mul GN)
        exact ht (hmin r (fun x => eval x a)
          (fun x => (EntirePolynomial.eval_analyticAt a x).differentiableAt) ha za (by omega) t)
      exact Least.unit_of_degree_zero (right_ne_zero_of_mul GN) (hs ▸ hb)
    · left
      have hr : r = 0 := by
        by_contra hnr
        obtain ⟨t,ht⟩ := nonzero b (right_ne_zero_of_mul GN)
        exact ht (hmin s (fun x => eval x b)
          (fun x => (EntirePolynomial.eval_analyticAt b x).differentiableAt) hb zb (by omega) t)
      exact Least.unit_of_degree_zero (left_ne_zero_of_mul GN) (hr ▸ ha)

end Levi.CP2
