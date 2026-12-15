import Levi.Targets

/-!
# Regularity after reduction in §8

A reduced homogeneous form has isolated projective singularities. A local
holomorphic scalar factor cannot vanish, since the zeros of one function
in a complex bidisc have no isolated points. In affine charts, agreement
of the two kernel lines on a dense germ suffices to produce the scalar
factor. The local plaque condition then gives tangency on the cone.

The existence of a global reduced presentation agreeing with the local
foliation is an input. The meromorphic extension step is separate.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

/-- Slice by nearby complex lines, using the minimum modulus principle
on each disc via `zeros_persist`. -/
theorem scalar_zero_accumulates {g : ℂ × ℂ → ℂ} {q : ℂ × ℂ}
    (hd : ∀ᶠ w in 𝓝 q, DifferentiableAt ℂ g w) (hz : g q = 0) :
    ∃ᶠ w in 𝓝 q, w ≠ q ∧ g w = 0 := by
  intro hn
  let A := {w | ¬ (w ≠ q ∧ g w = 0)}
  have hA : A ∈ 𝓝 q := hn
  have he (w : ℂ × ℂ) (hw : w ∈ A) (h : g w = 0) : w = q :=
    by_contra fun hne => hw ⟨hne,h⟩
  have hp := zeros_persist hd hA hz (fun w hw _ => he w hw)
  obtain ⟨t,ht,z,hw,hz'⟩ := (eventually_mem_nhdsWithin.and
    (hp.filter_mono (nhdsWithin_le_nhds (s := ({q.2} : Set ℂ)ᶜ)))).exists
  exact ht (congrArg Prod.snd (he (z,t) hw hz'))

variable {d : ℕ} {I : Type*} {B : Boxes P I} {F : Form d}
    {K : Set P} {p : P} {i : Fin 3} {q : ℂ × ℂ}

/-- The two coefficients of the pullback of the homogeneous form by
the normalized affine representative. -/
def Form.affinePair (F : Form d) (i : Fin 3) (w : ℂ × ℂ) : ℂ × ℂ :=
  (F.A (rep i w) (i+1), F.A (rep i w) (i+2))

private theorem cyclic_three (f : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f, Fin.sum_univ_three]
  simp

theorem Form.affinePair_zero_iff :
    F.affinePair i q = 0 ↔ F.A (rep i q) = 0 := by
  constructor
  · intro h
    have h₁ : F.A (rep i q) (i+1) = 0 := congrArg Prod.fst h
    have h₂ : F.A (rep i q) (i+2) = 0 := congrArg Prod.snd h
    have h₀ := F.radial (rep i q)
    rw [cyclic_three _ i,rep_self,h₁,h₂,zero_mul,zero_mul,add_zero,add_zero,mul_one] at h₀
    funext j
    have h : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
    rcases h i j with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · intro h
    simp [Form.affinePair,h]

theorem Form.affinePair_diff (F : Form d) (i : Fin 3) :
    Differentiable ℂ (F.affinePair i) := by
  have h (j : Fin 3) : Differentiable ℂ (fun w => F.A (rep i w) j) :=
    fun w => (F.entire j _).comp w (rep_analytic i w).differentiableAt
  exact (h (i+1)).prodMk (h (i+2))

/-- Any holomorphic function whose local zeros are all singularities
of the reduced form must be a unit at the center. -/
theorem Presents.multiplier_ne (h : Presents F B) (hr : F.Reduced)
    {g : ℂ × ℂ → ℂ} (hd : ∀ᶠ w in 𝓝 q, DifferentiableAt ℂ g w)
    (hz : ∀ᶠ w in 𝓝 q, g w = 0 → F.affinePair i w = 0) : g q ≠ 0 := by
  intro hq
  have hf := ((h.finite_singular hr).image (chart i)).diff (t := {q})
  have hout : ((chart i '' B.atlas.singular) \ {q})ᶜ ∈ 𝓝 q :=
    hf.isClosed.isOpen_compl.mem_nhds (fun hw => hw.2 rfl)
  obtain ⟨w,⟨hne,he⟩,hz',ho⟩ :=
    ((scalar_zero_accumulates hd hq).and_eventually (hz.and (eventually_mem_set.mpr hout))).exists
  apply ho
  refine ⟨⟨(chart i).symm w,?_,(chart i).right_inv (mem_univ _)⟩,hne⟩
  intro hreg
  exact (h.regular (rep i w) (rep_ne i w)).mp hreg
    (Form.affinePair_zero_iff.mp (hz' he))

theorem Presents.regular_of_factor (h : Presents F B) (hr : F.Reduced)
    {g : ℂ × ℂ → ℂ} {G : ℂ × ℂ → ℂ × ℂ}
    (hd : ∀ᶠ w in 𝓝 q, DifferentiableAt ℂ g w) (hn : G q ≠ 0)
    (he : ∀ᶠ w in 𝓝 q, F.affinePair i w = g w • G w) :
    B.atlas.regular ((chart i).symm q) := by
  have hg : g q ≠ 0 := by
    apply h.multiplier_ne (i := i) hr hd
    filter_upwards [he] with w hw h0
    rw [hw,h0,zero_smul]
  apply (h.regular (rep i q) (rep_ne i q)).mpr
  rw [Ne,← Form.affinePair_zero_iff,he.self_of_nhds]
  exact smul_ne_zero hg hn

/-- Dense agreement of kernel lines of two holomorphic pairs of
coefficients gives an actual scalar factor when one pair has a unit
coefficient. The other pair may initially vanish. -/
theorem holomorphic_factor {A G : ℂ × ℂ → ℂ × ℂ}
    (ha : ∀ᶠ w in 𝓝 q, DifferentiableAt ℂ A w)
    (hg : ∀ᶠ w in 𝓝 q, DifferentiableAt ℂ G w)
    (hn : G q ≠ 0)
    (agree : ∀ᶠ w in 𝓝 q, w ∈ closure {v | (A v).1 * (G v).2 = (A v).2 * (G v).1}) :
    ∃ g : ℂ × ℂ → ℂ, (∀ᶠ w in 𝓝 q, DifferentiableAt ℂ g w) ∧
      ∀ᶠ w in 𝓝 q, A w = g w • G w := by
  have he : ∀ᶠ w in 𝓝 q, (A w).1 * (G w).2 = (A w).2 * (G w).1 := by
    filter_upwards [ha,hg,agree] with w hw hw' hd
    have hc := (hw.continuousAt.fst.mul hw'.continuousAt.snd).sub
      (hw.continuousAt.snd.mul hw'.continuousAt.fst)
    by_contra hne
    obtain ⟨u,hu,hu'⟩ := ((mem_closure_iff_frequently.mp hd).and_eventually
      (hc.eventually_ne (sub_ne_zero.mpr hne))).exists
    exact hu' (sub_eq_zero.mpr hu)
  by_cases h₁ : (G q).1 ≠ 0
  · have hu := hg.self_of_nhds.continuousAt.fst.eventually_ne h₁
    refine ⟨fun w => (A w).1 / (G w).1,?_,?_⟩
    · filter_upwards [ha,hg,hu] with w hw hw' hu'
      simpa only [div_eq_mul_inv] using hw.fst.mul (hw'.fst.inv hu')
    · filter_upwards [he,hu] with w hw hu'
      apply Prod.ext
      · exact (div_mul_cancel₀ _ hu').symm
      · change (A w).2 = (A w).1 / (G w).1 * (G w).2
        rw [div_mul_eq_mul_div,hw,mul_div_cancel_right₀ _ hu']
  · have h₂ : (G q).2 ≠ 0 := fun h => hn (Prod.ext (not_ne_iff.mp h₁) h)
    have hu := hg.self_of_nhds.continuousAt.snd.eventually_ne h₂
    refine ⟨fun w => (A w).2 / (G w).2,?_,?_⟩
    · filter_upwards [ha,hg,hu] with w hw hw' hu'
      simpa only [div_eq_mul_inv] using hw.snd.mul (hw'.snd.inv hu')
    · filter_upwards [he,hu] with w hw hu'
      apply Prod.ext
      · change (A w).1 = (A w).2 / (G w).2 * (G w).1
        rw [div_mul_eq_mul_div,← hw,mul_div_cancel_right₀ _ hu']
      · exact (div_mul_cancel₀ _ hu').symm

/-- In affine coordinates the radial coefficient drops out of the
pairing with the derivative of a normalized lift. -/
theorem Form.affinePair_eval (F : Form d) (i : Fin 3) {γ : ℂ → ℂ × ℂ}
    {z : ℂ} (hd : DifferentiableAt ℂ γ z) :
    (∑ j, F.A (rep i (γ z)) j * deriv (rep i ∘ γ) z j) =
      (F.affinePair i (γ z)).1 * deriv (fun w => (γ w).1) z +
      (F.affinePair i (γ z)).2 * deriv (fun w => (γ w).2) z := by
  have h := hasDerivAt_pi.mp
    (((rep_analytic i (γ z)).differentiableAt.comp z hd).hasDerivAt)
  have h₀ := h i
  have h₁ := h (i+1)
  have h₂ := h (i+2)
  simp only [Function.comp_apply,rep_self,rep_first,rep_second] at h₀ h₁ h₂
  have hz := h₀.unique (hasDerivAt_const z (1 : ℂ))
  rw [cyclic_three _ i,hz,mul_zero,zero_add,← h₁.deriv,← h₂.deriv]
  rfl

/-- Geometric data near one point of K after global meromorphic
extension. The local defining covector G is nonzero and annihilates
the central plaque. Only generic agreement with F is required. -/
structure LocalAgreement (F : Form d) (K : Set P) (p : P) where
  i : Fin 3
  src : p ∈ (chart i).source
  G : ℂ × ℂ → ℂ × ℂ
  hol : ∀ᶠ w in 𝓝 (chart i p), DifferentiableAt ℂ G w
  unit : G (chart i p) ≠ 0
  agree : ∀ᶠ w in 𝓝 (chart i p), w ∈ closure {v |
    (F.affinePair i v).1 * (G v).2 = (F.affinePair i v).2 * (G v).1}
  S : SmoothPatch K p
  tangent : ∀ᶠ z in 𝓝 (0 : ℂ), let γ := chart i ∘ S.slice
    (G (γ z)).1 * deriv (fun w => (γ w).1) z +
    (G (γ z)).2 * deriv (fun w => (γ w).2) z = 0

namespace LocalAgreement

/-- The slope version uses the covector dz₂ − r dz₁. On a dense germ
one only needs that the vector (1,r) is in the affine kernel. -/
def of_slope (S : SmoothPatch K p) (hi : p ∈ (chart i).source)
    {r : ℂ × ℂ → ℂ} (hr : ∀ᶠ w in 𝓝 (chart i p), DifferentiableAt ℂ r w)
    (he : ∀ᶠ w in 𝓝 (chart i p), w ∈ closure {v |
      (F.affinePair i v).1 + (F.affinePair i v).2 * r v = 0})
    (ht : ∀ᶠ z in 𝓝 (0 : ℂ), let γ := chart i ∘ S.slice
      deriv (fun w => (γ w).2) z = r (γ z) * deriv (fun w => (γ w).1) z) :
    LocalAgreement F K p where
  i := i
  src := hi
  G w := (-r w,1)
  hol := hr.mono fun _ hw => hw.neg.prodMk (differentiableAt_const _)
  unit := fun h => one_ne_zero (show (1 : ℂ) = 0 from congrArg Prod.snd h)
  agree := by
    filter_upwards [he] with w hw
    apply closure_mono _ hw
    intro v hv
    simp only [mem_setOf_eq,mul_one,mul_neg]
    exact eq_neg_of_add_eq_zero_left hv
  S := S
  tangent := by
    filter_upwards [ht] with z hz
    dsimp only at hz ⊢
    rw [one_mul,hz,neg_mul,neg_add_cancel]

variable (L : LocalAgreement F K p)

theorem factor : ∃ g : ℂ × ℂ → ℂ,
    (∀ᶠ w in 𝓝 (chart L.i p), DifferentiableAt ℂ g w) ∧
    ∀ᶠ w in 𝓝 (chart L.i p), F.affinePair L.i w = g w • L.G w :=
  holomorphic_factor (Eventually.of_forall (F.affinePair_diff L.i)) L.hol L.unit L.agree

/-- After reduction the multiplier is nowhere zero in a neighborhood,
including the center. -/
theorem unit_factor (h : Presents F B) (hr : F.Reduced) :
    ∃ g : ℂ × ℂ → ℂ, ∀ᶠ w in 𝓝 (chart L.i p),
      DifferentiableAt ℂ g w ∧ g w ≠ 0 ∧ F.affinePair L.i w = g w • L.G w := by
  obtain ⟨g,hd,he⟩ := L.factor
  have hg : g (chart L.i p) ≠ 0 := by
    apply h.multiplier_ne (i := L.i) hr hd
    filter_upwards [he] with w hw h0
    rw [hw,h0,zero_smul]
  exact ⟨g,hd.and ((hd.self_of_nhds.continuousAt.eventually_ne hg).and he)⟩

include L in
theorem regular (h : Presents F B) (hr : F.Reduced) : B.atlas.regular p := by
  obtain ⟨g,hd,he⟩ := L.factor
  have hr' := h.regular_of_factor hr hd L.unit he
  rwa [(chart L.i).left_inv L.src] at hr'

/-- Agreement along the central plaque already suffices for tangency.
This part does not use reducedness. -/
theorem lifted_tangent :
    ∃ v : ℂ → Vec, AnalyticAt ℂ v 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : v z ≠ 0, CP2.mk (v z) hz = L.S.slice z ∧
        (∑ j, F.A (v z) j * deriv v z j) = 0 := by
  let γ := chart L.i ∘ L.S.slice
  have ha : AnalyticAt ℂ γ 0 := L.S.slice_analytic L.i L.src
  have ht : Tendsto γ (𝓝 0) (𝓝 (chart L.i p)) := by
    simpa only [γ,Function.comp_apply,L.S.base] using ha.continuousAt.tendsto
  obtain ⟨g,_,he⟩ := L.factor
  have hs : ∀ᶠ z in 𝓝 (0 : ℂ), L.S.slice z ∈ (chart L.i).source :=
    L.S.slice_cont.self_of_nhds.preimage_mem_nhds
      ((chart L.i).open_source.mem_nhds (by rw [L.S.base]; exact L.src))
  refine ⟨rep L.i ∘ γ, (rep_analytic L.i _).comp ha, ?_⟩
  filter_upwards [hs,ha.eventually_analyticAt,ht.eventually he,L.tangent] with z hz ha' he' ht'
  refine ⟨rep_ne L.i _,(chart L.i).left_inv hz,?_⟩
  change ∑ j, F.A (rep L.i (γ z)) j * deriv (rep L.i ∘ γ) z j = 0
  rw [F.affinePair_eval L.i ha'.differentiableAt,he']
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc,← mul_add]
  exact mul_eq_zero_of_right _ ht'

end LocalAgreement

theorem Form.tangent_of_agreement (ha : ∀ p ∈ K, Nonempty (LocalAgreement F K p)) :
    F.Tangent K := by
  intro p hp
  obtain ⟨L⟩ := ha p hp
  exact ⟨L.S,L.lifted_tangent⟩

theorem Presents.regular_of_agreement (h : Presents F B) (hr : F.Reduced)
    (ha : ∀ p ∈ K, Nonempty (LocalAgreement F K p)) :
    ∀ v (hv : v ≠ 0), CP2.mk v hv ∈ K → F.A v ≠ 0 := by
  intro v hv hK
  obtain ⟨L⟩ := ha _ hK
  exact (h.regular v hv).mp (L.regular h hr)

/-- The last extension step of §8, after constructing a reduced global
presentation and the local defining covectors. -/
theorem Presents.extends_of_agreement {J : Type} {C : Boxes P J}
    (h : Presents F C) (hr : F.Reduced)
    (ha : ∀ p ∈ K, Nonempty (LocalAgreement F K p)) : Extends K :=
  ⟨d,J,F,C,hr,h,h.regular_of_agreement hr ha,Form.tangent_of_agreement ha⟩

end Levi.CP2
