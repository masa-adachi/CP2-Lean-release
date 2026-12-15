import Levi.Hyperplane

/-!
# Homogeneous sections on compact sets carrying holomorphic discs

Negative-degree sections vanish. A degree-zero section admits a nonempty
compact level set which retains all disc germs of the original compact set.
Applied to a ratio of two proportional triples, these statements force
the lower-degree numerator to vanish or, for equal degrees, yield constant
proportionality on such a level set.

All setwise holomorphicity hypotheses are differentiability within the
punctured cone. The argument never requires a global holomorphic extension
of a ratio or a preferred homogeneous representative.
-/

noncomputable section
open Filter Set
open scoped Topology
namespace Levi.CP2

/-- The inverse image in punctured affine space. -/
def cone (K : Set P) : Set Vec := {v | ∃ hv : v ≠ 0, mk v hv ∈ K}

theorem cone_smul {K : Set P} {v : Vec} (hv : v ∈ cone K)
    {c : ℂ} (hc : c ≠ 0) : c • v ∈ cone K := by
  obtain ⟨hn,hk⟩ := hv
  refine ⟨smul_ne_zero hc hn, ?_⟩
  rwa [← (mk_eq_iff hn (smul_ne_zero hc hn)).mpr ⟨c,hc,rfl⟩]

theorem cone_mono {S K : Set P} (h : S ⊆ K) : cone S ⊆ cone K := by
  rintro v ⟨hv, hs⟩
  exact ⟨hv,h hs⟩

/-- The germ of every lifted analytic disc in K centered in S lies in S. -/
def RetainsDiscs (K S : Set P) : Prop :=
  ∀ v : ℂ → Vec, v 0 ∈ cone S → AnalyticAt ℂ v 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) → ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone S

theorem HasDiscs.restrict {K S : Set P} (hK : HasDiscs K)
    (sub : S ⊆ K) (hr : RetainsDiscs K S) : HasDiscs S := by
  intro p hp
  obtain ⟨v,hv,e,ha,hin,hnc⟩ := hK p (sub hp)
  exact ⟨v,hv,e,ha,hr v ⟨hv,e.symm ▸ hp⟩ ha hin,hnc⟩

private theorem cone_max {K : Set P} (hne : K.Nonempty) (hc : IsCompact K)
    {u : Vec → ℝ} (hu : ContinuousOn u (cone K))
    (hom : ∀ v ∈ cone K, ∀ c : ℂ, c ≠ 0 → u (c • v) = u v) :
    ∃ x ∈ cone K, ∀ v ∈ cone K, u v ≤ u x := by
  let T := unit ⁻¹' K
  have hcT : IsCompact T := (hc.isClosed.preimage continuous_unit).isCompact
  obtain ⟨p,hp⟩ := hne
  obtain ⟨w,rfl⟩ := unit_surjective p
  have hcont := hu.comp' (s := T) continuous_subtype_val.continuousOn
    (fun x hx => ⟨sphere_ne x.property, hx⟩)
  obtain ⟨x,hx,hmax⟩ := hcT.exists_isMaxOn ⟨w,hp⟩ hcont
  refine ⟨x.val, ⟨sphere_ne x.property,hx⟩, ?_⟩
  rintro v ⟨hv,hvK⟩
  obtain ⟨y,hy⟩ := unit_surjective (mk v hv)
  have hyT : y ∈ T := show unit y ∈ K by rw [hy]; exact hvK
  obtain ⟨c,hc',he⟩ := (mk_eq_iff hv (sphere_ne y.property)).mp hy.symm
  rw [← hom v ⟨hv,hvK⟩ c hc', ← he]
  exact hmax hyT

private theorem disc_hol {K : Set P} {F : Vec → ℂ}
    (hol : DifferentiableOn ℂ F (cone K)) {v : ℂ → Vec} (ha : AnalyticAt ℂ v 0)
    (hin : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ cone K) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (F ∘ v) z := by
  filter_upwards [ha.eventually_analyticAt, hin, hin.eventually_nhds] with z hz hk hnear
  exact ((hol _ hk).comp z (s := v ⁻¹' cone K) hz.differentiableAt.differentiableWithinAt
    (fun _ hk' => hk')).differentiableAt hnear

/-- Every section of negative degree vanishes on a compact set carrying
discs. A nonzero value would produce an invariant holomorphic lift with
positive maximum squared length, hence a constant disc. -/
theorem HasDiscs.negative {K : Set P} (hK : HasDiscs K) (hc : IsCompact K)
    {d : ℕ} (F : Vec → ℂ) (hol : DifferentiableOn ℂ F (cone K))
    (hom : ∀ v ∈ cone K, ∀ c : ℂ, c ≠ 0 → c ^ (d+1) * F (c • v) = F v) :
    ∀ v ∈ cone K, F v = 0 := by
  rintro w ⟨hw,hwK⟩
  by_contra hn
  obtain ⟨j,hj⟩ := nonzero_coord hw
  let g : Vec → Vec := fun v => (v j ^ d * F v) • v
  have hpos : 0 < weight (g w) :=
    weight_pos (smul_ne_zero (mul_ne_zero (pow_ne_zero d hj) hn) hw)
  have hg : ContinuousOn g (cone K) :=
    (((continuous_apply j).pow d).continuousOn.mul hol.continuousOn).smul continuousOn_id
  have hginv (v : Vec) (hv : v ∈ cone K) (c : ℂ) (hnc : c ≠ 0) : g (c • v) = g v := by
    unfold g
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, smul_smul,
      show c ^ d * v j ^ d * F (c • v) * c = v j ^ d * (c ^ (d+1) * F (c • v)) by
        rw [pow_succ]; ring, hom v hv c hnc]
  obtain ⟨x,⟨hx,hxK⟩,hmax⟩ := cone_max ⟨_,hwK⟩ hc
    (continuous_weight.comp_continuousOn hg) (fun v hv c hc' => congrArg weight (hginv v hv c hc'))
  obtain ⟨v,hv,e,ha,hin,hnc⟩ := hK _ hxK
  obtain ⟨c,hc',he⟩ := (mk_eq_iff hv hx).mp e
  have h0 : g x = g (v 0) := by rw [he, hginv _ ⟨hv,e.symm ▸ hxK⟩ _ hc']
  have hgn : g (v 0) ≠ 0 := by
    rw [← h0]
    have hpx : 0 < weight (g x) := hpos.trans_le (hmax _ ⟨hw,hwK⟩)
    intro hz
    simp [hz,weight] at hpx
  have hd : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (g ∘ v) z := by
    filter_upwards [ha.eventually_analyticAt, disc_hol hol ha hin] with z hz hk
    have hvd := hz.differentiableAt
    exact (((differentiableAt_pi.mp hvd j).pow d).mul hk).smul hvd
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), weight (g (v z)) ≤ weight (g (v 0)) := by
    filter_upwards [hin] with z hk
    rw [← h0]
    exact hmax _ hk
  have heq (u : Vec) (hu : u ≠ 0) (ne : g u ≠ 0) : mk u hu = mk (g u) ne := by
    refine (mk_eq_iff hu ne).mpr ⟨u j ^ d * F u, ?_, rfl⟩
    intro hz
    exact ne (by simp [g,hz])
  apply hnc
  filter_upwards [hin, constant_of_weight_max hd hm] with z hk heq'
  obtain ⟨hz,_⟩ := hk
  change g (v z) = g (v 0) at heq'
  have hgz : g (v z) ≠ 0 := heq' ▸ hgn
  exact ⟨hz, (heq _ hz hgz).trans ((show mk (g (v z)) hgz = mk (g (v 0)) hgn from
    Subtype.ext (congrArg proj heq')).trans ((heq _ hv hgn).symm.trans e))⟩

/-- The whole maximal level of an invariant section retains all disc germs.
This also retains any immersion property of the discs. -/
theorem HasDiscs.level_strong {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) (F : Vec → ℂ) (hol : DifferentiableOn ℂ F (cone K))
    (hom : ∀ v ∈ cone K, ∀ c : ℂ, c ≠ 0 → F (c • v) = F v) :
    ∃ (S : Set P) (a : ℂ), S ⊆ K ∧ S.Nonempty ∧ IsCompact S ∧ HasDiscs S ∧
      (∀ v ∈ cone S, F v = a) ∧ RetainsDiscs K S := by
  obtain ⟨w,⟨hw,hwK⟩,hm⟩ := cone_max hne hc hol.continuousOn.norm
    (fun v hv c hc' => congrArg norm (hom v hv c hc'))
  let T := unit ⁻¹' K
  let U : Set (Metric.sphere (0 : Vec) 1) := T ∩ (fun x => F x.val) ⁻¹' {F w}
  let S := unit '' U
  have hcont := hol.continuousOn.comp' (s := T) continuous_subtype_val.continuousOn
    (fun x hx => ⟨sphere_ne x.property, hx⟩)
  have hU : IsClosed U := hcont.preimage_isClosed_of_isClosed
    (hc.isClosed.preimage continuous_unit) isClosed_singleton
  have sub : S ⊆ K := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.1
  have hiff (v : Vec) : v ∈ cone S ↔ v ∈ cone K ∧ F v = F w := by
    constructor
    · rintro ⟨hv,⟨x,hx,e⟩⟩
      have hvK : v ∈ cone K := ⟨hv,sub ⟨x,hx,e⟩⟩
      obtain ⟨c,hc',he⟩ := (mk_eq_iff hv (sphere_ne x.property)).mp e.symm
      exact ⟨hvK, (hom v hvK c hc').symm.trans (he ▸ (show F x.val = F w from hx.2))⟩
    · rintro ⟨⟨hv,hvK⟩,hF⟩
      obtain ⟨x,e⟩ := unit_surjective (mk v hv)
      obtain ⟨c,hc',he⟩ := (mk_eq_iff hv (sphere_ne x.property)).mp e.symm
      refine ⟨hv, x, ⟨show unit x ∈ K by rw [e]; exact hvK, ?_⟩, e⟩
      show F x.val = F w
      rw [he, hom _ ⟨hv,hvK⟩ _ hc', hF]
  have hr : RetainsDiscs K S := by
    intro v h0 ha hin
    have hv0 := ((hiff _).mp h0).2
    have hmax : IsLocalMax (norm ∘ (F ∘ v)) 0 := by
      show ∀ᶠ z in 𝓝 (0 : ℂ), ‖F (v z)‖ ≤ ‖F (v 0)‖
      filter_upwards [hin] with z hz
      rw [hv0]
      exact hm _ hz
    filter_upwards [hin,Complex.eventually_eq_of_isLocalMax_norm (disc_hol hol ha hin) hmax]
      with z hz he
    exact (hiff _).mpr ⟨hz, he.trans hv0⟩
  obtain ⟨_,hwS⟩ := (hiff w).mpr ⟨⟨hw,hwK⟩,rfl⟩
  exact ⟨S, F w, sub, ⟨_,hwS⟩, hU.isCompact.image continuous_unit, hK.restrict sub hr,
    fun v hv => ((hiff v).mp hv).2,hr⟩

theorem HasDiscs.level {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) (F : Vec → ℂ) (hol : DifferentiableOn ℂ F (cone K))
    (hom : ∀ v ∈ cone K, ∀ c : ℂ, c ≠ 0 → F (c • v) = F v) :
    ∃ (S : Set P) (a : ℂ), S ⊆ K ∧ S.Nonempty ∧ IsCompact S ∧ HasDiscs S ∧
      ∀ v ∈ cone S, F v = a := by
  obtain ⟨S,a,hs,hn,hc',hd,he,_⟩ := hK.level_strong hne hc F hol hom
  exact ⟨S,a,hs,hn,hc',hd,he⟩

/-- The scalar of proportionality has local holomorphic expressions.
The numerator may vanish. Only the denominator vector must be nonzero. -/
theorem proportional_ratio {K : Set P} {m n : ℕ} (A B : Vec → Vec)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hA : ∀ (c : ℂ) v, A (c • v) = c ^ m • A v)
    (hB : ∀ (c : ℂ) v, B (c • v) = c ^ n • B v)
    (rel : ∀ v ∈ cone K, B v ≠ 0 ∧ ∃ a : ℂ, A v = a • B v) :
    ∃ F : Vec → ℂ, DifferentiableOn ℂ F (cone K) ∧
      (∀ v ∈ cone K, A v = F v • B v) ∧
      ∀ v ∈ cone K, ∀ c : ℂ, c ≠ 0 → c ^ n * F (c • v) = c ^ m * F v := by
  classical
  let F : Vec → ℂ := fun v => if hv : v ∈ cone K then ((rel v hv).2).choose else 0
  have he (v : Vec) (hv : v ∈ cone K) : A v = F v • B v := by
    simp only [F,dif_pos hv]
    exact ((rel v hv).2).choose_spec
  refine ⟨F, ?_, he, ?_⟩
  · intro v hv
    obtain ⟨i,hi⟩ := nonzero_coord (rel v hv).1
    have hq (u : Vec) (hu : u ∈ cone K) (h : B u i ≠ 0) : F u = A u i / B u i := by
      rw [he u hu, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ h]
    have hd : DifferentiableAt ℂ (fun u => A u i / B u i) v := by
      simp only [div_eq_mul_inv]
      exact (differentiableAt_pi.mp (ha v) i).mul ((differentiableAt_pi.mp (hb v) i).inv hi)
    refine hd.differentiableWithinAt.congr_of_eventuallyEq ?_ (hq v hv hi)
    have hne := (differentiableAt_pi.mp (hb v) i).continuousAt.eventually_ne hi
    filter_upwards [eventually_mem_nhdsWithin, hne.filter_mono nhdsWithin_le_nhds] with u hu h
    exact hq u hu h
  · intro v hv c hc
    apply smul_left_injective ℂ (rel v hv).1
    change (c ^ n * F (c • v)) • B v = (c ^ m * F v) • B v
    rw [mul_comm (c ^ n), mul_smul, ← hB, ← he _ (cone_smul hv hc),
      hA, he v hv, mul_smul]

/-- A lower-degree triple proportional to a nowhere-zero higher-degree
triple must vanish on the entire compact set. -/
theorem HasDiscs.lower {K : Set P} (hK : HasDiscs K) (hc : IsCompact K)
    {m n : ℕ} (hlt : m < n) (A B : Vec → Vec)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hA : ∀ (c : ℂ) v, A (c • v) = c ^ m • A v)
    (hB : ∀ (c : ℂ) v, B (c • v) = c ^ n • B v)
    (rel : ∀ v ∈ cone K, B v ≠ 0 ∧ ∃ a : ℂ, A v = a • B v) :
    ∀ v ∈ cone K, A v = 0 := by
  obtain ⟨F,hol,he,hom⟩ := proportional_ratio A B ha hb hA hB rel
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_lt hlt
  have hn : ∀ v ∈ cone K, F v = 0 := by
    apply hK.negative hc (d := d) F hol
    intro v hv c hc'
    apply mul_left_cancel₀ (pow_ne_zero m hc')
    rw [← mul_assoc, ← pow_add, ← Nat.add_assoc]
    exact hom v hv c hc'
  intro v hv
  rw [he _ hv, hn _ hv, zero_smul]

/-- In equal degrees the two triples are proportional by a single constant
on a nonempty compact subset that retains all disc germs. -/
theorem HasDiscs.same_degree_strong {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) {n : ℕ} (A B : Vec → Vec)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hA : ∀ (c : ℂ) v, A (c • v) = c ^ n • A v)
    (hB : ∀ (c : ℂ) v, B (c • v) = c ^ n • B v)
    (rel : ∀ v ∈ cone K, B v ≠ 0 ∧ ∃ a : ℂ, A v = a • B v) :
    ∃ (S : Set P) (a : ℂ), S ⊆ K ∧ S.Nonempty ∧ IsCompact S ∧ HasDiscs S ∧
      (∀ v ∈ cone S, A v = a • B v) ∧ RetainsDiscs K S := by
  obtain ⟨F,hol,he,hom⟩ := proportional_ratio A B ha hb hA hB rel
  obtain ⟨S,a,hs,hn,hc',hd,hf,hr⟩ := hK.level_strong hne hc F hol
    (fun v hv c hc' => mul_left_cancel₀ (pow_ne_zero n hc') (hom v hv c hc'))
  refine ⟨S,a,hs,hn,hc',hd,?_,hr⟩
  intro v hv
  rw [he _ (cone_mono hs hv), hf v hv]

theorem HasDiscs.same_degree {K : Set P} (hK : HasDiscs K) (hne : K.Nonempty)
    (hc : IsCompact K) {n : ℕ} (A B : Vec → Vec)
    (ha : Differentiable ℂ A) (hb : Differentiable ℂ B)
    (hA : ∀ (c : ℂ) v, A (c • v) = c ^ n • A v)
    (hB : ∀ (c : ℂ) v, B (c • v) = c ^ n • B v)
    (rel : ∀ v ∈ cone K, B v ≠ 0 ∧ ∃ a : ℂ, A v = a • B v) :
    ∃ (S : Set P) (a : ℂ), S ⊆ K ∧ S.Nonempty ∧ IsCompact S ∧ HasDiscs S ∧
      ∀ v ∈ cone S, A v = a • B v := by
  obtain ⟨S,a,hs,hn,hc',hd,he,_⟩ := hK.same_degree_strong hne hc A B ha hb hA hB rel
  exact ⟨S,a,hs,hn,hc',hd,he⟩

end Levi.CP2
