import Levi.Smooth
import Levi.PencilSurvivorCover

/-!
# Local side labels at a smooth hypersurface

A label is locally constant off the hypersurface and takes both values
arbitrarily close to each boundary point. On a neighborhood of any
point it is unique up to exchanging the labels. Indeed, in a flattening
chart the two open half-balls are connected.
-/

noncomputable section
namespace Levi.CP2.SideLabel
open Filter Topology Set Metric
open scoped Classical

variable {K : Set P} {x : P} {f g : P → Bool}

def Good (K : Set P) (f : P → Bool) (x : P) : Prop :=
  (x ∉ K → ContinuousAt f x) ∧ (x ∈ K → ∀ i, x ∈ closure {y | y ∉ K ∧ f y = i})

def domain (K : Set P) (f : P → Bool) := {x | ∀ᶠ y in 𝓝 x, Good K f y}

theorem opened (K : Set P) (f : P → Bool) : IsOpen (domain K f) :=
  isOpen_setOf_eventually_nhds

def toggle (b a : Bool) : Bool := if b then !a else a

theorem cancel (x i j : Bool) (h : toggle i x = toggle j x) : i = j := by
  revert x i j; decide

private def sign (S : SmoothPatch K x) (y : P) : Bool := decide (0 < (S.e.symm y).2.2)

private theorem local_sign (S : SmoothPatch K x) (y : P) (hy : y ∈ S.e.target) :
    Good K (sign S) y := by
  have he : y ∈ K ↔ (S.e.symm y).2.2 = 0 := by
    simpa [S.e.right_inv hy] using S.flat _ (S.e.map_target hy)
  constructor
  · intro hn
    have ht := (S.e.continuousAt_symm hy).snd.snd
    apply (continuousAt_const (y := sign S y)).congr_of_eventuallyEq
    rcases lt_or_gt_of_ne (mt he.mpr hn) with h | h
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with z hz
      simp [sign,not_lt.mpr h.le,not_lt.mpr (le_of_lt hz)]
    · filter_upwards [ht.eventually (lt_mem_nhds h)] with z hz
      simp [sign,h,show 0 < (S.e.symm z).2.2 from hz]
  · intro h i
    apply mem_closure_iff_nhds.mpr
    intro V hV
    let l (t : ℝ) := ((S.e.symm y).1,(S.e.symm y).2.1,t)
    have hz : l 0 = S.e.symm y := Prod.ext rfl (Prod.ext rfl (he.mp h).symm)
    have ht : Tendsto l (𝓝 0) (𝓝 (S.e.symm y)) := by
      rw [← hz]
      exact (continuous_const.prodMk (continuous_const.prodMk continuous_id)).tendsto _
    have hi := S.e.map_target hy
    have hl : Tendsto (S.e ∘ l) (𝓝 0) (𝓝 y) := by
      simpa [S.e.right_inv hy] using (S.e.continuousAt hi).tendsto.comp ht
    have hg := (ht.eventually (S.e.open_source.eventually_mem hi)).and
      (hl.eventually (eventually_mem_set.mpr hV))
    have hb : ∃ t : ℝ, ((l t ∈ S.e.source) ∧ S.e (l t) ∈ V) ∧ t ≠ 0 ∧ decide (0 < t) = i := by
      cases i
      · obtain ⟨t,ht₁,ht₂⟩ := ((hg.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
          eventually_mem_nhdsWithin).exists
        have hn : t < 0 := ht₂
        exact ⟨t,ht₁,hn.ne,by simp [not_lt.mpr hn.le]⟩
      · obtain ⟨t,ht₁,ht₂⟩ := ((hg.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
          eventually_mem_nhdsWithin).exists
        have hn : 0 < t := ht₂
        exact ⟨t,ht₁,hn.ne',by simp [hn]⟩
    obtain ⟨t,⟨hs,hv⟩,hn,hb⟩ := hb
    refine ⟨S.e (l t),hv,fun hm => hn ((S.flat _ hs).mp hm),?_⟩
    rw [sign,S.e.left_inv hs]
    exact hb

theorem local_exists (hs : SmoothLeviFlat K) (x : P) : ∃ f, x ∈ domain K f := by
  by_cases hx : x ∈ K
  · obtain ⟨S⟩ := hs.patches x hx
    exact ⟨sign S,(S.e.open_target.eventually_mem
      (show x ∈ S.e.target by simpa only [S.center] using S.e.map_source S.src)).mono (local_sign S)⟩
  refine ⟨fun _ => false,?_⟩
  change ∀ᶠ y in 𝓝 x, Good K _ y
  filter_upwards [hs.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact ⟨fun _ => continuousAt_const,fun hm => (hy hm).elim⟩

private theorem half_connected (r : ℝ) (i : Bool) :
    IsPreconnected {a : ℂ × ℝ × ℝ | a ∈ ball 0 r ∧ a.2.2 ≠ 0 ∧ decide (0 < a.2.2) = i} := by
  let D : (ℂ × ℝ × ℝ) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℂ (ℝ × ℝ))
  cases i
  · convert ((convex_ball 0 r).inter (convex_halfSpace_lt D.isLinear 0)).isPreconnected using 1
    ext1 a
    simp only [mem_setOf_eq,mem_inter_iff,decide_eq_false_iff_not,not_lt]
    exact and_congr_right fun _ => and_comm.trans lt_iff_le_and_ne.symm
  · convert ((convex_ball 0 r).inter (convex_halfSpace_gt D.isLinear 0)).isPreconnected using 1
    ext1 a
    simp only [mem_setOf_eq,mem_inter_iff,decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨fun h => h.2,fun h => ⟨h.ne',h⟩⟩


private theorem compare (S : SmoothPatch K x) (hx : x ∈ K) (hf : x ∈ domain K f) :
    ∃ b, ∀ᶠ y in 𝓝 x, y ∉ K → f y = toggle b (sign S y) := by
  have hf' : ∀ᶠ y in 𝓝 x, Good K f y := hf
  have ht : Tendsto S.e (𝓝 0) (𝓝 x) := by
    simpa only [S.center] using (S.e.continuousAt S.src).tendsto
  obtain ⟨r,hr,hs⟩ := eventually_nhds_iff_ball.mp
    ((S.e.open_source.eventually_mem S.src).and (ht.eventually hf'))
  have hc (i : Bool) : ContinuousOn (f ∘ S.e)
      {a : ℂ × ℝ × ℝ | a ∈ ball 0 r ∧ a.2.2 ≠ 0 ∧ decide (0 < a.2.2) = i} := by
    rintro y ⟨hy,hn,_⟩
    have h := hs y hy
    exact ((h.2.1 (mt (S.flat y h.1).mp hn)).comp
      (S.e.continuousAt h.1)).continuousWithinAt
  let V := S.e.target ∩ S.e.symm ⁻¹' ball 0 r
  have hx' : x ∈ S.e.target := by simpa only [S.center] using S.e.map_source S.src
  have hin : S.e.symm x = 0 := by simpa only [S.center] using S.e.left_inv S.src
  have hV : V ∈ 𝓝 x := inter_mem (S.e.open_target.mem_nhds hx')
    ((S.e.continuousAt_symm hx').preimage_mem_nhds (hin.symm ▸ ball_mem_nhds 0 hr))
  have eq {p q : P} (hp : p ∈ V) (hq : q ∈ V) (hp' : p ∉ K) (hq' : q ∉ K)
      (he : sign S p = sign S q) : f p = f q := by
    have hne (y) (hy : y ∈ S.e.target) (hy' : y ∉ K) : (S.e.symm y).2.2 ≠ 0 :=
      fun hy'' => hy' (by simpa only [S.e.right_inv hy] using
        (S.flat _ (S.e.map_target hy)).mpr hy'')
    have hh := (half_connected r (sign S q)).constant (hc _)
      (x := S.e.symm p) (y := S.e.symm q) ⟨hp.2,hne p hp.1 hp',he⟩ ⟨hq.2,hne q hq.1 hq',rfl⟩
    simpa only [Function.comp_apply,S.e.right_inv hp.1,S.e.right_inv hq.1] using hh
  obtain ⟨p,hp,hp',he⟩ := mem_closure_iff_nhds.mp (hf'.self_of_nhds.2 hx false) _ hV
  obtain ⟨q,hq,hq',he'⟩ := mem_closure_iff_nhds.mp (hf'.self_of_nhds.2 hx true) _ hV
  have hn : sign S p ≠ sign S q := fun h => Bool.false_ne_true
    (he.symm.trans ((eq hp hq hp' hq' h).trans he'))
  refine ⟨sign S p,?_⟩
  filter_upwards [hV] with y hy hn'
  have hh₁ : sign S y = sign S p → f y = false := fun h => (eq hy hp hn' hp' h).trans he
  have hh₂ : sign S y = sign S q → f y = true := fun h => (eq hy hq hn' hq' h).trans he'
  exact (show ∀ a b c e : Bool, a ≠ b → (c = a → e = false) → (c = b → e = true) →
      e = toggle a c by decide) _ _ _ _ hn hh₁ hh₂

theorem transition (hs : SmoothLeviFlat K) (hf : x ∈ domain K f) (hg : x ∈ domain K g)
    (b : Bool) : ∃ i, ∀ᶠ y in 𝓝 x, y ∉ K → toggle b (f y) = toggle i (g y) := by
  by_cases hx : x ∈ K
  · obtain ⟨S⟩ := hs.patches x hx
    obtain ⟨u,hu⟩ := compare S hx hf
    obtain ⟨v,hv⟩ := compare S hx hg
    refine ⟨toggle b (toggle u v),?_⟩
    filter_upwards [hu,hv] with y hu' hv' hn
    rw [hu' hn,hv' hn]
    exact (show ∀ i j k a, toggle i (toggle j a) =
      toggle (toggle i (toggle j k)) (toggle k a) by decide) _ _ _ _
  have hc {u : P → Bool} (hu : x ∈ domain K u) : ∀ᶠ y in 𝓝 x, u y = u x :=
    (show ∀ᶠ y in 𝓝 x, Good K u y from hu).self_of_nhds.1 hx
      |>.eventually (show ∀ᶠ b in 𝓝 (u x), b = u x by simp [nhds_discrete])
  refine ⟨toggle b (toggle (f x) (g x)),?_⟩
  filter_upwards [hc hf,hc hg] with y h₁ h₂ _
  rw [h₁,h₂]
  exact (show ∀ i j k, toggle i j = toggle (toggle i (toggle j k)) k by decide) _ _ _

end Levi.CP2.SideLabel
