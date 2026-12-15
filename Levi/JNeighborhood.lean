import Levi.JStability
import Levi.JCauchy
import Levi.JConjugate

/-!
# A neighbourhood of the Jouanolou form

The same neighbourhood works for every presentation, for smooth tangent
hypersurfaces with no ambient atlas supplied, and after an arbitrary
linear change of homogeneous coordinates.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology Levi.FlowBox

variable {d : ℕ} {F G : Form d} {I : Type*} {B : Boxes P I} {K : Set P}

def Excludes (F : Form d) : Prop :=
  ∀ S : Set Vec, Admissible F S → ∀ v ∈ S, v = 0

theorem Excludes.hit (h : Excludes F) (hK : IsClosed K) (hne : K.Nonempty)
    (realize : ∀ v ∈ cone K, F.A v ≠ 0 → ∀ w : Vec, (∑ j, F.A v j * w j) = 0 →
      ∃ u : ℂ → Vec, u 0 = v ∧ HasDerivAt u w 0 ∧ ∀ᶠ t in 𝓝 (0:ℂ), u t ∈ cone K) :
    ∃ v ∈ cone K, F.A v = 0 := by
  by_contra hno
  have hreg : ∀ v ∈ cone K, F.A v ≠ 0 := fun v hv he => hno ⟨v,hv,he⟩
  have ht : Admissible F (fullCone K) := by
    refine ⟨cone_closed hK,?_,?_,?_⟩
    · rintro v (he|hv) c
      · subst v; exact Or.inl (smul_zero _)
      by_cases hz : c = 0
      · subst c; exact Or.inl (zero_smul _ _)
      exact Or.inr (cone_smul hv hz)
    · exact fun hv hn => hreg _ (Or.resolve_left hv hn)
    · intro v hv hn w hw
      have hk : v ∈ cone K := Or.resolve_left hv hn
      obtain ⟨u,h0,hd,hmem⟩ := realize v hk (hreg v hk) w hw
      exact ⟨u,h0,hd,hmem.mono fun _ h' => Or.inr h'⟩
  obtain ⟨v,hv⟩ := cone_nonempty hne
  exact hv.choose (h _ ht v (Or.inr hv))

theorem Excludes.smooth_hit (h : Excludes F) (hK : SmoothLeviFlat K) (ht : F.Tangent K) :
    ∃ v ∈ cone K, F.A v = 0 :=
  h.hit hK.compact.isClosed hK.nonempty (fun _ hv hr => ht.realize hv.choose hv.choose_spec hr)

theorem Excludes.no_regular_compact (h : Excludes F) (hp : Presents F B) :
    ¬ B.atlas.RegularCompact K := by
  intro hk
  obtain ⟨v,hv,he⟩ := h.hit hk.compact.isClosed hk.nonempty
    (fun _ hv hr => hp.realize hk.saturated hv.choose hv.choose_spec ((hp.regular _ _).mpr hr))
  exact (hp.regular v hv.choose).mp (hk.regular hv.choose_spec) he

theorem Excludes.no_exceptional (h : Excludes F) (hp : Presents F B) :
    ∀ K, ¬ B.atlas.Exceptional K := fun _ hk => h.no_regular_compact hp hk.toRegularCompact

theorem Excludes.leaf_closure (h : Excludes F) (hp : Presents F B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (h.no_exceptional hp)

/-- Transport the cone under a transformation of homogeneous coordinates. -/
theorem Excludes.pullback (h : Excludes F) (T : Vec ≃L[ℂ] Vec) :
    Excludes (F.linearPullback T) := by
  intro S hs x hx
  have ha : Admissible F (T.symm ⁻¹' S) := by
    refine ⟨hs.closed.preimage T.symm.continuous,?_,?_,?_⟩
    · intro v hv c
      rw [mem_preimage,map_smul]
      exact hs.scale hv _
    · intro v hv hn he
      apply hs.reg hv (mt T.symm.map_eq_zero_iff.mp hn)
      funext j
      simp [Form.linearPullback,he]
    · intro v hv hn w hw
      have hh : (∑ j, (F.linearPullback T).A (T.symm v) j * T.symm w j) = 0 := by
        rw [Form.linearPullback_apply,T.apply_symm_apply,T.apply_symm_apply,hw]
      obtain ⟨u,h0,hd,hm⟩ := hs.arc hv (mt T.symm.map_eq_zero_iff.mp hn) _ hh
      refine ⟨T ∘ u,by simp [h0],?_,?_⟩
      · simpa using T.hasFDerivAt.comp_hasDerivAt 0 hd
      · filter_upwards [hm] with z hz
        simpa only [mem_preimage,Function.comp_apply,T.symm_apply_apply] using hz
  have htx := h _ ha (T x) (by simpa)
  exact T.map_eq_zero_iff.mp htx

theorem stable_close (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Form d, Close F ε → Excludes F := by
  obtain ⟨ε,hε,h⟩ := stable_exclusion hd
  exact ⟨ε,hε,fun F hF => h F hF.near⟩

theorem stable_leaf_closure (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Form d, Close F ε →
      ∀ {I : Type} (B : Boxes P I), Presents F B →
      ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty := by
  obtain ⟨ε,hε,h⟩ := stable_close hd
  exact ⟨ε,hε,fun F hF _ _ hp => (h F hF).leaf_closure hp⟩

theorem stable_smooth_hit (hd : 2 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ F : Form d, Close F ε →
      ∀ K, SmoothLeviFlat K → F.Tangent K → ∃ v ∈ cone K, F.A v = 0 := by
  obtain ⟨ε,hε,h⟩ := stable_close hd
  exact ⟨ε,hε,fun F hF _ hk ht => (h F hF).smooth_hit hk ht⟩

end Levi.CP2.Jouanolou
