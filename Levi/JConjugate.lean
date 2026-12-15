import Levi.Jouanolou

/-!
# Projective changes of coordinates for Jouanolou foliations

We construct the pullback of a homogeneous form by a linear isomorphism.
The exclusion proof itself uses only identification of the two kernels.
This also allows the form to be rescaled by any nonzero constant. The
flow boxes are used only in the original coordinates.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

variable {I : Type*} {B : Boxes P I} {d : ℕ} {K : Set P}

namespace Form

private theorem transform_eval (T : Vec ≃L[ℂ] Vec) (A w : Vec) :
    (∑ j, (∑ i, A i * T (Pi.single j 1) i) * w j) = ∑ i, A i * T w i := by
  have h : w = ∑ j, w j • (Pi.single j 1 : Vec) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Pullback in homogeneous coordinates. -/
def linearPullback (F : Form d) (T : Vec ≃L[ℂ] Vec) : Form d where
  A v j := ∑ i, F.A (T v) i * T (Pi.single j 1) i
  entire j := by
    exact Differentiable.sum fun i _ =>
      ((F.entire i).comp T.differentiable).mul (differentiable_const _)
  hom c v j := by
    simp only [map_smul,F.hom,Finset.mul_sum,mul_assoc]
  radial v := (transform_eval T _ v).trans (F.radial _)

theorem linearPullback_apply (F : Form d) (T : Vec ≃L[ℂ] Vec) (v w : Vec) :
    (∑ j, (F.linearPullback T).A v j * w j) = ∑ i, F.A (T v) i * T w i :=
  transform_eval T _ w

end Form

namespace Jouanolou

variable {F : Form d} {T : Vec ≃L[ℂ] Vec}

/-- The projective linear map defined by T identifies the hyperplane
fields, including at zeros where the kernel is the full space. -/
def Conjugate (F : Form d) (T : Vec ≃L[ℂ] Vec) : Prop :=
  ∀ v : Vec, v ≠ 0 → ∀ w : Vec,
    (∑ j, F.A v j * w j) = 0 ↔ (∑ j, (form d).A (T v) j * T w j) = 0

theorem pullback_conjugate (T : Vec ≃L[ℂ] Vec) (d : ℕ) :
    Conjugate ((form d).linearPullback T) T := by
  intro v _ w
  rw [Form.linearPullback_apply]

/-- Transport the differential obstruction to the homogeneous cone in
Jouanolou coordinates. -/
theorem Conjugate.trapped (hc : Conjugate F T) (h : Presents F B)
    (hK : B.atlas.RegularCompact K) : Trapped d (T.symm ⁻¹' fullCone K) where
  closed := (cone_closed hK.compact.isClosed).preimage T.symm.continuous
  scale := by
    intro v hv c
    rw [mem_preimage,map_smul]
    rcases (show T.symm v ∈ fullCone K from hv) with he|he
    · exact Or.inl (by rw [he,smul_zero])
    by_cases hz : c = 0
    · exact Or.inl (by rw [hz,zero_smul])
    exact Or.inr (cone_smul he hz)
  regular := by
    intro v hm hv a he
    have hn : T.symm v ≠ 0 := mt T.symm.map_eq_zero_iff.mp hv
    have hk : T.symm v ∈ cone K := Or.resolve_left hm hn
    apply (h.regular _ hn).mp (hK.regular hk.choose_spec)
    funext i
    have hr := zero_of_radial he
    have hzero : (∑ j, F.A (T.symm v) j * (Pi.single i 1 : Vec) j) = 0 :=
      (hc _ hn _).mpr (by simp [hr])
    simpa [Pi.single_apply] using hzero
  arc := by
    intro v hm hv a
    have hn : T.symm v ≠ 0 := mt T.symm.map_eq_zero_iff.mp hv
    have hk : T.symm v ∈ cone K := Or.resolve_left hm hn
    have hw : (∑ j, F.A (T.symm v) j * T.symm (a • J d v) j) = 0 := by
      apply (hc _ hn _).mpr
      simpa only [T.apply_symm_apply] using annihilates d v a
    obtain ⟨u,hu,hd,ht⟩ := h.realize hK.saturated hn hk.choose_spec (hK.regular hk.choose_spec) _ hw
    refine ⟨T ∘ u,by simp [hu],?_,?_⟩
    · have hd' := T.hasFDerivAt.comp_hasDerivAt 0 hd
      simpa using hd'
    · filter_upwards [ht] with t hh
      rw [mem_preimage,Function.comp_apply,T.symm_apply_apply]
      exact Or.inr hh

private theorem preimage_axis {v w : Vec} {c : ℂ} (hv : v ≠ 0) (he : T v = c • w) :
    mk v hv = point (T.symm w) := by
  have hn : T v ≠ 0 := mt T.map_eq_zero_iff.mp hv
  have hc : c ≠ 0 := by rintro rfl; exact hn (he.trans (zero_smul _ _))
  have hw : w ≠ 0 := by rintro rfl; exact hn (he.trans (smul_zero _))
  have hs : T.symm w ≠ 0 := mt T.symm.map_eq_zero_iff.mp hw
  rw [point_eq hs,eq_comm,mk_eq_iff]
  exact ⟨c,hc,T.injective (by rw [map_smul,T.apply_symm_apply,he])⟩

/-- A point of the transformed cone on the middle coordinate line,
distinct from either vertex. -/
theorem transformed_line_point (T : Vec ≃L[ℂ] Vec) (h : Presents F B)
    (hK : B.atlas.Exceptional K) :
    ∃ v ∈ T.symm ⁻¹' fullCone K, v 0 ≠ 0 ∧ v 1 = 0 ∧ v 2 ≠ 0 := by
  classical
  have hi := (h.perfect_section (q := 0) (g := fun v => T v 1) hK
    ((show Differentiable ℂ (fun w : Vec => w 1) from differentiable_apply 1).comp T.differentiable) (by intros; simp)).2
  by_contra hno
  apply hi
  apply (finite_singleton (point (T.symm ![0,0,1])) |>.insert (point (T.symm ![1,0,0]))).subset
  rintro x ⟨hx,v,hv,rfl,hy⟩
  change T v 1 = 0 at hy
  by_cases h0 : T v 0 = 0
  · right
    exact preimage_axis (c := T v 2) hv (by funext i; fin_cases i <;> simp [h0,hy])
  by_cases h2 : T v 2 = 0
  · left
    exact preimage_axis (c := T v 0) hv (by funext i; fin_cases i <;> simp [h2,hy])
  apply False.elim
  exact hno ⟨T v,by rw [mem_preimage,T.symm_apply_apply]; exact Or.inr ⟨hv,hx⟩,h0,hy,h2⟩

theorem Conjugate.no_exceptional (hc : Conjugate F T) (hd : 2 ≤ d)
    (h : Presents F B) : ∀ K, ¬ B.atlas.Exceptional K := by
  intro K hK
  obtain ⟨v,hv,hx,hy,hz⟩ := transformed_line_point T h hK
  exact no_line_trapped hd (hc.trapped h hK.toRegularCompact) hv hx hy hz

theorem Conjugate.leaf_closure (hc : Conjugate F T) (hd : 2 ≤ d) (h : Presents F B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  B.atlas.no_exceptional_iff.mp (hc.no_exceptional hd h)

theorem Conjugate.no_smooth_tangent (hc : Conjugate F T) (hd : 2 ≤ d)
    (h : Presents F B) (reg : ∀ v (hv : v ≠ 0), mk v hv ∈ K → F.A v ≠ 0)
    (ht : F.Tangent K) : ¬ SmoothLeviFlat K := by
  intro hk
  obtain ⟨E,_,he⟩ := B.atlas.exists_exceptional (h.smooth_regular_compact hk reg ht)
  exact hc.no_exceptional hd h E he

theorem pullback_leaf_closure (hd : 2 ≤ d) (h : Presents ((form d).linearPullback T) B) :
    ∀ p, B.atlas.regular p → (closure (B.atlas.leaf p) ∩ B.atlas.singular).Nonempty :=
  (pullback_conjugate T d).leaf_closure hd h

end Jouanolou
end Levi.CP2
