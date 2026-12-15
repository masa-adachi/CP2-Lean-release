import Levi.PencilGeneric

/-!
# Null incidence families for center selection

A differentiable real one-parameter family of projective lines sweeps
out a null set in the affine cone. On the chart where one conormal
coordinate is nonzero we use two free complex coordinates and one real
parameter. The missing real dimension gives a kernel direction, including
for a derivative taken within an arbitrary parameter set.

The Gauss map preserves null sets on the cone. We can therefore require
the center itself to avoid countably many such families while retaining
transversality of its distinguished line.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Levi.CP2.ConeMetric Levi.FlowBox Filter Topology Set MeasureTheory

namespace Incidence

private def project (i : Fin 3) (n z : Vec) : Vec :=
  z - (n ⬝ᵥ z / n i) • (Pi.single i 1 : Vec)

private theorem project_shift (i : Fin 3) {n : Vec} (hn : n i ≠ 0) (z : Vec) (c : ℂ) :
    project i n (z + c • (Pi.single i 1 : Vec)) = project i n z := by
  rw [project,dotProduct_add,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul,
    add_div,mul_div_cancel_right₀ _ hn,add_smul,add_sub_add_right_eq_sub,project]

private def dom (γ : ℝ → Vec) (S : Set ℝ) (i : Fin 3) : Set Vec :=
  {z | (z i).re ∈ S ∧ γ (z i).re i ≠ 0}

private def param (γ : ℝ → Vec) (i : Fin 3) (z : Vec) :=
  project i (γ (z i).re) z

variable {γ : ℝ → Vec} {S : Set ℝ}

private theorem param_diff (hγ : DifferentiableOn ℝ γ S) (i : Fin 3) :
    DifferentiableOn ℝ (param γ i) (dom γ S i) := by
  intro z hz
  have h (j : Fin 3) : DifferentiableAt ℝ (fun t : Vec => t j) z := differentiableAt_apply _ _
  have ht : DifferentiableAt ℝ (fun t : Vec => (t i).re) z :=
    Complex.reCLM.differentiableAt.comp z (h i)
  have hg : DifferentiableWithinAt ℝ (fun t : Vec => γ (t i).re) (dom γ S i) z :=
    (hγ _ hz.1).comp z ht.differentiableWithinAt (fun _ hz' => hz'.1)
  have hc (j : Fin 3) : DifferentiableWithinAt ℝ (fun t : Vec => γ (t i).re j) (dom γ S i) z :=
    (show DifferentiableAt ℝ (fun v : Vec => v j) _ from differentiableAt_apply _ _).comp_differentiableWithinAt z hg
  have hd : DifferentiableWithinAt ℝ (fun t : Vec => γ (t i).re ⬝ᵥ t) (dom γ S i) z :=
    DifferentiableWithinAt.sum (A := fun j (t : Vec) => γ (t i).re j * t j)
      (fun j _ => (hc j).mul (h j).differentiableWithinAt)
  have hdiv : DifferentiableWithinAt ℝ (fun t : Vec => γ (t i).re ⬝ᵥ t / γ (t i).re i) (dom γ S i) z :=
    by
      simp only [div_eq_mul_inv]
      exact hd.mul (((hasDerivAt_inv hz.2).differentiableAt.restrictScalars ℝ).comp_differentiableWithinAt z (hc i))
  exact differentiableWithinAt_id.sub (hdiv.smul_const (Pi.single i (1 : ℂ) : Vec))

private theorem param_null (hγ : DifferentiableOn ℝ γ S) (i : Fin 3) :
    volume (param γ i '' dom γ S i) = 0 := by
  let D := dom γ S i
  let f := param γ i
  let df := fderivWithin ℝ f D
  have hf (z : Vec) (hz : z ∈ D) : HasFDerivWithinAt f (df z) D z :=
    (param_diff hγ i z hz).hasFDerivWithinAt
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hf
  intro z hz
  let e : Vec := Complex.I • (Pi.single i 1 : Vec)
  have he : e ≠ 0 := nonzero_of_coord (i := i) (by simp [e])
  let a (t : ℝ) := z + t • e
  have ha : HasDerivAt a e 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const e).const_add z
  have ht (t : ℝ) : (a t i).re = (z i).re := by simp [a,e,Complex.real_smul]
  have hm : MapsTo a univ D := by
    intro t _
    change (a t i).re ∈ S ∧ γ (a t i).re i ≠ 0
    rw [ht]
    exact hz
  have hc : f ∘ a = fun _ => f z := by
    funext t
    change project i (γ (a t i).re) (a t) = project i (γ (z i).re) z
    rw [ht]
    have he' : t • e = ((t : ℂ) * Complex.I) • (Pi.single i 1 : Vec) := by
      funext j
      simp [e,Complex.real_smul,mul_assoc]
    rw [show a t = z + t • e from rfl,he',project_shift i hz.2]
  have hd : HasFDerivWithinAt f (df z) D (a 0) := by
    rw [show a 0 = z by simp [a]]
    exact hf z hz
  have hh := hd.comp 0 ha.hasFDerivAt.hasFDerivWithinAt hm
  rw [hc,hasFDerivWithinAt_univ] at hh
  have h₀ := hh.unique (hasFDerivAt_const (f z) (0:ℝ))
  by_contra hn
  apply he
  apply ((df z).toLinearMap.equivOfDetNeZero hn).injective
  change df z e = df z 0
  simpa using DFunLike.congr_fun h₀ (1:ℝ)

private theorem param_covers {v : Vec} {t : ℝ} (ht : t ∈ S)
    (hv : γ t ⬝ᵥ v = 0) {i : Fin 3} (hi : γ t i ≠ 0) :
    v ∈ param γ i '' dom γ S i := by
  let z := v + ((t:ℂ) - v i) • (Pi.single i 1 : Vec)
  have hz : (z i).re = t := by simp [z]
  refine ⟨z,⟨by rwa [hz],by rwa [hz]⟩,?_⟩
  rw [param,hz,show z = v + ((t:ℂ) - v i) • (Pi.single i 1 : Vec) from rfl,
    project_shift i hi,project,hv,zero_div,zero_smul,sub_zero]

end Incidence

/-- No openness or measurability assumption on the parameter set is necessary. -/
theorem conormal_lines_null {S : Set ℝ} {γ : ℝ → Vec} (hγ : DifferentiableOn ℝ γ S) :
    volume {v : Vec | ∃ t ∈ S, γ t ≠ 0 ∧ ∑ j, γ t j * v j = 0} = 0 := by
  apply measure_mono_null _ (measure_iUnion_null (fun i => Incidence.param_null hγ i))
  rintro v ⟨t,ht,hn,hv⟩
  have hex : ∃ i, γ t i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨i,hi⟩ := hex
  exact mem_iUnion.mpr ⟨i, Incidence.param_covers ht hv hi⟩

/-- Countably many families can be imposed simultaneously. -/
theorem countable_conormal_lines_null {I : Type*} [Countable I]
    {S : I → Set ℝ} {γ : I → ℝ → Vec} (hγ : ∀ i, DifferentiableOn ℝ (γ i) (S i)) :
    volume {v : Vec | ∃ i, ∃ t ∈ S i, γ i t ≠ 0 ∧ ∑ j, γ i t j * v j = 0} = 0 := by
  apply measure_mono_null _ (measure_iUnion_null (fun i => conormal_lines_null (hγ i)))
  rintro v ⟨i,hv⟩
  exact mem_iUnion.mpr ⟨i,hv⟩

variable {d : ℕ} {F : Form d} {ι : Type*} {B : Boxes P ι} {K : Set P}

/-- The center may be chosen outside an additional arbitrary null set in
the affine cone. The set need not be homogeneous. -/
theorem exists_generic_off_null (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hred : F.Reduced) (hs : SmoothLeviFlat K) {Z : Set Vec} (hZ : volume Z = 0) :
    ∃ v w u, GenericCenter F K v w u ∧ TangentTransverse F K v ∧ v ∉ Z := by
  have hn := smooth_cone_null hs
  have hp : K ≠ univ := by
    intro he
    have hm : cone K ∈ 𝓝 (1:Vec) := by
      filter_upwards [continuousAt_id.eventually_ne (show id (1:Vec) ≠ 0 from one_ne_zero)]
        with z hz
      exact ⟨hz,by rw [he]; trivial⟩
    exact (Measure.measure_pos_of_mem_nhds volume hm).ne' hn
  have ht := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (F.diff.restrictScalars ℝ).differentiableOn (measure_union_null hZ hn)
  obtain ⟨v,w,u,hc,_,ha⟩ := generic_center_avoiding h hK hp hred (fun _ : Empty => 0)
    (fun i => nomatch i) ht
  refine ⟨v,w,u,hc,?_,fun hz => ha ⟨v,Or.inl hz,rfl⟩⟩
  rintro x ⟨hx,hx'⟩ he
  obtain ⟨c,hc',hcx⟩ := same_gauss_lift hc.normalized.frame.2.1
    ((h.regular x hx).mp (hK.regular hx')) he
  apply ha
  refine ⟨_,Or.inr ⟨smul_ne_zero hc' hx,?_⟩,hcx⟩
  rw [← point_eq (smul_ne_zero hc' hx),point_smul hx hc',point_eq hx]
  exact hx'

theorem exists_generic_off_curves (h : Presents F B) (hK : B.atlas.RegularCompact K)
    (hred : F.Reduced) (hs : SmoothLeviFlat K) {I : Type*} [Countable I]
    {S : I → Set ℝ} {γ : I → ℝ → Vec} (hγ : ∀ i, DifferentiableOn ℝ (γ i) (S i)) :
    ∃ v w u, GenericCenter F K v w u ∧ TangentTransverse F K v ∧
      ∀ i, ∀ t ∈ S i, γ i t ≠ 0 → ∑ j, γ i t j * v j ≠ 0 := by
  obtain ⟨v,w,u,hc,ht,hv⟩ := exists_generic_off_null h hK hred hs (countable_conormal_lines_null hγ)
  exact ⟨v,w,u,hc,ht,fun i t ht' hn hz => hv ⟨i,t,ht',hn,hz⟩⟩

end Levi.ConePencil
