import Levi.Smooth
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Realizing vectors tangent to a smooth Levi-flat on the projective cone

The central disc in a smooth patch is immersed since the smooth inverse
recovers its parameter. Its lifted derivative and the radial vector
therefore span the kernel of any nonzero tangent form. Reparametrization
and scalar multiplication realize every vector in this plane. This
argument uses no flow boxes of an ambient holomorphic foliation.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology
open scoped ContDiff

variable {K : Set P} {p : P} {u : ℂ → Vec} {d : ℕ} {F : Form d}

theorem SmoothPatch.lift_nonradial (S : SmoothPatch K p)
    (ha : AnalyticAt ℂ u 0)
    (hu : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hz : u z ≠ 0, CP2.mk (u z) hz = S.slice z) :
    ∀ c : ℂ, c • u 0 ≠ deriv u 0 := by
  intro c hc
  obtain ⟨hn,hp⟩ := hu.self_of_nhds
  obtain ⟨i,hi⟩ := nonzero_coord hn
  have hchart : S.e 0 ∈ (chart i).source := by
    change S.slice 0 ∈ (chart i).source
    rw [← hp]
    exact (chart_mem_iff hn).mpr hi
  have hrat (j : Fin 3) : HasDerivAt (fun z => u z j / u z i) 0 0 := by
    have hd := hasDerivAt_pi.mp ha.differentiableAt.hasDerivAt
    apply ((hd j).div (hd i) hi).congr_deriv
    rw [← hc,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    ring
  let f := chart i ∘ S.slice
  let b := S.e.symm ∘ (chart i).symm
  have hf : HasFDerivAt f (0 : ℂ →L[ℂ] ℂ × ℂ) 0 := by
    have h := (hrat (i+1)).hasFDerivAt.prodMk (hrat (i+2)).hasFDerivAt
    have he : f =ᶠ[𝓝 (0 : ℂ)] fun z => (u z (i+1) / u z i, u z (i+2) / u z i) := by
      filter_upwards [hu] with z hz
      obtain ⟨h₁,h₂⟩ := hz
      simp only [f,Function.comp_apply,← h₂,chart_mk]
    convert h.congr_of_eventuallyEq he using 1
    ext <;> simp
  have hb : DifferentiableAt ℝ b (f 0) :=
    (S.smooth 0 S.src i hchart).2.differentiableAt (by simp)
  have inv : Prod.fst ∘ b ∘ f =ᶠ[𝓝 (0 : ℂ)] id := by
    have hm : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (chart i).source :=
      S.slice_cont.self_of_nhds.preimage_mem_nhds ((chart i).open_source.mem_nhds hchart)
    filter_upwards [hm,S.in_source] with z hz hs
    simp only [b,f,Function.comp_apply,(chart i).left_inv hz]
    exact congrArg Prod.fst (S.e.left_inv hs)
  have he := (hb.hasFDerivAt.comp _ (hf.restrictScalars ℝ)).fst.unique
    ((hasFDerivAt_id (𝕜 := ℝ) _).congr_of_eventuallyEq inv)
  have h1 := DFunLike.congr_fun he (1 : ℂ)
  simp at h1

open Submodule Module in
private theorem tangent_span {a v D w : Vec} (ha : a ≠ 0) (hv : v ≠ 0)
    (hn : ∀ c : ℂ, c • v ≠ D)
    (h₁ : ∑ i, a i * v i = 0) (h₂ : ∑ i, a i * D i = 0)
    (hw : ∑ i, a i * w i = 0) : ∃ b c : ℂ, b • D + c • v = w := by
  let L : Vec →ₗ[ℂ] ℂ := ∑ i, a i • (LinearMap.proj i : Vec →ₗ[ℂ] ℂ)
  have he (v : Vec) : L v = ∑ i, a i * v i := by
    simp [L,LinearMap.sum_apply]
  have hl : L ≠ 0 := by
    obtain ⟨j,hj⟩ := nonzero_coord ha
    intro h
    apply hj
    have hy := he (Pi.single j 1)
    simpa [h,Pi.single_apply] using hy.symm
  have hs : span ℂ {D,v} ≤ LinearMap.ker L := by
    rw [span_le,pair_subset_iff]
    exact ⟨LinearMap.mem_ker.mpr ((he D).trans h₂),LinearMap.mem_ker.mpr ((he v).trans h₁)⟩
  have hli : LinearIndependent ℂ ![D,v] := linearIndependent_fin2.mpr ⟨hv,hn⟩
  have heq : span ℂ {D,v} = LinearMap.ker L := by
    apply eq_of_le_of_finrank_le hs
    have hlt := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hl)
    have hdim := finrank_span_eq_card hli
    rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at hdim
    rw [hdim]
    change finrank ℂ (LinearMap.ker L) < finrank ℂ (Fin 3 → ℂ) at hlt
    rw [finrank_pi,Fintype.card_fin] at hlt
    exact Nat.le_of_lt_succ hlt
  rw [← mem_span_pair,heq,LinearMap.mem_ker,he]
  exact hw

/-- The given tangent form determines the actual lifted tangent plane at
each regular point of the hypersurface. -/
theorem Form.Tangent.realize (ht : F.Tangent K) {v : Vec} (hv : v ≠ 0)
    (hk : CP2.mk v hv ∈ K) (hr : F.A v ≠ 0) (w : Vec) (hw : (∑ j, F.A v j * w j) = 0) :
    ∃ δ : ℂ → Vec, δ 0 = v ∧ HasDerivAt δ w 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), δ z ∈ cone K := by
  obtain ⟨S,u,ha,hu⟩ := ht _ hk
  obtain ⟨hn,hp,htan⟩ := hu.self_of_nhds
  have hnr := S.lift_nonradial ha (hu.mono fun _ hz => by
    obtain ⟨hn',he,_⟩ := hz
    exact ⟨hn',he⟩)
  obtain ⟨a,han,hav⟩ := (mk_eq_iff hn hv).mp (hp.trans S.base)
  have hr' : F.A (u 0) ≠ 0 := by
    intro h
    apply hr
    funext i
    rw [hav,F.hom,h,Pi.zero_apply,mul_zero]
  have hw' : ∑ j, F.A (u 0) j * w j = 0 := by
    rw [hav] at hw
    simp only [F.hom,mul_assoc,← Finset.mul_sum] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ han)
  obtain ⟨b,c,he⟩ := tangent_span hr' hn hnr (F.radial _) htan hw'
  let τ := fun z : ℂ => (b/a) * z
  let σ := fun z : ℂ => a + c * z
  have hτ : HasDerivAt τ (b/a) 0 := by simpa [τ] using (hasDerivAt_id (0:ℂ)).const_mul (b/a)
  have hσ : HasDerivAt σ c 0 := by
    simpa [σ] using ((hasDerivAt_id (0:ℂ)).const_mul c).const_add a
  have ht0 : τ 0 = 0 := by simp [τ]
  have hs0 : σ 0 = a := by simp [σ]
  refine ⟨fun z => σ z • u (τ z),by change σ 0 • u (τ 0) = v; rw [ht0,hs0,← hav],?_,?_⟩
  · apply (hσ.smul (ha.differentiableAt.hasDerivAt.scomp_of_eq 0 hτ ht0.symm)).congr_deriv
    rw [hs0,Function.comp_apply,ht0,smul_smul,mul_div_cancel₀ _ han,he]
  · have hlim : Tendsto τ (𝓝 0) (𝓝 0) := by simpa only [ht0] using hτ.continuousAt.tendsto
    have hne : σ 0 ≠ 0 := hs0 ▸ han
    filter_upwards [hlim.eventually hu,hlim.eventually S.in_set,
      hσ.continuousAt.eventually_ne hne] with z hz hzin hz'
    obtain ⟨hn',heq,_⟩ := hz
    exact cone_smul ⟨hn',heq.symm ▸ hzin⟩ hz'

end Levi.CP2
