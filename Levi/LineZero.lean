import Mathlib.Analysis.Complex.Liouville

/-!
# Singularities on invariant projective lines

We use homogeneous coefficients of a twisted one-form on ℂ³. Along an
invariant line the covector is proportional to the equation of the line.
Pairing with one fixed transverse vector then gives a scalar section of
positive degree. A Liouville argument on two affine charts gives a zero,
without any assumption on the number or the types of singularities.
-/

noncomputable section
namespace Levi.LineZero

open Filter Topology Module

/-- A scalar section of positive degree has a zero on a projective line.
The two alternatives are the point at infinity and an affine zero. -/
theorem zero_in_two_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {d : ℕ} (F : E → ℂ) (hF : Differentiable ℂ F)
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v) (x y : E) :
    F y = 0 ∨ ∃ z : ℂ, F (z • y + x) = 0 := by
  by_cases hy : F y = 0
  · exact Or.inl hy
  right
  by_contra no
  have hn : ∀ z : ℂ, F (z • y + x) ≠ 0 := fun z hz => no ⟨z,hz⟩
  let f := fun z : ℂ => (F (z • y + x))⁻¹
  have hd : Differentiable ℂ f :=
    (hF.comp ((differentiable_id.smul_const y).add_const x)).inv hn
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  have ht : Tendsto (fun z : ℂ => y + z⁻¹ • x) (cocompact ℂ) (𝓝 y) := by
    simpa using (hinv.smul (tendsto_const_nhds (x := x))).const_add y
  have ht' : Tendsto (fun z : ℂ => (z⁻¹) ^ (d+1) * (F (y + z⁻¹ • x))⁻¹)
      (cocompact ℂ) (𝓝 0) := by
    simpa [Function.comp_def] using
      (hinv.pow (d+1)).mul ((hF.continuous.continuousAt.tendsto.comp ht).inv₀ hy)
  have he : Tendsto f (cocompact ℂ) (𝓝 0) := by
    refine Tendsto.congr' ?_ ht'
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with z hz
    change z ≠ 0 at hz
    have h : z • (y + z⁻¹ • x) = z • y + x := by rw [smul_add, smul_inv_smul₀ hz]
    dsimp [f]
    rw [← h, hom, mul_inv, inv_pow]
  exact inv_ne_zero (hn 0) (hd.apply_eq_of_tendsto_cocompact 0 he)

/-- Parametrization by an affine chart and one point at infinity.
We only need the nonvanishing of the chosen representatives. -/
theorem line_vectors (L : (Fin 3 → ℂ) →L[ℂ] ℂ) :
    ∃ x y : Fin 3 → ℂ, L x = 0 ∧ L y = 0 ∧ y ≠ 0 ∧ ∀ z : ℂ, z • y + x ≠ 0 := by
  let T := L.toLinearMap
  have hd : 2 ≤ finrank ℂ (LinearMap.ker T) := by
    have h := T.finrank_range_add_finrank_ker
    have h' := (LinearMap.range T).finrank_le
    rw [finrank_self] at h'
    rw [finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hd
  have hi := linearIndependent_fin2.mp
    (hv.map' _ (LinearMap.ker T).ker_subtype)
  refine ⟨v 0, v 1, (v 0).property, (v 1).property, hi.1, ?_⟩
  intro z hz
  apply hi.2 (-z)
  change (-z) • (v 1 : Fin 3 → ℂ) = (v 0 : Fin 3 → ℂ)
  rw [neg_smul, neg_eq_iff_add_eq_zero]
  exact hz

/-- Every positive-degree homogeneous holomorphic function on the cone
has a nontrivial zero in the kernel of any linear functional. -/
theorem homogeneous_zero {d : ℕ} (F : (Fin 3 → ℂ) → ℂ)
    (hF : Differentiable ℂ F)
    (hom : ∀ (c : ℂ) v, F (c • v) = c ^ (d+1) * F v)
    (L : (Fin 3 → ℂ) →L[ℂ] ℂ) :
    ∃ v, v ≠ 0 ∧ L v = 0 ∧ F v = 0 := by
  obtain ⟨x,y,hx,hy,ny,hn⟩ := line_vectors L
  rcases zero_in_two_charts F hF hom x y with hz|⟨z,hz⟩
  · exact ⟨y,ny,hy,hz⟩
  · exact ⟨_,hn z, by simp [hx,hy],hz⟩

/-- A singularity on an invariant projective line. No transversality at
singular points or isolated-zero assumption is needed. -/
theorem zero_on_line {d : ℕ} (A : (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (hA : ∀ j, Differentiable ℂ (fun v => A v j))
    (hhom : ∀ (c : ℂ) v j, A (c • v) j = c ^ (d+1) * A v j)
    (L : (Fin 3 → ℂ) →L[ℂ] ℂ) (hL : L ≠ 0)
    (inv : ∀ v, v ≠ 0 → L v = 0 → ∃ c : ℂ, ∀ w, (∑ j, A v j * w j) = c * L w) :
    ∃ v, v ≠ 0 ∧ L v = 0 ∧ A v = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, L u ≠ 0 := by
    by_contra h
    exact hL (ContinuousLinearMap.ext fun u => by_contra fun hn => h ⟨u,hn⟩)
  let F := fun v => ∑ j, A v j * u j
  have hF : Differentiable ℂ F :=
    Differentiable.sum fun j _ => (hA j).mul_const (u j)
  have hom (c : ℂ) (v : Fin 3 → ℂ) : F (c • v) = c ^ (d+1) * F v := by
    simp only [F, hhom, Finset.mul_sum, mul_assoc]
  obtain ⟨v, hv, hline, he⟩ := homogeneous_zero F hF hom L
  obtain ⟨c, hc⟩ := inv v hv hline
  have hz : c = 0 := (mul_eq_zero.mp ((hc u).symm.trans he)).resolve_right hu
  refine ⟨v,hv,hline,?_⟩
  funext j
  simpa [Pi.single_apply, hz] using hc (Pi.single j 1)

end Levi.LineZero
