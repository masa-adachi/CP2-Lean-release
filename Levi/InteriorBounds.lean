import Levi.CountableDiagonal
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Compactness from interior estimates of all fixed orders

Each derivative bound is required only in a neighborhood, for all
sufficiently late terms. Neither equicontinuity nor convergence of any
derivative is assumed.
-/
noncomputable section
namespace Levi.Dirichlet
open Filter Topology Set Metric
open scoped ContDiff

abbrev Plane4 := ℂ × ℂ
abbrev Covariant (k : ℕ) := Plane4[×k]→L[ℝ] ℝ

theorem finite_covariant (k : ℕ) : FiniteDimensional ℝ (Covariant k) := by
  induction k with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ Plane4 ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ k ih =>
    letI : FiniteDimensional ℝ (Covariant k) := ih
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => Plane4) ℝ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

def InteriorBounds (U : Set Plane4) (f : ℕ → Plane4 → ℝ) : Prop :=
  ∀ x ∈ U, ∀ k : ℕ, ∃ r > 0, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y ∈ ball x r,
    ContDiffAt ℝ ∞ (f n) y ∧ ‖iteratedFDeriv ℝ k (f n) y‖ ≤ C

variable {U : Set Plane4} {f : ℕ → Plane4 → ℝ}

theorem smooth_derivative (k : ℕ) {u : Plane4 → ℝ} {x : Plane4}
    (hu : ContDiffAt ℝ ∞ u x) : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x := by
  apply (hu.iteratedFDeriv_right (m := 1) (i := k) ?_).differentiableAt le_rfl
  change (1 : WithTop ℕ∞) + ↑k ≤ ∞
  exact_mod_cast (show (1 : ℕ∞) + k ≤ ⊤ from le_top)

theorem InteriorBounds.equicontinuous (h : InteriorBounds U f) (k : ℕ) :
    TailEquicontinuous (fun n (x : U) => iteratedFDeriv ℝ k (f n) x.val) := by
  intro x ε hε
  obtain ⟨r,hr,C,hC,hf⟩ := h x x.property (k+1)
  have hs : 0 < min r (ε/C) := lt_min hr (div_pos hε hC)
  refine ⟨Subtype.val ⁻¹' ball x.val (min r (ε/C)),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hs),?_⟩
  filter_upwards [hf] with n hn y hy
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (mem_ball.mp (show y.val ∈ ball x.val (min r (ε/C)) from hy))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((convex_ball x.val r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := iteratedFDeriv ℝ k (f n)) (C := C)
    (fun z hz => smooth_derivative _ (hn z hz).1) (fun z hz => ?_)
    (mem_ball_self hr) (mem_ball.mpr hy₁)) ?_
  · rw [norm_fderiv_iteratedFDeriv]
    exact (hn z hz).2
  · rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ hC).mp hy₂

theorem InteriorBounds.pointwise (h : InteriorBounds U f) (k : ℕ) (x : U) :
    ∃ t : Set (Covariant k), IsCompact t ∧ ∀ n, iteratedFDeriv ℝ k (f n) x.val ∈ t := by
  letI : FiniteDimensional ℝ (Covariant k) := finite_covariant k
  letI : ProperSpace (Covariant k) := FiniteDimensional.proper_real _
  obtain ⟨r,hr,C,_,hf⟩ := h x x.property k
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let F := fun n => iteratedFDeriv ℝ k (f n) x.val
  refine ⟨F '' Set.Iio N ∪ closedBall 0 C,
    ((Set.finite_Iio N).image F).isCompact.union (isCompact_closedBall _ _),fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact Or.inl ⟨n,hn,rfl⟩
  · exact Or.inr (by simpa only [mem_closedBall,dist_zero_right] using
      (hN _ hn _ (mem_ball_self hr)).2)

theorem InteriorBounds.subseq (h : InteriorBounds U f) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    InteriorBounds U (fun n => f (φ n)) := by
  intro x hx k
  obtain ⟨r,hr,C,hC,hf⟩ := h _ hx k
  exact ⟨r,hr,C,hC,hφ.tendsto_atTop.eventually hf⟩

theorem InteriorBounds.extract {ι : Type*} [Countable ι] {V : ι → Set Plane4}
    {g : ι → ℕ → Plane4 → ℝ} (h : ∀ i, InteriorBounds (V i) (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ k : ℕ, ∃ p : Plane4 → Covariant k,
      ContinuousOn p (V i) ∧
      TendstoLocallyUniformlyOn (fun n => iteratedFDeriv ℝ k (g i (φ n))) p atTop (V i) ∧
      ∀ x ∈ V i, Tendsto (fun n => iteratedFDeriv ℝ k (g i (φ n)) x) atTop (𝓝 (p x)) := by
  classical
  obtain ⟨φ,hφ,H⟩ := simultaneous_extraction
    (X := fun t : ι × ℕ => ↥(V t.1)) (Y := fun t => Covariant t.2)
    (f := fun t n x => iteratedFDeriv ℝ t.2 (g t.1 n) x.val)
    (fun t => (h t.1).equicontinuous t.2) (fun t => (h t.1).pointwise t.2)
  refine ⟨φ,hφ,fun i k => ?_⟩
  obtain ⟨u,hc,ht,hp⟩ := H (i,k)
  let p := fun x => if hx : x ∈ V i then u ⟨x,hx⟩ else 0
  have he : p ∘ (Subtype.val : V i → Plane4) = u := by
    funext x
    exact dif_pos x.property
  refine ⟨p,continuousOn_iff_continuous_restrict.mpr ?_,
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_,?_⟩
  · change Continuous (p ∘ (Subtype.val : V i → Plane4))
    rwa [he]
  · rwa [he]
  · intro x hx
    simpa only [p,dif_pos hx] using hp ⟨x,hx⟩

end Levi.Dirichlet
