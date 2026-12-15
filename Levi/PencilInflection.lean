import Levi.PencilBranches
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Topology.Compactness.Lindelof

/-!
# Countably many arcs covering the real inflection locus

In a complexified flow box write t for the transverse coordinate and w
for the plaque coordinate. If a holomorphic equation vanishes at a point
but does not vanish identically along the plaque, it has some finite
positive order n+1 there. Its n-th plaque derivative has a simple zero.
We apply the holomorphic implicit function theorem to that derivative
and take a countable subcover separately at each order. The argument
does not need the zero locus to be smooth, or the orders to be bounded.
-/

noncomputable section
namespace Levi.ConePencil
open Filter Topology Set Metric

/-- The n-th derivative along the plaque with fixed first coordinate. -/
def plaqueJet (n : ℕ) (f : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  iteratedDeriv n (fun w => f (p.1,w)) p.2

variable {S : Set (ℂ × ℂ)} {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ}

theorem plaqueJet_succ (n : ℕ) (ha : AnalyticAt ℂ (plaqueJet n f) p) :
    plaqueJet (n+1) f p = fderiv ℂ (plaqueJet n f) p (0,1) := by
  rw [plaqueJet,iteratedDeriv_succ]
  exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem plaqueJet_analytic (n : ℕ) (ha : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (plaqueJet n f) p := by
  induction n with
  | zero =>
    have h : plaqueJet 0 f = f := by funext q; simp [plaqueJet]
    rwa [h]
  | succ n ih =>
    have h : AnalyticAt ℂ (fun a => fderiv ℂ (plaqueJet n f) a (0,1)) p :=
      ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp ih.fderiv
    apply h.congr
    filter_upwards [ih.eventually_analyticAt] with a ha'
    exact (plaqueJet_succ n ha').symm

/-- Infinite order would force the entire plaque germ to vanish by
convergence of its actual Taylor series. -/
theorem plaqueJet_exists (ha : AnalyticAt ℂ f p)
    (hn : ¬ ((fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun _ => 0)) :
    ∃ n, plaqueJet n f p ≠ 0 := by
  by_contra! he
  apply hn
  let g : ℂ → ℂ := fun w => f (p.1,w)
  have hg : AnalyticAt ℂ g p.2 :=
    ha.comp (f := fun w => (p.1,w)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp hg.eventually_analyticAt
  have hd : DifferentiableOn ℂ g (ball p.2 r) :=
    fun w hw => (hs w hw).differentiableAt.differentiableWithinAt
  filter_upwards [ball_mem_nhds p.2 hr] with w hw
  have hh := Complex.hasSum_taylorSeries_on_ball hd hw
  have hz (n : ℕ) : iteratedDeriv n g p.2 = 0 := he n
  simpa [hz,g] using hh.tsum_eq.symm

theorem plaqueJet_simple (ha : AnalyticAt ℂ f p)
    (hn : ¬ ((fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun _ => 0)) (hz : f p = 0) :
    ∃ n, plaqueJet n f p = 0 ∧ fderiv ℂ (plaqueJet n f) p (0,1) ≠ 0 := by
  classical
  have he := plaqueJet_exists ha hn
  have hm := Nat.find_spec he
  cases h : Nat.find he with
  | zero =>
    rw [h] at hm
    exact False.elim (hm (by simp [plaqueJet,hz]))
  | succ n =>
    have hlt : n < Nat.find he := h.symm ▸ Nat.lt_succ_self n
    refine ⟨n,not_not.mp (Nat.find_min he hlt),?_⟩
    rw [h,plaqueJet_succ n (plaqueJet_analytic n ha)] at hm
    exact hm

/-- A countable choice of witnesses for a property stable on relative
neighborhoods. The index set need not be closed or compact. -/
private theorem countable_witness {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] {A : Set X}
    {Q : Y → Prop} {R : X → Y → Prop}
    (h : ∀ x ∈ A, ∃ y, Q y ∧ ∀ᶠ z in 𝓝 x, z ∈ A → R z y) :
    ∃ T : Set Y, T.Countable ∧ (∀ y ∈ T, Q y) ∧ ∀ x ∈ A, ∃ y ∈ T, R x y := by
  classical
  choose g hg ht using fun x : A => h x.val x.property
  let U := fun x : A => {z : A | R z.val (g x)}
  have hu (x : A) : U x ∈ 𝓝 x := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually (ht x)] with z hz
    exact hz z.property
  obtain ⟨s,hs,hs'⟩ := LindelofSpace.elim_nhds_subcover U hu
  refine ⟨g '' s,hs.image g,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact hg x
  · intro x hx
    obtain ⟨z,hz,hez⟩ := mem_iUnion₂.mp (show (⟨x,hx⟩ : A) ∈ ⋃ z ∈ s, U z by rw [hs']; trivial)
    exact ⟨g z,mem_image_of_mem _ hz,hez⟩

private theorem countable_simple_graphs (ha : ∀ p ∈ S, AnalyticAt ℂ f p) :
    ∃ G : Set (ℂ → ℂ), G.Countable ∧
      ∀ p ∈ S, f p = 0 → fderiv ℂ f p (0,1) ≠ 0 →
        ∃ g ∈ G, AnalyticAt ℂ g p.1 ∧ p.2 = g p.1 := by
  let A := {p | p ∈ S ∧ f p = 0 ∧ fderiv ℂ f p (0,1) ≠ 0}
  let R := fun (p : ℂ × ℂ) (g : ℂ → ℂ) => AnalyticAt ℂ g p.1 ∧ p.2 = g p.1
  have h (p) (hp : p ∈ A) : ∃ g : ℂ → ℂ, True ∧ ∀ᶠ q in 𝓝 p, q ∈ A → R q g := by
    obtain ⟨g,hg,_,_,hu⟩ := root_germ (z := p.1) (w := p.2) (ha p hp.1) hp.2.1 hp.2.2
    refine ⟨g,trivial,?_⟩
    filter_upwards [hu,(continuous_fst.tendsto p).eventually hg.eventually_analyticAt]
      with q hq hq'
    exact fun hq₀ => ⟨hq',hq hq₀.2.1⟩
  obtain ⟨G,hG,_,he⟩ := countable_witness h
  exact ⟨G,hG,fun p hp hz hn => he p ⟨hp,hz,hn⟩⟩

/-- Countably many holomorphic graph germs suffice to cover all zeros
of a two-variable equation with nonzero plaque germs. -/
theorem countable_zero_graphs (ha : ∀ p ∈ S, AnalyticAt ℂ f p)
    (hn : ∀ p ∈ S, ¬ ((fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun _ => 0)) :
    ∃ G : Set (ℂ → ℂ), G.Countable ∧ ∀ p ∈ S, f p = 0 →
      ∃ g ∈ G, AnalyticAt ℂ g p.1 ∧ p.2 = g p.1 := by
  choose G hG he using fun n => countable_simple_graphs
    (fun p hp => plaqueJet_analytic n (ha p hp))
  refine ⟨⋃ n, G n,countable_iUnion hG,?_⟩
  intro p hp hz
  obtain ⟨n,h₁,h₂⟩ := plaqueJet_simple (ha p hp) (hn p hp) hz
  obtain ⟨g,hg,hg'⟩ := he n p hp h₁ h₂
  exact ⟨g,mem_iUnion.mpr ⟨n,hg⟩,hg'⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A bounded sine reparametrization keeps every argument in the
analytic neighborhood. The resulting C¹ curve is defined on all of ℝ
and already covers a relative neighborhood on the interval [0,1]. -/
private theorem real_germ_arc {h : ℂ → E} {z : ℂ} (ha : AnalyticAt ℂ h z) (hz : z.im = 0) :
    ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧
      ∀ᶠ y in 𝓝 z, y.im = 0 → h y ∈ γ '' Icc 0 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  let a := r / 2
  have ha' : 0 < a := half_pos hr
  let c := fun t : ℝ => z + ((a * Real.sin (Real.pi * (t - 1/2)) : ℝ) : ℂ)
  have hc (t : ℝ) : c t ∈ ball z r := by
    rw [mem_ball,dist_eq_norm]
    unfold c
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos ha']
    exact (mul_le_of_le_one_right ha'.le (Real.abs_sin_le_one _)).trans_lt (half_lt_self hr)
  have hd : ContDiff ℝ 1 c := contDiff_const.add
    (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_sin.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))))
  refine ⟨h ∘ c,contDiff_iff_contDiffAt.mpr (fun t =>
    ((hs _ (hc t)).contDiffAt.restrict_scalars ℝ).comp t hd.contDiffAt),?_⟩
  filter_upwards [(Complex.continuous_re.tendsto z).eventually
    (ball_mem_nhds z.re ha')] with y hy
  intro hy'
  have hlt : |y.re - z.re| < a := by simpa [Real.dist_eq] using hy
  let b := (y.re - z.re) / a
  have hb : |b| ≤ 1 := by
    unfold b
    rw [abs_div,abs_of_pos ha']
    exact (div_le_one ha').mpr hlt.le
  let t := Real.arcsin b / Real.pi + 1/2
  have ht : t ∈ Icc (0:ℝ) 1 := by
    have hu := (div_le_iff₀ Real.pi_pos).mpr (show Real.arcsin b ≤ 1/2 * Real.pi by
      linarith [Real.arcsin_le_pi_div_two b])
    have hl := (le_div_iff₀ Real.pi_pos).mpr (show -(1/2) * Real.pi ≤ Real.arcsin b by
      linarith [Real.neg_pi_div_two_le_arcsin b])
    unfold t
    exact ⟨by linarith,by linarith⟩
  have he : c t = y := by
    unfold c t
    rw [add_sub_cancel_right,mul_div_cancel₀ _ Real.pi_pos.ne',
      Real.sin_arcsin (abs_le.mp hb).1 (abs_le.mp hb).2]
    unfold b
    rw [mul_div_cancel₀ _ ha'.ne']
    exact Complex.ext (by simp) (by simp [hz,hy'])
  exact ⟨t,ht,by rw [Function.comp_apply,he]⟩

theorem countable_real_arcs (h : ℂ → E) :
    ∃ C : Set (ℝ → E), C.Countable ∧ (∀ γ ∈ C, ContDiff ℝ 1 γ) ∧
      ∀ z : ℂ, AnalyticAt ℂ h z → z.im = 0 → ∃ γ ∈ C, h z ∈ γ '' Icc 0 1 := by
  let A := {z : ℂ | AnalyticAt ℂ h z ∧ z.im = 0}
  have he (z) (hz : z ∈ A) :
      ∃ γ : ℝ → E, ContDiff ℝ 1 γ ∧ ∀ᶠ y in 𝓝 z, y ∈ A → h y ∈ γ '' Icc 0 1 := by
    obtain ⟨γ,hγ,he⟩ := real_germ_arc hz.1 hz.2
    exact ⟨γ,hγ,he.mono fun _ hy hy' => hy hy'.2⟩
  obtain ⟨C,hC,hd,hcov⟩ := countable_witness he
  exact ⟨C,hC,hd,fun z ha hz => hcov z ⟨ha,hz⟩⟩

/-- Project the real zeros through any holomorphic map on the chart.
The target can be the original lifted box or the dual vector of the
tangent line. The curves may overlap and may cover additional points. -/
theorem countable_zero_curves (ha : ∀ p ∈ S, AnalyticAt ℂ f p)
    (hn : ∀ p ∈ S, ¬ ((fun w => f (p.1,w)) =ᶠ[𝓝 p.2] fun _ => 0))
    {L : ℂ × ℂ → E} (hL : ∀ p ∈ S, AnalyticAt ℂ L p) :
    ∃ C : Set (ℝ → E), C.Countable ∧ (∀ γ ∈ C, ContDiff ℝ 1 γ) ∧
      ∀ p ∈ S, f p = 0 → p.1.im = 0 → ∃ γ ∈ C, L p ∈ γ '' Icc 0 1 := by
  obtain ⟨G,hG,hg⟩ := countable_zero_graphs ha hn
  choose C hC hd he using fun g : ℂ → ℂ => countable_real_arcs (fun z => L (z,g z))
  refine ⟨⋃ g ∈ G, C g,hG.biUnion (fun g _ => hC g),?_,?_⟩
  · intro γ hγ
    obtain ⟨g,_,hγ'⟩ := mem_iUnion₂.mp hγ
    exact hd g γ hγ'
  · intro p hp hz hr
    obtain ⟨g,hg₁,hg₂,hg₃⟩ := hg p hp hz
    have ha' : AnalyticAt ℂ (fun z => L (z,g z)) p.1 := by
      apply AnalyticAt.comp (g := L) (f := fun z => (z,g z)) _ (analyticAt_id.prod hg₂)
      change AnalyticAt ℂ L (p.1,g p.1)
      rw [← hg₃,Prod.mk.eta]
      exact hL p hp
    obtain ⟨γ,hγ,hγ'⟩ := he g p.1 ha' hr
    exact ⟨γ,mem_iUnion₂.mpr ⟨g,hg₁,hγ⟩,by rwa [← hg₃,Prod.mk.eta] at hγ'⟩

end Levi.ConePencil
