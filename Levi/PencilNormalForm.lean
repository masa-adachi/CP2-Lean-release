import Levi.PencilArcs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Levi.PencilResidue

/-!
# The fold at a real contact of the pencil

Section 8, equation (14). The analytic division step below telescopes
the terms of a convergent multilinear series one coordinate at a time.
This keeps the quotient jointly holomorphic in both variables.
-/

noncomputable section
namespace Levi.ConePencil

open Filter Topology
open scoped NNReal ENNReal

/-- The vertical holomorphic derivative. -/
def contactW (v : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := fderiv ℂ v p (0,1)

namespace ContactDivision
open ContinuousMultilinearMap

abbrev E := ℂ × ℂ

private def cut : E →L[ℂ] E :=
  (ContinuousLinearMap.inl ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)

private def pick {n : ℕ} (i j : Fin (n+1)) : E →L[ℂ] E :=
  if j.val < i.val then cut else ContinuousLinearMap.id ℂ E

private def slot {n : ℕ} (T : E[×(n+1)]→L[ℂ] ℂ) (i : Fin (n+1)) : E[×n]→L[ℂ] ℂ :=
  (domDomCongr (Equiv.swap i 0) (T.compContinuousLinearMap (pick i))).curryLeft (0,1)

private theorem slot_norm {n : ℕ} (T : E[×(n+1)]→L[ℂ] ℂ) (i : Fin (n+1)) :
    ‖slot T i‖ ≤ ‖T‖ := by
  unfold slot
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [curryLeft_norm,norm_domDomCongr,show ‖((0,1) : E)‖ = 1 by simp [Prod.norm_def],mul_one]
  apply (norm_compContinuousLinearMap_le _ _).trans
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) ?_
  intro j _
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  unfold pick
  split
  · change ‖((p.1,0) : E)‖ ≤ 1 * ‖p‖
    simp [Prod.norm_def]
  · simp

private def seqAt {n : ℕ} (p : E) (k : ℕ) (j : Fin (n+1)) :=
  if j.val < k then cut p else p

private theorem slot_apply {n : ℕ} (T : E[×(n+1)]→L[ℂ] ℂ) (i : Fin (n+1)) (p : E) :
    slot T i (fun _ => p) = T (Function.update (seqAt p i.val) i (0,1)) := by
  rw [slot,curryLeft_apply,domDomCongr_apply,compContinuousLinearMap_apply]
  congr 1
  funext j
  by_cases h : j = i
  · subst j
    simp [pick]
  · have he : Equiv.swap i 0 j ≠ 0 := by simpa [Equiv.swap_apply_eq_iff] using h
    obtain ⟨k,hk⟩ := Fin.exists_succ_eq_of_ne_zero he
    rw [← hk,Fin.cons_succ,Function.update_of_ne h]
    unfold pick seqAt
    split <;> rfl

private theorem slot_diff {n : ℕ} (T : E[×(n+1)]→L[ℂ] ℂ) (i : Fin (n+1)) (p : E) :
    p.2 * slot T i (fun _ => p) = T (seqAt p i.val) - T (seqAt p (i.val+1)) := by
  have hp : p.2 • ((0,1) : E) = p - cut p := by
    change p.2 • ((0,1) : E) = p - (p.1,0)
    ext <;> simp
  have h₀ : Function.update (seqAt p i.val) i p = seqAt p i.val := by
    funext j
    by_cases h : j = i
    · subst j; simp [seqAt]
    · rw [Function.update_of_ne h]
  have h₁ : Function.update (seqAt p i.val) i (cut p) = seqAt p (i.val + 1) := by
    funext j
    by_cases h : j = i
    · subst j; simp [seqAt]
    · rw [Function.update_of_ne h]
      simp only [seqAt,show j.val < i.val + 1 ↔ j.val < i.val by omega]
  rw [slot_apply,← smul_eq_mul,← map_update_smul,hp,map_update_sub,h₀,h₁]

private def divided (P : FormalMultilinearSeries ℂ E ℂ) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ∑ i : Fin (n+1), slot (P (n+1)) i

private theorem divided_apply (P : FormalMultilinearSeries ℂ E ℂ) (n : ℕ) (p : E) :
    p.2 * divided P n (fun _ => p) =
      P (n+1) (fun _ => p) - P (n+1) (fun _ => cut p) := by
  let f : ℕ → ℂ := fun k => P (n+1) (seqAt p k)
  rw [divided,sum_apply,Finset.mul_sum]
  simp_rw [slot_diff]
  change ∑ i : Fin (n+1), (f i.val - f (i.val+1)) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => f k - f (k+1)), Finset.sum_range_sub']
  have h₀ : @seqAt n p 0 = fun _ => p := by funext j; simp [seqAt]
  have h₁ : @seqAt n p (n+1) = fun _ => cut p := by funext j; simp [seqAt,j.isLt]
  simp only [f,h₀,h₁]

private theorem divided_pos (P : FormalMultilinearSeries ℂ E ℂ) (hP : 0 < P.radius) :
    0 < (divided P).radius := by
  obtain ⟨C,r,hC,hr,hb⟩ := P.le_mul_pow_of_radius_pos hP
  let s : ℝ≥0 := ⟨(2*r)⁻¹, by positivity⟩
  have hs : 0 < s := by change 0 < (2*r)⁻¹; positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr hs)
  apply (divided P).le_radius_of_bound (C * r)
  intro n
  have hn : ‖divided P n‖ ≤ (2:ℝ)^n * (C * r^(n+1)) := by
    unfold divided
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin (n+1), C * r^(n+1) :=
        Finset.sum_le_sum fun i _ => (slot_norm _ i).trans (hb _)
      _ = ↑(n+1 : ℕ) * (C * r^(n+1)) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.lt_two_pow_self (n := n))
        (by positivity)
  refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (s : ℝ) ^ n)).trans_eq ?_
  change 2 ^ n * (C * r ^ (n+1)) * ((2*r)⁻¹) ^ n = C * r
  rw [pow_succ,inv_pow,mul_pow]
  field_simp
  ring

/-- Joint analytic division along the horizontal axis. -/
theorem divide {v : E → ℂ} (h : AnalyticAt ℂ v 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ p in 𝓝 (0 : E),
      v p - v (p.1,0) = p.2 * g p := by
  obtain ⟨P,hP⟩ := h
  have hd := (divided P).hasFPowerSeriesOnBall (divided_pos P hP.radius_pos)
  have hc : Tendsto cut (𝓝 0) (𝓝 0) := by simpa using cut.continuous.tendsto 0
  refine ⟨_,⟨_,_,hd⟩,?_⟩
  filter_upwards [hP.eventually_hasSum,hc.eventually hP.eventually_hasSum,
    hd.eventually_hasSum] with p hp hq hg
  rw [zero_add] at hp hq hg
  have he : (fun _ : Fin 0 => p) = (fun _ : Fin 0 => cut p) := by funext i; exact i.elim0
  have hs := (hasSum_nat_add_iff' 1).mpr (hp.sub hq)
  simp only [Finset.sum_range_one,he,sub_self,sub_zero] at hs
  have hm := hg.mul_left p.2
  simp_rw [divided_apply] at hm
  exact hs.unique hm

/-- Division along the moving critical section. -/
theorem divide_graph {v : E → ℂ} {σ : ℂ → ℂ} (hv : AnalyticAt ℂ v 0)
    (hσ : AnalyticAt ℂ σ 0) (h₀ : σ 0 = 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ p in 𝓝 (0 : E),
      v p = v (p.1,σ p.1) + (p.2 - σ p.1) * g p := by
  let a := fun p : E => (p.1,p.2 + σ p.1)
  let b := fun p : E => (p.1,p.2 - σ p.1)
  have ha : AnalyticAt ℂ a 0 := analyticAt_fst.prod (analyticAt_snd.add (hσ.comp (f := fun x : E => x.1) (analyticAt_fst (p := (0:E)))))
  have hb : AnalyticAt ℂ b 0 := analyticAt_fst.prod (analyticAt_snd.sub (hσ.comp (f := fun x : E => x.1) (analyticAt_fst (p := (0:E)))))
  have ha₀ : a 0 = 0 := by simp [a,h₀]
  have hb₀ : b 0 = 0 := by simp [b,h₀]
  obtain ⟨g,hg,he⟩ := divide ((show AnalyticAt ℂ v (a 0) by rwa [ha₀]).comp ha)
  refine ⟨g ∘ b,(show AnalyticAt ℂ g (b 0) by rwa [hb₀]).comp hb,?_⟩
  have ht : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb₀] using hb.continuousAt.tendsto
  filter_upwards [ht.eventually he] with p hp
  simp only [Function.comp_apply,a,b,sub_add_cancel,zero_add,Prod.mk.eta] at hp
  exact sub_eq_iff_eq_add'.mp hp

theorem analyticW {v : E → ℂ} {p : E} (h : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (contactW v) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : E)).analyticAt _).comp h.fderiv

private theorem alongFirst {f : ℂ → ℂ} {p : E} (h : AnalyticAt ℂ f p.1) :
    contactW (fun z => f z.1) p = 0 := by
  have hd := h.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst
  change fderiv ℂ (f ∘ Prod.fst) p (0,1) = 0
  rw [hd.fderiv]
  exact map_zero (fderiv ℂ f p.1)

private theorem vertical_product {g : E → ℂ} {σ : ℂ → ℂ} {p : E}
    (hg : AnalyticAt ℂ g p) (hσ : AnalyticAt ℂ σ p.1) :
    contactW (fun z => (z.2 - σ z.1) * g z) p =
      g p + (p.2 - σ p.1) * contactW g p := by
  have hs := hσ.differentiableAt.hasFDerivAt.comp p hasFDerivAt_fst
  have hd := (hasFDerivAt_snd.sub hs).mul hg.differentiableAt.hasFDerivAt
  change fderiv ℂ (fun z => (z.2 - (σ ∘ Prod.fst) z) * g z) p (0,1) = _
  rw [hd.fderiv]
  simp [contactW,add_comm]

private theorem equationW {v g : E → ℂ} {σ : ℂ → ℂ} (hv : AnalyticAt ℂ v 0)
    (hg : AnalyticAt ℂ g 0) (hσ : AnalyticAt ℂ σ 0) (h₀ : σ 0 = 0)
    (he : ∀ᶠ p in 𝓝 (0 : E), v p = v (p.1,σ p.1) + (p.2 - σ p.1) * g p) :
    ∀ᶠ p in 𝓝 (0 : E), contactW v p = g p + (p.2 - σ p.1) * contactW g p := by
  let q (z : ℂ) := v (z,σ z)
  have hq : AnalyticAt ℂ q 0 :=
    (show AnalyticAt ℂ v (0,σ 0) by rw [h₀]; exact hv).comp (f := fun z : ℂ => (z,σ z)) (analyticAt_id.prod hσ)
  have hf : Tendsto Prod.fst (𝓝 (0 : E)) (𝓝 0) := continuous_fst.tendsto _
  have h : v =ᶠ[𝓝 0] fun z => q z.1 + (z.2 - σ z.1) * g z := he
  filter_upwards [h.eventuallyEq_nhds,hg.eventually_analyticAt,
    hf.eventually hσ.eventually_analyticAt,hf.eventually hq.eventually_analyticAt]
      with p hp hgp hsp hqp
  have h₁ : DifferentiableAt ℂ (fun z : E => q z.1) p := (hqp.comp analyticAt_fst).differentiableAt
  have h₂ : DifferentiableAt ℂ (fun z : E => (z.2 - σ z.1) * g z) p :=
    ((analyticAt_snd.sub (hsp.comp analyticAt_fst)).mul hgp).differentiableAt
  unfold contactW
  rw [hp.fderiv_eq,fderiv_add h₁ h₂,ContinuousLinearMap.add_apply]
  exact (congrArg₂ (· + ·) (alongFirst hqp) (vertical_product hgp hsp)).trans (zero_add _)

/-- The quadratic term after moving the critical section to zero. -/
theorem square_factor {v : E → ℂ} {σ : ℂ → ℂ} (hv : AnalyticAt ℂ v 0)
    (hσ : AnalyticAt ℂ σ 0) (h₀ : σ 0 = 0)
    (hc : ∀ᶠ z in 𝓝 (0 : ℂ), contactW v (z,σ z) = 0) :
    ∃ k : E → ℂ, AnalyticAt ℂ k 0 ∧ contactW (contactW v) 0 = 2 * k 0 ∧
      ∀ᶠ p in 𝓝 (0 : E), v p = v (p.1,σ p.1) + (p.2 - σ p.1) ^ 2 * k p := by
  obtain ⟨g,hg,he⟩ := divide_graph hv hσ h₀
  obtain ⟨k,hk,hk'⟩ := divide_graph hg hσ h₀
  have h₁ := equationW hv hg hσ h₀ he
  have h₂ := equationW hg hk hσ h₀ hk'
  have hz : Tendsto (fun z => (z,σ z)) (𝓝 0) (𝓝 (0 : E)) := by
    have h : (0,σ 0) = (0 : E) := Prod.ext rfl h₀
    rw [← h]
    exact (analyticAt_id.prod hσ).continuousAt.tendsto
  have hg₀ : ∀ᶠ z in 𝓝 (0 : ℂ), g (z,σ z) = 0 := by
    filter_upwards [hc,hz.eventually h₁] with z hz₀ h
    simpa [hz₀] using h.symm
  have hfg : contactW g 0 = k 0 := by
    simpa [h₀] using h₂.self_of_nhds
  refine ⟨k,hk,?_,?_⟩
  · have h : contactW v =ᶠ[𝓝 0] fun p => g p + (p.2 - σ p.1) * contactW g p := h₁
    have hd : DifferentiableAt ℂ (fun p : E => (p.2 - σ p.1) * contactW g p) 0 :=
      ((analyticAt_snd.sub (hσ.comp (f := fun x : E => x.1) (analyticAt_fst (p := (0:E))))).mul
        (analyticW hg)).differentiableAt
    change fderiv ℂ (contactW v) 0 (0,1) = _
    rw [h.fderiv_eq,fderiv_add hg.differentiableAt hd,ContinuousLinearMap.add_apply]
    change contactW g 0 + contactW (fun p => (p.2 - σ p.1) * contactW g p) 0 = _
    rw [vertical_product (analyticW hg) hσ]
    simp [h₀,hfg,two_mul]
  · have hf : Tendsto Prod.fst (𝓝 (0 : E)) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [he,hk',hf.eventually hg₀] with p hp hk₁ hg₁
    rw [hp,hk₁,hg₁]
    ring

private theorem unit_root {k : E → ℂ} (hk : AnalyticAt ℂ k 0) (hn : k 0 ≠ 0) :
    ∃ g : E → ℂ, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 (0 : E), g p ^ 2 = k p := by
  have hl : AnalyticAt ℂ Complex.log 1 := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane] with z hz
    exact differentiableAt_id.clog hz
  let a : E → ℂ := fun p => k p / k 0
  have h₀ : a 0 = 1 := div_self hn
  have ha : AnalyticAt ℂ a 0 := hk.div analyticAt_const hn
  have hlog : AnalyticAt ℂ (Complex.log ∘ a) 0 :=
    (show AnalyticAt ℂ Complex.log (a 0) by rwa [h₀]).comp ha
  let b := fun p => (Complex.log (a p) + Complex.log (k 0)) / 2
  have hb : AnalyticAt ℂ b 0 := (hlog.add analyticAt_const).div analyticAt_const two_ne_zero
  refine ⟨Complex.exp ∘ b,hb.cexp,Complex.exp_ne_zero _,?_⟩
  filter_upwards [hk.continuousAt.eventually_ne hn] with p hp
  rw [Function.comp_apply,pow_two,← Complex.exp_add,show b p + b p =
    Complex.log (a p) + Complex.log (k 0) by unfold b; ring,Complex.exp_add,
    Complex.exp_log (show a p ≠ 0 from div_ne_zero hp hn),Complex.exp_log hn]
  exact div_mul_cancel₀ _ hn

private theorem fiber_chart {ξ : E → ℂ} (h : AnalyticAt ℂ ξ 0) (h₀ : ξ 0 = 0)
    (hn : contactW ξ 0 ≠ 0) :
    ∃ e : PartialHomeomorph E E, 0 ∈ e.source ∧ (∀ p : E, e p = (p.1,ξ p)) ∧
      AnalyticAt ℂ (⇑e) 0 ∧ AnalyticAt ℂ (⇑e.symm) 0 := by
  let F (p : E) := (p.1,ξ p)
  have hF : AnalyticAt ℂ F 0 := analyticAt_fst.prod h
  have he : F 0 = 0 := Prod.ext rfl h₀
  have hker (v : E) (hzero : fderiv ℂ F 0 v = 0) : v = 0 := by
    rw [show fderiv ℂ F 0 = _ from (hasFDerivAt_fst.prodMk h.differentiableAt.hasFDerivAt).fderiv]
      at hzero
    have hv₁ : v.1 = 0 := congrArg Prod.fst hzero
    have hv₂ : fderiv ℂ ξ 0 v = 0 := congrArg Prod.snd hzero
    have hs : v.2 • ((0,1) : E) = v := by apply Prod.ext <;> simp [hv₁]
    rw [← hs,map_smul,smul_eq_mul] at hv₂
    exact Prod.ext hv₁ ((mul_eq_zero.mp hv₂).resolve_right hn)
  have hi : Function.Injective (fderiv ℂ F 0).toLinearMap := by
    intro p q hpq
    exact sub_eq_zero.mp (hker _ (by rw [map_sub]; exact sub_eq_zero.mpr hpq))
  let L := (LinearEquiv.ofBijective (fderiv ℂ F 0).toLinearMap
    ⟨hi,LinearMap.surjective_of_injective hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt F (L : E →L[ℂ] E) 0 := hF.hasStrictFDerivAt
  let e := hs.toPartialHomeomorph F
  have hp : 0 ∈ e.source := hs.mem_toPartialHomeomorph_source
  have hg : AnalyticAt ℂ (⇑e.symm) (F 0) := e.analyticAt_symm' (i := L) hp hF rfl
  rw [he] at hg
  exact ⟨e,hp,fun _ => rfl,hF,hg⟩

end ContactDivision

/-- A fiber-preserving biholomorphic germ at a fold. The section σ
parametrizes exactly the critical locus near the origin. -/
structure ContactChart (v : ℂ × ℂ → ℂ) where
  σ : ℂ → ℂ
  section_hol : AnalyticAt ℂ σ 0
  section_zero : σ 0 = 0
  critical : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), contactW v p = 0 ↔ p.2 = σ p.1
  q : ℂ → ℂ
  q_hol : AnalyticAt ℂ q 0
  q_value : ∀ z, q z = v (z,σ z)
  q_deriv : deriv q 0 = fderiv ℂ v 0 (1,0)
  regular : deriv q 0 ≠ 0
  e : PartialHomeomorph (ℂ × ℂ) (ℂ × ℂ)
  source : 0 ∈ e.source
  origin : e 0 = 0
  forward : AnalyticAt ℂ (⇑e) 0
  inverse : AnalyticAt ℂ (⇑e.symm) 0
  base : ∀ p, (e p).1 = p.1
  section_image : ∀ z, e (z,σ z) = (z,0)
  vertical : contactW (fun p => (e p).2) 0 ≠ 0
  equation : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), v p = q p.1 + (e p).2 ^ 2

open ContactDivision in
/-- The parametric, holomorphic Morse lemma in one fiber variable.
The assumptions are the first and second derivative tests at one point.
No square root, critical section or chart is required as input. -/
theorem normal_form {v : ℂ × ℂ → ℂ} (h : AnalyticAt ℂ v 0)
    (hc : contactW v 0 = 0) (hs : contactW (contactW v) 0 ≠ 0)
    (hb : fderiv ℂ v 0 (1,0) ≠ 0) : Nonempty (ContactChart v) := by
  obtain ⟨σ,hσ,h₀,hr,hu⟩ := simple_branch (analyticW h) hc hs
  obtain ⟨k,hk,hd,he⟩ := square_factor h hσ h₀ hr
  have hn : k 0 ≠ 0 := right_ne_zero_of_mul (hd ▸ hs)
  obtain ⟨g,hg,hg₀,hsq⟩ := unit_root hk hn
  let ξ (p : E) := (p.2 - σ p.1) * g p
  have hξ : AnalyticAt ℂ ξ 0 :=
    (analyticAt_snd.sub (hσ.comp (f := fun x : E => x.1) (analyticAt_fst (p := (0:E))))).mul hg
  have hξ₀ : ξ 0 = 0 := by simp [ξ,h₀]
  have hξ' : contactW ξ 0 ≠ 0 := by
    unfold ξ
    rw [vertical_product hg hσ]
    simpa [h₀] using hg₀
  obtain ⟨e,hp,het,hf,hi⟩ := fiber_chart hξ hξ₀ hξ'
  let q (z : ℂ) := v (z,σ z)
  have hq : AnalyticAt ℂ q 0 :=
    (show AnalyticAt ℂ v (0,σ 0) by rw [h₀]; exact h).comp
      (f := fun z : ℂ => (z,σ z)) (analyticAt_id.prod hσ)
  have hq' : deriv q 0 = fderiv ℂ v 0 (1,0) := by
    have hγ : HasDerivAt (fun z : ℂ => (z,σ z)) (1,deriv σ 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).prodMk hσ.differentiableAt.hasDerivAt
    have hdq : HasDerivAt q (fderiv ℂ v 0 (1,deriv σ 0)) 0 :=
      h.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ
        (show (0 : E) = (0,σ 0) from Prod.ext rfl h₀.symm)
    unfold contactW at hc
    rw [hdq.deriv,show ((1,deriv σ 0) : E) =
      ((1,0) : E) + deriv σ 0 • ((0,1) : E) by simp,map_add,map_smul,hc,smul_zero,add_zero]
  refine ⟨⟨σ,hσ,h₀,?_,q,hq,fun _ => rfl,hq',hq'.symm ▸ hb,e,hp,?_,hf,hi,
    fun p => by rw [het],?_,?_,?_⟩⟩
  · have ht : Tendsto Prod.fst (𝓝 (0 : E)) (𝓝 0) := continuous_fst.tendsto _
    filter_upwards [hu,ht.eventually hr] with p hx hy
    refine ⟨hx,fun hp' => ?_⟩
    rwa [← hp',Prod.mk.eta] at hy
  · exact (het 0).trans (Prod.ext rfl hξ₀)
  · intro z
    rw [het]
    simp [ξ]
  · have hfun : (fun p => (e p).2) = ξ := funext fun p => congrArg Prod.snd (het p)
    rwa [hfun]
  · filter_upwards [he,hsq] with p h₁ h₂
    rw [h₁,het]
    simp only [q,ξ,mul_pow,h₂]

namespace ContactChart

variable {v : ℂ × ℂ → ℂ} (A : ContactChart v)

theorem q_zero : A.q 0 = v 0 := by
  rw [A.q_value,A.section_zero]
  rfl

theorem target : 0 ∈ A.e.target := A.origin ▸ A.e.map_source A.source

theorem inverse_zero : A.e.symm 0 = 0 := by
  simpa only [A.origin] using A.e.left_inv A.source

/-- Equation (14) expressed in the new coordinates. -/
theorem equation_14 : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ),
    (A.e.symm p).1 = p.1 ∧ v (A.e.symm p) = A.q p.1 + p.2 ^ 2 := by
  have ht : Tendsto A.e.symm (𝓝 0) (𝓝 0) := by
    simpa only [A.inverse_zero] using A.inverse.continuousAt.tendsto
  filter_upwards [ht.eventually A.equation,A.e.eventually_right_inverse A.target]
    with p hu hp
  have h₁ : (A.e.symm p).1 = p.1 := (A.base _).symm.trans (congrArg Prod.fst hp)
  exact ⟨h₁,by rw [hu,hp,h₁]⟩


open Set Metric

/-- A fixed radius works for all parameters close to the contact, even
for the entire inverse image of the closed disc in the normal form. -/
theorem uniform_patch (h₀ : v 0 = 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ z in 𝓝 (0 : ℂ), ‖A.q z‖ < R / 4 ∧
      IsCompact {ξ : ℂ | ‖A.q z + ξ ^ 2‖ ≤ R} ∧
      ∀ ξ : ℂ, ‖A.q z + ξ ^ 2‖ ≤ R →
        (z,ξ) ∈ A.e.target ∧ AnalyticAt ℂ (⇑A.e.symm) (z,ξ) ∧
        (A.e.symm (z,ξ)).1 = z ∧ v (A.e.symm (z,ξ)) = A.q z + ξ ^ 2 := by
  have he := inter_mem (A.e.open_target.mem_nhds A.target)
    (A.inverse.eventually_analyticAt.and A.equation_14)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  let R := r ^ 2 / 4
  have hR : 0 < R := by unfold R; positivity
  have ht : Tendsto A.q (𝓝 0) (𝓝 0) := by
    simpa only [A.q_zero,h₀] using A.q_hol.continuousAt.tendsto
  refine ⟨R,hR,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hr,ht.eventually (ball_mem_nhds (0:ℂ)
    (by positivity : 0 < R / 4))] with z hz hq
  have hq' : ‖A.q z‖ < R / 4 := by simpa using hq
  have hz' : ‖z‖ < r := by simpa using hz
  have hb (ξ : ℂ) (hξ : ‖A.q z + ξ ^ 2‖ ≤ R) : ‖ξ‖ < r := by
    have h := norm_sub_le (A.q z + ξ ^ 2) (A.q z)
    rw [add_sub_cancel_left,norm_pow] at h
    unfold R at *
    nlinarith
  refine ⟨hq',?_,?_⟩
  · refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset
      (isClosed_le (continuous_const.add (continuous_id.pow 2)).norm continuous_const) ?_
    intro ξ hξ
    exact (mem_closedBall.mpr (by rw [dist_zero_right]; exact (hb ξ hξ).le))
  · intro ξ hξ
    exact hs (show (z,ξ) ∈ ball (0 : ℂ × ℂ) r by
      rw [mem_ball,dist_zero_right,Prod.norm_def]
      exact max_lt hz' (hb ξ hξ))

/-- The critical value provides a local holomorphic coordinate on the base. -/
theorem base_inverse :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g (A.q 0) ∧ g (A.q 0) = 0 ∧
      HasDerivAt g (deriv A.q 0)⁻¹ (A.q 0) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), g (A.q z) = z) ∧
      (∀ᶠ t in 𝓝 (A.q 0), A.q (g t) = t) := by
  have hs : HasStrictDerivAt A.q (deriv A.q 0) 0 :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (A.q_hol.eventually_analyticAt.mono fun _ hz => hz.differentiableAt.hasDerivAt)
      A.q_hol.deriv.continuousAt
  have hf := hs.hasStrictFDerivAt_equiv A.regular
  let g := hs.localInverse A.q (deriv A.q 0) 0 A.regular
  have ha : AnalyticAt ℂ g (A.q 0) :=
    (hf.toPartialHomeomorph A.q).analyticAt_symm' hf.mem_toPartialHomeomorph_source
      A.q_hol hf.hasFDerivAt.fderiv
  exact ⟨g,ha,hf.localInverse_apply_image,(hs.to_localInverse A.regular).hasDerivAt,
    hf.eventually_left_inverse,hf.eventually_right_inverse⟩

/-- A compact real-analytic arc describes exactly the germ of the
projected contact locus. The arc is supplied in the format for §10. -/
theorem projected_arc (h₀ : (v 0).im = 0) :
    ∃ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc 0 1) ∧ γ (1/2) = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), (A.q z).im = 0 ↔ z ∈ γ '' Icc 0 1 := by
  obtain ⟨g,hg,hg₀,_,hl,hr⟩ := A.base_inverse
  obtain ⟨r,hr₀,hs⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and hr)
  let c : ℝ → ℂ := fun t => A.q 0 + ((r * (t - 1/2) : ℝ) : ℂ)
  have hc (t : ℝ) (ht : t ∈ Icc 0 1) : c t ∈ ball (A.q 0) r := by
    rw [mem_ball,dist_eq_norm]
    unfold c
    rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  have hc' : ContDiff ℝ 1 c := contDiff_const.add
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have he : (A.q 0).im = 0 := by rw [A.q_zero,h₀]
  refine ⟨g ∘ c,?_,by simp [c,hg₀],?_⟩
  · intro t ht
    exact (((hs (hc t ht)).1.contDiffAt.restrict_scalars ℝ).comp t
      hc'.contDiffAt).contDiffWithinAt
  · have ht : Tendsto (fun z => (A.q z).re - (A.q 0).re) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using
        ((Complex.continuous_re.tendsto _).comp A.q_hol.continuousAt.tendsto).sub_const (A.q 0).re
    filter_upwards [hl,ht.eventually (ball_mem_nhds (0:ℝ) (half_pos hr₀))] with z hz hb
    constructor
    · intro hz'
      have hb' : |(A.q z).re - (A.q 0).re| < r / 2 := by simpa [Real.dist_eq] using hb
      let t := ((A.q z).re - (A.q 0).re) / r + 1/2
      have ht' : t ∈ Icc (0:ℝ) 1 := by
        have hu := (div_lt_iff₀ hr₀).mpr (show (A.q z).re - (A.q 0).re < 1/2 * r by
          linarith [(abs_lt.mp hb').2])
        have hd := (lt_div_iff₀ hr₀).mpr (show -(1/2) * r < (A.q z).re - (A.q 0).re by
          linarith [(abs_lt.mp hb').1])
        unfold t
        exact ⟨by linarith,by linarith⟩
      have he' : c t = A.q z := by
        unfold c t
        rw [add_sub_cancel_right,mul_div_cancel₀ _ hr₀.ne']
        exact Complex.ext (by simp) (by simp [he,hz'])
      exact ⟨t,ht',by rw [Function.comp_apply,he',hz]⟩
    · rintro ⟨t,ht',rfl⟩
      rw [Function.comp_apply,(hs (hc t ht')).2]
      simp [c,he]

include A in
theorem thin_critical (h₀ : (v 0).im = 0) :
    ∃ U ∈ 𝓝 (0 : ℂ × ℂ), Thin (Prod.fst ''
      {p | p ∈ U ∧ contactW v p = 0 ∧ (v p).im = 0}) := by
  obtain ⟨γ,hγ,_,he⟩ := A.projected_arc h₀
  have ht : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := continuous_fst.tendsto _
  refine ⟨_,A.critical.and (ht.eventually he),(Thin.of_contDiffOn hγ).mono ?_⟩
  rintro _ ⟨p,⟨⟨h₁,h₂⟩,hc,hp⟩,rfl⟩
  have hs := h₁.mp hc
  apply h₂.mp
  rw [A.q_value,← hs,Prod.mk.eta]
  exact hp

end ContactChart

open Set

/-- Here X is the set of real contacts with its induced topology.
The map c records centered (base, fiber) coordinates on this set.
The local first integral is allowed to depend on the chosen point. -/
def RealContactAt {X : Type*} [TopologicalSpace X] (π : X → ℂ) (x : X) : Prop :=
  ∃ (c : X → ℂ × ℂ) (v : ℂ × ℂ → ℂ), ContinuousAt c x ∧ c x = 0 ∧
    AnalyticAt ℂ v 0 ∧ contactW v 0 = 0 ∧ contactW (contactW v) 0 ≠ 0 ∧
    fderiv ℂ v 0 (1,0) ≠ 0 ∧
    ∀ᶠ y in 𝓝 x, π y = π x + (c y).1 ∧ contactW v (c y) = 0 ∧ (v (c y)).im = 0

theorem RealContactAt.cover {X : Type*} [TopologicalSpace X] {π : X → ℂ} {x : X}
    (h : RealContactAt π x) :
    ∃ γ : ℝ → ℂ, ContDiffOn ℝ 1 γ (Icc 0 1) ∧ ∀ᶠ y in 𝓝 x, π y ∈ γ '' Icc 0 1 := by
  obtain ⟨c,v,hc,h₀,ha,h₁,h₂,h₃,he⟩ := h
  obtain ⟨A⟩ := normal_form ha h₁ h₂ h₃
  have ht : Tendsto c (𝓝 x) (𝓝 0) := h₀ ▸ hc.tendsto
  have hm : (v 0).im = 0 := by simpa only [h₀] using he.self_of_nhds.2.2
  obtain ⟨γ,hγ,_,harc⟩ := A.projected_arc hm
  refine ⟨fun t => π x + γ t,contDiffOn_const.add hγ,?_⟩
  have hf : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [he,ht.eventually A.critical,ht.eventually (hf.eventually harc)]
    with y hy hcrit hp
  have hq : (A.q (c y).1).im = 0 := by
    rw [A.q_value,← hcrit.mp hy.2.1,Prod.mk.eta]
    exact hy.2.2
  obtain ⟨t,ht',he'⟩ := hp.mp hq
  exact ⟨t,ht',by dsimp only; rw [he',hy.1]⟩

/-- Compactness yields the finite arc cover used in the global Stokes
argument. No injectivity of the projection or transversality of its
self-intersections is needed. -/
theorem compact_contact_arcs {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : X → ℂ) (h : ∀ x, RealContactAt π x) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → ℂ), (∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1)) ∧
      range π ⊆ ⋃ i, γ i '' Icc 0 1 := by
  classical
  choose γ hγ hloc using fun x => (h x).cover
  let U := fun x => {y | π y ∈ γ x '' Icc 0 1}
  obtain ⟨t,ht⟩ := isCompact_univ.elim_nhds_subcover U (fun x _ => hloc x)
  let e := Fintype.equivFin (↥t)
  refine ⟨_,fun i => γ (e.symm i).val,fun i => hγ _,?_⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (ht.2 (mem_univ y))
  exact mem_iUnion.mpr ⟨e ⟨x,hx⟩,by dsimp only; rw [e.symm_apply_apply]; exact hy⟩

theorem thin_contacts {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (π : X → ℂ) (h : ∀ x, RealContactAt π x) : Thin (range π) := by
  obtain ⟨n,γ,hγ,hs⟩ := compact_contact_arcs π h
  exact (Thin.finite_iUnion (fun i : Fin n => Thin.of_contDiffOn (hγ i))).mono hs

end Levi.ConePencil
