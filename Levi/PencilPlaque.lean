import Levi.PencilGeneric

/-!
# Inflections of a projective plaque

Along a holomorphic lift x of an immersed plaque we contract the conormal
derivative in direction x' with x'. If this contraction vanished on a
whole germ, then every initially tangent vector would stay tangent by a
linear scalar ODE. The projective plaque would lie in one line and give
infinitely many tangencies there. This would make the line invariant.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Asymptotics

variable {d : ℕ} {F : Form d} {x : ℂ → Vec} {a : ℂ}

def plaqueInflection (F : Form d) (x : ℂ → Vec) (z : ℂ) :=
  firstJet F (x z) (deriv x z) (deriv x z)

theorem firstJet_hom (F : Form d) (c : ℂ) (x y u : Vec) :
    firstJet F (c • x) y u = c ^ d * firstJet F x y u := by
  simp only [firstJet,← gauss_deriv_apply,gauss_deriv_hom,Pi.smul_apply,smul_eq_mul,
    Finset.mul_sum,mul_assoc]

theorem plaqueInflection_zero {v : Vec} (hr : F.A (x a) ≠ 0)
    (hf : LineFrame (tangentLine F (x a)) (x a) (deriv x a))
    (hv : LineFrame (tangentLine F (x a)) (x a) v)
    (hz : firstJet F (x a) v v = 0) : plaqueInflection F x a = 0 := by
  by_contra hne
  exact simple_of_gauss_injective hv hr (gauss_injective_of_simple hf hr hne) hz

theorem plaqueInflection_analytic (F : Form d) {L : ℂ × ℂ → Vec} {p : ℂ × ℂ}
    (hL : AnalyticAt ℂ L p) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => plaqueInflection F (fun z => L (q.1,z)) q.2) p := by
  let y (q : ℂ × ℂ) := deriv (fun z => L (q.1,z)) q.2
  have hy : AnalyticAt ℂ y p := by
    have h : AnalyticAt ℂ (fun q => fderiv ℂ L q (0,1)) p :=
      ((ContinuousLinearMap.apply ℂ Vec ((0,1) : ℂ × ℂ)).analyticAt _).comp hL.fderiv
    apply h.congr
    filter_upwards [hL.eventually_analyticAt] with q hq
    exact (hq.differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv.symm
  have hj (j : Fin 3) : AnalyticAt ℂ (fun q => y q j) p :=
    ((ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt _).comp hy
  change AnalyticAt ℂ (fun q => firstJet F (L q) (y q) (y q)) p
  simp only [firstJet,grad_apply]
  apply Finset.analyticAt_sum
  intro i _
  apply AnalyticAt.mul _ (hj i)
  apply Finset.analyticAt_sum
  intro j _
  exact ((grad_analytic (F.analytic i (L p)) j).comp hL).mul (hj j)

private theorem jet_proportional {v w u : Vec} (hf : LineFrame (tangentLine F v) v w)
    (hz : firstJet F v w w = 0) (hu : pairing F v u ≠ 0) (y : Vec) :
    firstJet F v w y = firstJet F v w u / pairing F v u * pairing F v y := by
  let c := -(pairing F v y / pairing F v u)
  have ht : tangentLine F v ((1:ℂ) • y + c • u) = 0 := by
    rw [tangentLine_apply,one_smul,pairing_add,pairing_smul]
    unfold c
    rw [neg_mul,div_mul_cancel₀ _ hu,add_neg_cancel]
  obtain ⟨s,t,he⟩ := hf.span ht
  have hj (a b : ℂ) (x y : Vec) :
      firstJet F v w (a • x + b • y) = a * firstJet F v w x + b * firstJet F v w y := by
    simp only [firstJet,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib,
      Finset.mul_sum,mul_left_comm]
  have hw : pairing F v w = 0 := by rw [← tangentLine_apply]; exact hf.right
  have hv : firstJet F v w v = 0 := by
    simpa only [firstJet,← gauss_deriv_apply,hw,add_zero] using radial_jet F v w
  have h := congrArg (firstJet F v w) he
  rw [hj,hj,hv,hz,mul_zero,mul_zero,zero_add,one_mul] at h
  rw [eq_neg_of_add_eq_zero_left h.symm]
  unfold c
  ring

private theorem pairing_deriv (F : Form d) (y : Vec) (ha : DifferentiableAt ℂ x a) :
    deriv (fun z => pairing F (x z) y) a = firstJet F (x a) (deriv x a) y :=
  (HasDerivAt.sum (u := Finset.univ) fun i _ =>
    (((F.entire i _).hasFDerivAt.comp_hasDerivAt a ha.hasDerivAt).mul_const (y i))).deriv

private theorem tangent_persists (ha : AnalyticAt ℂ x a) {u : Vec} (hu : pairing F (x a) u ≠ 0)
    (hf : ∀ᶠ z in 𝓝 a, LineFrame (tangentLine F (x z)) (x z) (deriv x z))
    (hz : plaqueInflection F x =ᶠ[𝓝 a] fun _ => 0)
    (y : Vec) (hy : pairing F (x a) y = 0) :
    ∀ᶠ z in 𝓝 a, pairing F (x z) y = 0 := by
  let f (v : Vec) (z : ℂ) := pairing F (x z) v
  have hd (v : Vec) : AnalyticAt ℂ (f v) a := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    filter_upwards [ha.eventually_analyticAt] with z h
    exact (pairing_diff F v _).comp _ h.differentiableAt
  let k (z : ℂ) := deriv (f u) z / f u z
  have hk : ContinuousAt k a := (hd u).deriv.continuousAt.div (hd u).continuousAt hu
  have he : deriv (f y) =ᶠ[𝓝 a] fun z => k z * f y z := by
    filter_upwards [hf,hz,ha.eventually_analyticAt,(hd u).continuousAt.eventually_ne hu]
      with z h₀ h₁ h₂ h₃
    unfold k f
    rw [pairing_deriv F y h₂.differentiableAt,pairing_deriv F u h₂.differentiableAt]
    exact jet_proportional h₀ h₁ h₃ y
  apply Darboux.zero_of_deriv_bigO (f := f y) hy
    (Complex.analyticAt_iff_eventually_differentiableAt.mp (hd y))
  apply he.trans_isBigO
  simpa only [smul_eq_mul,one_mul] using
    (hk.tendsto.isBigO_one ℂ).smul (isBigO_refl (f y) (𝓝 a))

private theorem projective_nonconstant (ha : AnalyticAt ℂ x a)
    (hi : LinearIndependent ℂ ![x a,deriv x a]) :
    ¬ (∀ᶠ z in 𝓝 a, point (x z) = point (x a)) := by
  intro h
  have hx : x a ≠ 0 := hi.ne_zero (0 : Fin 2)
  obtain ⟨i,hi'⟩ := nonzero_coord hx
  let f (z : ℂ) := x z i / x a i
  have he : x =ᶠ[𝓝 a] fun z => f z • x a := by
    filter_upwards [h,ha.continuousAt.eventually_ne hx] with z hz hn
    rw [point_eq hn,point_eq hx] at hz
    obtain ⟨c,_,hc⟩ := (mk_eq_iff hx hn).mp hz.symm
    simp only [f,hc,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hi']
  have hd : DifferentiableAt ℂ f a :=
    (((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).differentiableAt).comp a
      ha.differentiableAt).div_const _
  have he' : deriv x a = deriv f a • x a :=
    he.deriv_eq.trans (hd.hasDerivAt.smul_const _).deriv
  exact one_ne_zero (LinearIndependent.pair_iff.mp hi (-(deriv f a)) 1 (by
    rw [one_smul,he',neg_smul,neg_add_cancel])).2

private theorem finite_tangencies {v w u : Vec} (hf : LineFrame (tangentLine F v) v w)
    (hn : ¬ F.Invariant (tangentLine F v)) (hu : pairing F v u ≠ 0) :
    {p : P | ∃ y : Vec, y ≠ 0 ∧ point y = p ∧ pairing F y u ≠ 0 ∧
      pairing F y v = 0 ∧ pairing F y w = 0}.Finite := by
  have hfin := ((hf.finite_contacts hn).1.image (fun z => point (z • w + v))).insert (point w)
  refine hfin.subset ?_
  rintro _ ⟨y,hy,rfl,hu',hv,hw⟩
  have ht : tangentLine F v y = 0 := by
    let c := -(pairing F v y / pairing F v u)
    have hl : tangentLine F v (y + c • u) = 0 := by
      rw [tangentLine_apply,pairing_add,pairing_smul]
      unfold c
      rw [neg_mul,div_mul_cancel₀ _ hu,add_neg_cancel]
    obtain ⟨s,t,he⟩ := hf.span hl
    have h := congrArg (pairing F y) he
    rw [pairing_add,pairing_smul,pairing_smul,hv,hw,mul_zero,mul_zero,zero_add,
      pairing_add,pairing_smul,show pairing F y y = 0 from F.radial _,zero_add] at h
    have hc := (mul_eq_zero.mp h.symm).resolve_right hu'
    rw [hc,zero_smul,add_zero] at hl
    exact hl
  obtain ⟨s,t,rfl⟩ := hf.span ht
  by_cases hs : s = 0
  · left
    rw [hs,zero_smul,zero_add] at hy ⊢
    exact point_smul (hf.indep.ne_zero (1:Fin 2)) (fun he => hy (by rw [he,zero_smul]))
  right
  have he : s • v + t • w = s • ((t/s) • w + v) := by
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hs,add_comm]
  rw [he] at hy hw ⊢
  rw [pairing_hom] at hw
  exact ⟨t/s,(mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hs),
    (point_smul (fun hz => hy (by rw [hz,smul_zero])) hs).symm⟩

/-- No immersed holomorphic plaque of a foliation without invariant lines
consists entirely of inflections, even locally. -/
theorem plaqueInflection_nonzero (hn : ∀ L, ¬ F.Invariant L) (ha : AnalyticAt ℂ x a)
    (hr : F.A (x a) ≠ 0)
    (hf : ∀ᶠ z in 𝓝 a, LineFrame (tangentLine F (x z)) (x z) (deriv x z)) :
    ¬ (plaqueInflection F x =ᶠ[𝓝 a] fun _ => 0) := by
  intro hz
  have h₀ := hf.self_of_nhds
  have hx : x a ≠ 0 := h₀.indep.ne_zero (0:Fin 2)
  obtain ⟨_,u,_,hu⟩ := regular_frame hx hr
  have hv := tangent_persists ha hu hf hz (x a) (F.radial _)
  have hw := tangent_persists ha hu hf hz (deriv x a)
    (by rw [← tangentLine_apply]; exact h₀.right)
  have hs := (finite_tangencies h₀ (hn _) hu).diff (t := {point (x a)})
  have ho := hs.isClosed.isOpen_compl.mem_nhds (x := point (x a)) (fun h => h.2 rfl)
  have hc : ContinuousAt (fun z => point (x z)) a := (continuousAt_point hx).comp ha.continuousAt
  have hu' : ContinuousAt (fun z => pairing F (x z) u) a :=
    (pairing_diff F u _).continuousAt.comp ha.continuousAt
  apply projective_nonconstant ha h₀.indep
  filter_upwards [hc.preimage_mem_nhds ho,ha.continuousAt.eventually_ne hx,
    hu'.eventually_ne hu,hv,hw] with z ht hx' ht' hv' hw'
  exact by_contra fun he => ht ⟨⟨x z,hx',rfl,ht',hv',hw'⟩,he⟩

end Levi.ConePencil
