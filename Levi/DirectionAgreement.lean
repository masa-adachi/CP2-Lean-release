import Levi.LineGerm
import Levi.ReducedExtension

/-!
# From projective conormal directions to affine defining forms

The local conormal field is lifted in a dual affine chart. Incidence
guarantees that the two free coordinates of the lift give a nonzero
covector. Matching with the global form is required only where the
latter is regular, and agreement on a dense set suffices there.
-/

noncomputable section
namespace Levi.CP2
open Set Filter Topology Levi.FlowBox

/-- Along the central plaque, any representative of the projective
conormal annihilates its derivative in every affine chart. -/
def Carries (K : Set P) (L : P → P) : Prop :=
  ∀ p ∈ K, ∃ S : SmoothPatch K p, ∀ i, p ∈ (chart i).source →
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ v : Vec, v ≠ 0 → point v = L (S.slice z) →
      v (i+1) * deriv (fun w => (chart i (S.slice w)).1) z +
      v (i+2) * deriv (fun w => (chart i (S.slice w)).2) z = 0

/-- Agreement as projective conormals wherever F is regular. -/
def MatchesOn {d : ℕ} (F : Form d) (L : P → P) (U : Set P) : Prop :=
  ∀ y ∈ U, ∀ v : Vec, v ≠ 0 → point v = y → F.A v ≠ 0 → point (F.A v) = L y

variable {K U W : Set P} {L M : P → P} {p : P} {d : ℕ} {F : Form d}

theorem Carries.congr (hc : Carries K M) (he : EqOn L M K) : Carries K L := by
  intro p hp
  obtain ⟨S,hS⟩ := hc p hp
  refine ⟨S,fun i hi => ?_⟩
  filter_upwards [hS i hi,S.in_set] with z hz hz' v hv he'
  exact hz v hv (he'.trans (he hz'))

/-- The agreement can be checked on a dense subset. The lift used for
the continuity argument is scaled to take the prescribed value at y. -/
theorem MatchesOn.of_dense (hm : MatchesOn F L W) (hd : U ⊆ closure W)
    (hl : ∀ y ∈ U, ContinuousAt L y) : MatchesOn F L U := by
  intro y hy v hv he hn
  obtain ⟨i,hi⟩ := chart_cover y
  have he' : mk (rep i (chart i y)) (rep_ne i _) = mk v hv :=
    ((chart i).left_inv hi).trans (he.symm.trans (point_eq hv))
  obtain ⟨c,hc,hec⟩ := (mk_eq_iff (rep_ne i _) hv).mp he'
  let f : P → Vec := fun x => c • rep i (chart i x)
  have hf : ContinuousAt f y :=
    continuousAt_const.smul ((continuous_rep i).continuousAt.comp ((chart i).continuousAt hi))
  have ha : ContinuousAt (F.A ∘ f) y :=
    (continuous_pi (fun j => (F.entire j).continuous)).continuousAt.comp hf
  have hv' : f y = v := hec.symm
  have hn' : (F.A ∘ f) y ≠ 0 := by rwa [Function.comp_apply,hv']
  have hp := (continuousAt_point hn').comp ha
  change ContinuousAt (point ∘ F.A ∘ f) y at hp
  rw [← hv']
  by_contra hne
  have hne' := (hp.ne_iff_eventually_ne (hl y hy)).mp hne
  obtain ⟨x,hx,hx',hnx,hnx'⟩ := ((mem_closure_iff_frequently.mp (hd hy)).and_eventually
    (((chart i).open_source.eventually_mem hi).and ((ha.eventually_ne hn').and hne'))).exists
  have hfx : f x ≠ 0 := smul_ne_zero hc (rep_ne i _)
  apply hnx'
  apply hm x hx (f x) hfx _ hnx
  rw [point_eq hfx]
  exact ((mk_eq_iff (rep_ne i (chart i x)) hfx).mpr ⟨c,hc,rfl⟩).symm.trans
    ((chart i).left_inv hx')

private theorem affine_nonzero {v : Vec} {i : Fin 3} {q : D₂}
    (hv : v ≠ 0) (h : ∑ j, v j * rep i q j = 0) : (v (i+1),v (i+2)) ≠ 0 := by
  intro he
  have h₁ : v (i+1) = 0 := congrArg Prod.fst he
  have h₂ : v (i+2) = 0 := congrArg Prod.snd he
  rw [← Equiv.sum_comp (Equiv.addLeft i) (fun j => v j * rep i q j),
    Fin.sum_univ_three] at h
  simp [h₁,h₂] at h
  apply hv
  funext j
  have hx : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
  rcases hx i j with rfl | rfl | rfl
  · exact h
  · exact h₁
  · exact h₂

private theorem direction_wedge (hm : MatchesOn F L U)
    {v u : Vec} (hu : u ≠ 0) (hp : point u ∈ U)
    (hv : v ≠ 0) (he : point v = L (point u)) (a b : Fin 3) :
    F.A u a * v b = F.A u b * v a := by
  by_cases hz : F.A u = 0
  · simp [hz]
  have he' : mk (F.A u) hz = mk v hv := by
    rw [← point_eq hz,← point_eq hv,he]
    exact hm _ hp u hu rfl hz
  obtain ⟨c,_,hcv⟩ := (mk_eq_iff hz hv).mp he'
  rw [hcv, Pi.smul_apply, Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

/-- Local lifting in a dual affine chart gives a holomorphic defining
form for the direction and a direct witness for the reduction step. -/
theorem MatchesOn.localAgreement (hm : MatchesOn F L U)
    (hU : IsOpen U) (hs : K ⊆ U) (hl : ∀ y ∈ U, LineAt L y)
    (hc : Carries K L) (hp : p ∈ K) : Nonempty (LocalAgreement F K p) := by
  obtain ⟨i,hi⟩ := chart_cover p
  obtain ⟨j,hj⟩ := chart_cover (L p)
  obtain ⟨S,hS⟩ := hc p hp
  let f := chart j ∘ L ∘ (chart i).symm
  let v := rep j ∘ f
  let G : D₂ → D₂ := fun w => (v w (i+1),v w (i+2))
  have hv (w : D₂) : v w ≠ 0 := rep_ne j _
  have hu (w : D₂) : point (rep i w) = (chart i).symm w := point_eq (rep_ne i w)
  have hpt (w : D₂) (hw : L ((chart i).symm w) ∈ (chart j).source) :
      point (v w) = L ((chart i).symm w) :=
    (point_eq (hv w)).trans ((chart j).left_inv hw)
  have ht : Tendsto (chart i).symm (𝓝 (chart i p)) (𝓝 p) := by
    simpa only [(chart i).left_inv hi] using
      ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto
  have hL := hl p (hs hp)
  have hu' := ht.eventually (hU.eventually_mem (hs hp))
  have hj' := ht.eventually (hL.2.1.tendsto.eventually ((chart j).open_source.eventually_mem hj))
  refine ⟨⟨i,hi,G,?_,?_,?_,S,?_⟩⟩
  · filter_upwards [hu',hj'] with w hw hw'
    have htrg : w ∈ (chart i).target := mem_univ w
    have h := (hl _ hw).2.2 i j ((chart i).map_target htrg) hw'
    rw [(chart i).right_inv htrg] at h
    have hvd : DifferentiableAt ℂ v w := (rep_analytic j (f w)).differentiableAt.comp w h
    exact (differentiableAt_pi.mp hvd (i+1)).prodMk (differentiableAt_pi.mp hvd (i+2))
  · apply affine_nonzero (q := chart i p) (hv _)
    exact hL.1 (rep i (chart i p)) (v (chart i p)) (rep_ne i _) (hv _)
      ((hu _).trans ((chart i).left_inv hi))
      ((hpt _ hj'.self_of_nhds).trans (congrArg L ((chart i).left_inv hi)))
  · filter_upwards [hu',hj'] with w hw hw'
    apply subset_closure
    exact direction_wedge hm (rep_ne i w) (by rwa [hu]) (hv w)
      ((hpt w hw').trans (congrArg L (hu w).symm)) (i+1) (i+2)
  · have hs' : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (chart i).source :=
      S.slice_cont.self_of_nhds.preimage_mem_nhds
        ((chart i).open_source.mem_nhds (by rw [S.base]; exact hi))
    have ht' : Tendsto (chart i ∘ S.slice) (𝓝 0) (𝓝 (chart i p)) := by
      simpa only [Function.comp_apply,S.base] using
        (S.slice_analytic i hi).continuousAt.tendsto
    filter_upwards [hs',ht'.eventually hj',hS i hi] with z hz hz' ht''
    exact ht'' (v (chart i (S.slice z))) (hv _)
      ((hpt _ hz').trans (congrArg L ((chart i).left_inv hz)))

/-- From generic matching of global and local directions to regularity
and tangency on the whole hypersurface. -/
theorem Presents.extends_of_match {I : Type} {B : Boxes P I}
    (h : Presents F B) (hr : F.Reduced) (hU : IsOpen U) (hs : K ⊆ U)
    (hl : ∀ y ∈ U, LineAt L y) (hc : Carries K M) (he : EqOn L M K)
    (hm : MatchesOn F L U) : Extends K :=
  h.extends_of_agreement hr fun _ hp => hm.localAgreement hU hs hl (hc.congr he) hp

end Levi.CP2
