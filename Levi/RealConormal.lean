import Levi.DirectionAgreement
import Mathlib.Analysis.NormedSpace.Extend

/-!
# A projective conormal from the smooth defining functions

On the cone over the hypersurface we complexify the real normal
differential. This covector annihilates the radial line and the velocity
of every holomorphic disc contained in the hypersurface, independently
of its lift and the chart used to describe it.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology
variable {K : Set P} {p q : P}

namespace SmoothPatch
variable (S : SmoothPatch K p)

def normalCoord (u : Vec) : ℝ := (S.e.symm (point u)).2.2

theorem normal_regular (i : Fin 3) (hi : p ∈ (chart i).source) :
    ∃ u : Vec, u ≠ 0 ∧ point u = p ∧ DifferentiableAt ℝ S.normalCoord u ∧
      fderiv ℝ S.normalCoord u ≠ 0 := by
  let u := rep i (chart i p)
  have hu : u ≠ 0 := rep_ne _ _
  have hp : point u = p := (point_eq hu).trans ((chart i).left_inv hi)
  have hi' : S.e 0 ∈ (chart i).source := S.center.symm ▸ hi
  obtain ⟨hd,hb⟩ := S.smooth 0 S.src i hi'
  rw [S.center] at hb
  let r : Vec → ℂ × ℂ := fun v => (v (i+1)/v i,v (i+2)/v i)
  have hr : DifferentiableAt ℂ r u := by
    have hu' : u i ≠ 0 := by simp [u]
    have a (j : Fin 3) : AnalyticAt ℂ (fun v : Vec => v j) u :=
      (ContinuousLinearMap.proj j : Vec →L[ℂ] ℂ).analyticAt u
    exact (((a (i+1)).div (a i) hu').prod ((a (i+2)).div (a i) hu')).differentiableAt
  have he : r u = chart i p := by simp [r,u]
  rw [← he] at hb
  have hn : DifferentiableAt ℝ S.normalCoord u := by
    refine (((hb.differentiableAt (by simp)).comp _ (hr.restrictScalars ℝ)).snd.snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuousAt_id.eventually_ne hu),
      (continuousAt_point hu).preimage_mem_nhds ((chart i).open_source.mem_nhds (hp.symm ▸ hi))]
      with v hv hv'
    change v ≠ 0 at hv
    have hr' : r v = chart i (point v) := by rw [point_eq hv,chart_mk]
    simp only [normalCoord,Function.comp_apply,hr',(chart i).left_inv hv']
  refine ⟨u,hu,hp,hn,?_⟩
  let g := rep i ∘ chart i ∘ S.e
  have hg : DifferentiableAt ℝ g 0 :=
    ((rep_analytic i _).differentiableAt.restrictScalars ℝ).comp _ (hd.differentiableAt (by simp))
  have hg' : g 0 = u := by simp [g,u,S.center]
  have hi'' : S.e 0 ∈ (chart i).source := hi'
  have ht : S.normalCoord ∘ g =ᶠ[𝓝 0] fun y => y.2.2 := by
    filter_upwards [S.e.open_source.mem_nhds S.src,
      (S.e.continuousAt S.src).preimage_mem_nhds ((chart i).open_source.mem_nhds hi'')] with y hy hy'
    have hgy : point (g y) = S.e y := (point_eq (rep_ne _ _)).trans ((chart i).left_inv hy')
    simp only [Function.comp_apply,normalCoord,hgy,S.e.left_inv hy]
  have h' : HasFDerivAt S.normalCoord (fderiv ℝ S.normalCoord u) (g 0) := hg'.symm ▸ hn.hasFDerivAt
  have ha := (h'.comp 0 hg.hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜 := ℝ) _).snd.snd.congr_of_eventuallyEq ht)
  intro hzero
  have h1 := DFunLike.congr_fun ha (0,0,1)
  simp [hzero] at h1

end SmoothPatch

private theorem annihilate {θ : Vec → ℝ} {f : ℂ → Vec} {v : Vec} {z : ℂ}
    (hd : DifferentiableAt ℝ θ (f z)) (hf : HasDerivAt f v z)
    (h : ∀ᶠ t in 𝓝 z, θ (f t) = 0) :
    ((fderiv ℝ θ (f z)).extendTo𝕜' v : ℂ) = 0 := by
  have he := (hd.hasFDerivAt.comp _ (hf.hasFDerivAt.restrictScalars ℝ)).unique
    ((hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).congr_of_eventuallyEq h)
  have hh (c : ℂ) : fderiv ℝ θ (f z) (c • v) = 0 := DFunLike.congr_fun he c
  have h1 := hh 1
  rw [one_smul] at h1
  simp [ContinuousLinearMap.extendTo𝕜'_apply,h1,hh]

private theorem coord_repr (A : Vec →L[ℂ] ℂ) (v : Vec) :
    ∑ j, A (Pi.single j 1) * v j = A v := by
  conv_rhs => rw [← Finset.univ_sum_single v,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,← smul_eq_mul,← map_smul]
  congr 1
  ext k
  by_cases h : k = j
  · subst k; simp
  · simp [Pi.single_eq_of_ne h]


/-- A line annihilating velocities of all curves in the cone, including
the radial velocity. Only complex differentiability at the base point
is needed. -/
def ConormalAt (K : Set P) (p q : P) : Prop :=
  ∀ f : ℂ → Vec, ∀ z : ℂ, ∀ w : Vec, f z ≠ 0 → point (f z) = p →
    HasDerivAt f w z → (∀ᶠ t in 𝓝 z, point (f t) ∈ K) →
    ∀ v : Vec, v ≠ 0 → point v = q → ∑ j, v j * w j = 0

private theorem scale_point {v : Vec} (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    point (c • v) = point v := by
  have h := smul_ne_zero hc hv
  rw [point_eq h,point_eq hv,eq_comm]
  exact (mk_eq_iff hv h).mpr ⟨c,hc,rfl⟩

theorem SmoothPatch.exists_conormal (S : SmoothPatch K p) : ∃ q, ConormalAt K p q := by
  obtain ⟨i,hi⟩ := chart_cover p
  obtain ⟨u,hu,hp,hd,hn⟩ := S.normal_regular i hi
  let A : Vec →L[ℂ] ℂ := (fderiv ℝ S.normalCoord u).extendTo𝕜'
  let a : Vec := fun j => A (Pi.single j 1)
  have ha : a ≠ 0 := by
    intro hz
    have hA : A = 0 := by
      ext v
      rw [← coord_repr A]
      change ∑ j, a j * v j = 0
      simp [hz]
    have h := congrArg norm hA
    simp [A,hn] at h
  refine ⟨point a,?_⟩
  intro f z w hf he hder hK v hv hq
  obtain ⟨c,hc,hcu⟩ := (mk_eq_iff hf hu).mp
    ((point_eq hf).symm.trans (he.trans (hp.symm.trans (point_eq hu))))
  obtain ⟨b,_,hb⟩ := (mk_eq_iff ha hv).mp
    ((point_eq ha).symm.trans (hq.symm.trans (point_eq hv)))
  let g (t : ℂ) := c • f t
  have hg : g z = u := hcu.symm
  have hg' : HasDerivAt g (c • w) z := hder.const_smul c
  have hgt : point (g z) ∈ S.e.target := by
    rw [hg,hp]
    simpa only [S.center] using S.e.map_source S.src
  have hpt := (continuousAt_point (show g z ≠ 0 from hg.symm ▸ hu)).comp hg'.continuousAt
  have he' : ∀ᶠ t in 𝓝 z, S.normalCoord (g t) = 0 := by
    filter_upwards [hpt.preimage_mem_nhds (S.e.open_target.mem_nhds hgt),
      hder.continuousAt.eventually_ne hf,hK] with t ht htf htk
    apply (S.flat _ (S.e.map_target ht)).mp
    rw [S.e.right_inv ht,Function.comp_apply,show g t = c • f t from rfl,scale_point htf hc]
    exact htk
  have h := annihilate (θ := S.normalCoord) (by rw [hg]; exact hd) hg' he'
  rw [hg] at h
  change A (c • w) = 0 at h
  rw [map_smul,smul_eq_mul] at h
  rw [hb]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  change b * (∑ j, A (Pi.single j 1) * w j) = 0
  rw [coord_repr,(mul_eq_zero.mp h).resolve_left hc,mul_zero]

theorem ConormalAt.incident (h : ConormalAt K p q) (hp : p ∈ K) : Incident p q := by
  intro u v hu hv he he'
  have hd : HasDerivAt (fun c : ℂ => c • u) u 1 := by
    simpa using (hasDerivAt_id (1:ℂ)).smul_const u
  refine h _ _ _ (by simpa) (by simpa) hd ?_ v hv he'
  filter_upwards [continuousAt_id.eventually_ne (one_ne_zero : (1:ℂ) ≠ 0)] with c hc
  rw [scale_point hu (show c ≠ 0 from hc),he]
  exact hp


theorem cyclic_sum (f : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [← Equiv.sum_comp (Equiv.addLeft i) f, Fin.sum_univ_three]
  simp

theorem ConormalAt.affine (h : ConormalAt K p q) (i : Fin 3) {γ : ℂ → ℂ × ℂ}
    {z : ℂ} (hd : DifferentiableAt ℂ γ z) (he : (chart i).symm (γ z) = p)
    (hk : ∀ᶠ t in 𝓝 z, (chart i).symm (γ t) ∈ K)
    (v : Vec) (hv : v ≠ 0) (hq : point v = q) :
    v (i+1) * deriv (fun w => (γ w).1) z + v (i+2) * deriv (fun w => (γ w).2) z = 0 := by
  have hh (t : ℂ) : point (rep i (γ t)) = (chart i).symm (γ t) := point_eq (rep_ne _ _)
  have ht := ((rep_analytic i (γ z)).differentiableAt.comp z hd).hasDerivAt
  have H := h _ _ _ (rep_ne _ _) ((hh z).trans he) ht
    (hk.mono fun t h' => (hh t).symm ▸ h') v hv hq
  have d := hasDerivAt_pi.mp ht
  have h₀ := d i
  have h₁ := d (i+1)
  have h₂ := d (i+2)
  simp only [Function.comp_apply,rep_self,rep_first,rep_second] at h₀ h₁ h₂
  have hz := h₀.unique (hasDerivAt_const z (1 : ℂ))
  rw [cyclic_sum _ i,hz,mul_zero,zero_add,← h₁.deriv,← h₂.deriv] at H
  exact H

theorem SmoothLeviFlat.carries_of_conormal (h : SmoothLeviFlat K)
    {L : P → P} (hl : ∀ p ∈ K, ConormalAt K p (L p)) : Carries K L := by
  intro p hp
  obtain ⟨S⟩ := h.patches p hp
  refine ⟨S,fun i hi => ?_⟩
  have hchart : ∀ᶠ z in 𝓝 (0 : ℂ), S.slice z ∈ (chart i).source :=
    S.slice_cont.self_of_nhds.preimage_mem_nhds
      ((chart i).open_source.mem_nhds (S.base.symm ▸ hi))
  filter_upwards [(S.slice_analytic i hi).eventually_analyticAt,
    hchart.eventually_nhds,S.in_set.eventually_nhds] with z hz hc hk
  refine (hl _ hk.self_of_nhds).affine i hz.differentiableAt
    ((chart i).left_inv hc.self_of_nhds) ?_
  filter_upwards [hc,hk] with t ht htk
  rwa [(chart i).left_inv ht]

theorem SmoothLeviFlat.exists_conormal (h : SmoothLeviFlat K) :
    ∃ L : P → P, Carries K L ∧ ∀ p ∈ K, Incident p (L p) ∧ ConormalAt K p (L p) := by
  have he (p : P) : ∃ q, p ∈ K → ConormalAt K p q := by
    by_cases hp : p ∈ K
    · obtain ⟨S⟩ := h.patches p hp
      obtain ⟨q,hq⟩ := S.exists_conormal
      exact ⟨q,fun _ => hq⟩
    · exact ⟨p,fun h' => (hp h').elim⟩
  choose L hl using he
  exact ⟨L,h.carries_of_conormal hl,fun p hp => ⟨(hl p hp).incident hp,hl p hp⟩⟩

end Levi.CP2
