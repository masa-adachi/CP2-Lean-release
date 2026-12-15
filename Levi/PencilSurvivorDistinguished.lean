import Levi.PencilSurvivorSides

/-!
# Both sides meet the distinguished member

Exchanging the first two homogeneous coordinates moves the distinguished
member to the ordinary chart at parameter zero. Its crossings are already
transverse, so one such crossing supplies both points at infinity.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {K M : Set P} {v w u : Vec}

private def exchangeMap := centeredMap ![0,0,1] ![0,1,0] ![1,0,0]

private theorem exchange_apply (x : Vec) : exchangeMap x = ![x 1,x 0,x 2] := by
  funext i
  fin_cases i <;> simp [exchangeMap,centeredMap_apply]

private theorem exchange_twice : Function.Involutive exchangeMap := by
  intro x
  rw [exchange_apply,exchange_apply]
  funext i
  fin_cases i <;> rfl

private theorem exchange_proj_twice : Function.Involutive (projectiveAction exchangeMap) := by
  intro p
  let x := ConeMetric.liftP p
  have hx : x ≠ 0 := ConeMetric.liftP_ne p
  have hp : point x = p := ConeMetric.point_liftP p
  have hn : exchangeMap x ≠ 0 := fun he => hx
    (exchange_twice.injective (he.trans (map_zero _).symm))
  rw [← hp,projectiveAction_point exchange_twice.injective hx,
    projectiveAction_point exchange_twice.injective hn,exchange_twice]

private def exchange : P ≃ₜ P where
  toFun := projectiveAction exchangeMap
  invFun := projectiveAction exchangeMap
  left_inv := exchange_proj_twice
  right_inv := exchange_proj_twice
  continuous_toFun := continuous_projectiveAction exchange_twice.injective
  continuous_invFun := continuous_projectiveAction exchange_twice.injective

private theorem exchange_affine (q : ℂ × ℂ) : exchange (affinePoint q) = point ![1,q.1,q.2] := by
  have hn : (![q.1,1,q.2] : Vec) ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
  change projectiveAction exchangeMap (point ![q.1,1,q.2]) = _
  rw [projectiveAction_point exchange_twice.injective hn,exchange_apply]
  rfl

private def exchanged (h : PencilSides M) : PencilSides (exchange ⁻¹' M) := by
  refine ⟨fun i => exchange ⁻¹' h.side i,fun i => (h.opened i).preimage exchange.continuous,
    h.disjoint.preimage exchange,?_,?_⟩
  · rw [← preimage_union,h.cover]
    rfl
  · intro i
    rw [← exchange.preimage_frontier,h.boundary]

theorem RealBoxes.distinguished_straightening (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) {b : ℂ}
    (hm : point ![1,0,b] ∈ recenter K v w u)
    (hn : (centeredForm F v w u).A ![1,0,b] 2 ≠ 0) :
    ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (0,b) ∧ fderiv ℂ H (0,b) (0,1) ≠ 0 ∧
      ∀ᶠ q in 𝓝 ((0:ℂ),b), point ![1,q.1,q.2] ∈ recenter K v w u ↔ (H q).im = 0 := by
  let D : (ℂ × ℂ) →L[ℂ] Vec := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight u +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  let g := fun q => D q + w
  have he (q : ℂ × ℂ) : g q = centeredMap v w u ![1,q.1,q.2] := by
    change q.1 • u + q.2 • v + w = _
    simp [centeredMap_apply,add_comm,add_left_comm,add_assoc]
  have h₀ (q : ℂ × ℂ) : (![1,q.1,q.2] : Vec) ≠ 0 := nonzero_of_coord (i := 0) one_ne_zero
  have hx : g (0,b) ≠ 0 := by
    rw [he]
    exact fun hz => h₀ (0,b) (hc.invertible.1 (hz.trans (map_zero _).symm))
  have hmem (q : ℂ × ℂ) : point ![1,q.1,q.2] ∈ recenter K v w u ↔ point (g q) ∈ K := by
    rw [he]
    exact hc.mem_recenter (h₀ q)
  have hg : AnalyticAt ℂ g (0,b) := (D.analyticAt _).add analyticAt_const
  obtain ⟨H,hH,_,hreal⟩ := h.firstIntegral hr hx ((hmem _).mp hm)
  refine ⟨H ∘ g,hH.comp hg,?_,(hg.continuousAt.eventually hreal).mono
    (fun q hq => (hmem q).trans hq.1)⟩
  have hd : D (0,1) = v := by change (0:ℂ) • u + (1:ℂ) • v = v; simp
  rw [(hH.differentiableAt.hasFDerivAt.comp (0,b) (D.hasFDerivAt.add_const w)).fderiv,
    ContinuousLinearMap.comp_apply,hd]
  intro hz
  have hp := (hreal.self_of_nhds.2 v).mp hz
  rw [he] at hp
  exact hn hp

theorem RealBoxes.distinguished_sides (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (sides : PencilSides (recenter K v w u))
    (hmeet : ∃ b, point ![1,0,b] ∈ recenter K v w u)
    (ht : ∀ b, point ![1,0,b] ∈ recenter K v w u → (centeredForm F v w u).A ![1,0,b] 2 ≠ 0) :
    ∀ i, ∃ a : ℂ, point ![1,0,a] ∈ sides.side i := by
  obtain ⟨b,hb⟩ := hmeet
  obtain ⟨H,ha,hd,he⟩ := h.distinguished_straightening hr hc hb (ht b hb)
  have hm : affinePoint (0,b) ∈ exchange ⁻¹' recenter K v w u := by
    rw [mem_preimage,exchange_affine]
    exact hb
  intro i
  have hcl := (exchanged sides).accumulates i hm ha hd (by
    filter_upwards [he] with p hp
    rwa [mem_preimage,exchange_affine])
  obtain ⟨a,_,ha'⟩ := mem_closure_iff_nhds.mp hcl _ univ_mem
  refine ⟨a,?_⟩
  change exchange (affinePoint (0,a)) ∈ sides.side i at ha'
  rwa [exchange_affine] at ha'

end Levi.ConePencil
