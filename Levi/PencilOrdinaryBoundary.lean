import Levi.PencilChoice

/-!
# Straightening an ordinary boundary point

Restrict the transverse coordinate of a real plaque chart to an analytic
curve. At an ordinary crossing the pairing of the defining one-form with
the curve derivative is nonzero. This is exactly the condition making
the restricted coordinate a local biholomorphism. The plaque chart
identifies both sides of the real slice.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}

/-- Straighten the real slice directly on the punctured homogeneous cone. -/
theorem RealBoxes.firstIntegral (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    {x : Vec} (hx : x ≠ 0) (hm : point x ∈ K) :
    ∃ H : Vec → ℂ, AnalyticAt ℂ H x ∧ F.A x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, (point y ∈ K ↔ (H y).im = 0) ∧
        ∀ e : Vec, fderiv ℂ H y e = 0 ↔ pairing F y e = 0 := by
  obtain ⟨D,hD⟩ := h _ hm
  obtain ⟨a,ha,he⟩ := D.covers _ hm hD
  have hreg := hr _ (D.nonzero _ ha) (by rw [← point_eq,he]; exact hm)
  exact plaque_first_integral_iff (F := F) (K := K) (L := D.L)
    (a := a) hx hreg (D.hol _ ha) (D.nonzero _ ha) he (D.immersion _ ha)
    ((D.openS.eventually_mem ha).mono fun q hq => D.real q hq)
    ((D.openS.eventually_mem ha).mono fun q hq => D.tangent q hq)

/-- A transverse analytic curve meets the real set along a regular
real-analytic arc in its parameter. -/
theorem RealBoxes.boundary_germ (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    {g : ℂ → Vec} {b : ℂ} (hg : AnalyticAt ℂ g b) (hx : g b ≠ 0)
    (hm : point (g b) ∈ K) (hn : pairing F (g b) (deriv g b) ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s b ∧ deriv s b ≠ 0 ∧
      ∀ᶠ z in 𝓝 b, point (g z) ∈ K ↔ (s z).im = 0 := by
  obtain ⟨H,hH,_,hreal⟩ := h.firstIntegral hr hx hm
  refine ⟨H ∘ g,hH.comp hg,?_,(hg.continuousAt.eventually hreal).mono fun _ hy => hy.1⟩
  rw [(hH.differentiableAt.hasFDerivAt.comp_hasDerivAt b hg.differentiableAt.hasDerivAt).deriv]
  exact fun hz => hn ((hreal.self_of_nhds.2 _).mp hz)

/-- A single straightening works jointly in the pencil parameter and
the fiber coordinate around each ordinary crossing. -/
theorem RealBoxes.affine_straightening (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) {t b : ℂ}
    (hm : affinePoint (t,b) ∈ recenter K v w u)
    (hn : (centeredForm F v w u).A ![t,1,b] 2 ≠ 0) :
    ∃ H : ℂ × ℂ → ℂ, AnalyticAt ℂ H (t,b) ∧ fderiv ℂ H (t,b) (0,1) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (t,b), affinePoint q ∈ recenter K v w u ↔ (H q).im = 0 := by
  let D : (ℂ × ℂ) →L[ℂ] Vec := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight w +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  let g := fun q => D q + u
  have he (q : ℂ × ℂ) : g q = centeredMap v w u ![q.1,1,q.2] := by
    change q.1 • w + q.2 • v + u = _
    simp [centeredMap_apply,add_right_comm]
  have h₀ (q : ℂ × ℂ) : (![q.1,1,q.2] : Vec) ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
  have hx : g (t,b) ≠ 0 := by
    rw [he]
    exact fun hz => h₀ (t,b) (hc.invertible.1 (hz.trans (map_zero _).symm))
  have hmem (q : ℂ × ℂ) : affinePoint q ∈ recenter K v w u ↔ point (g q) ∈ K := by
    rw [he]
    exact hc.mem_recenter (h₀ q)
  have hg : AnalyticAt ℂ g (t,b) := (D.analyticAt _).add analyticAt_const
  obtain ⟨H,hH,_,hreal⟩ := h.firstIntegral hr hx ((hmem _).mp hm)
  refine ⟨H ∘ g,hH.comp hg,?_,(hg.continuousAt.eventually hreal).mono
    (fun q hq => (hmem q).trans hq.1)⟩
  have hd : D (0,1) = v := by change (0:ℂ) • w + (1:ℂ) • v = v; simp
  rw [(hH.differentiableAt.hasFDerivAt.comp (t,b) (D.hasFDerivAt.add_const u)).fderiv,
    ContinuousLinearMap.comp_apply,hd]
  intro hz
  have hp := (hreal.self_of_nhds.2 v).mp hz
  rw [he] at hp
  exact hn hp

/-- On the affine member [t : 1 : z] the curve derivative of the lift
is the center vector v. The pairing is the vertical coefficient itself. -/
theorem RealBoxes.affine_boundary (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) {t b : ℂ}
    (hm : affinePoint (t,b) ∈ recenter K v w u)
    (hn : (centeredForm F v w u).A ![t,1,b] 2 ≠ 0) :
    ∃ s : ℂ → ℂ, AnalyticAt ℂ s b ∧ deriv s b ≠ 0 ∧
      ∀ᶠ z in 𝓝 b, affinePoint (t,z) ∈ recenter K v w u ↔ (s z).im = 0 := by
  obtain ⟨H,hH,hd,he⟩ := h.affine_straightening hr hc hm hn
  have hγ : HasDerivAt (fun z => (t,z)) (0,1) b :=
    (hasDerivAt_const b t).prodMk (hasDerivAt_id' b)
  have ha : AnalyticAt ℂ (fun z => (t,z)) b := analyticAt_const.prod analyticAt_id
  refine ⟨fun z => H (t,z),hH.comp ha,?_,ha.continuousAt.eventually he⟩
  exact ne_of_eq_of_ne (hH.differentiableAt.hasFDerivAt.comp_hasDerivAt b hγ).deriv hd

end Levi.ConePencil
