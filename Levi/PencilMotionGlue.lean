import Levi.PencilLeafMotion

/-!
# Gluing the holomorphic leaf motion on a compact collar

Uniqueness follows by evaluating a local first integral on both paths.
The identity theorem extends agreement to the whole common parameter
disk. A single positive radius works for all boundary charts by compactness.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec}
  {z b a : ℂ} {G : MetricFamily} {V : Set (ℂ × ℂ)} {f T : ℂ × ℂ → ℂ}
  {r : ℝ} {B : Set ℂ}

namespace LeafTransport

theorem constant (h : ∀ᶠ t in 𝓝 z, LeafTransport G V z T (t,b))
    (h₀ : T (z,b) = b) (I : TransverseIntegral G V f (z,b)) :
    ∀ᶠ t in 𝓝 z, f (t,T (t,b)) = f (z,b) := by
  let g (t : ℂ) := (t,T (t,b))
  have he : g z = (z,b) := Prod.ext rfl h₀
  have hg : Tendsto g (𝓝 z) (𝓝 (z,b)) := by
    rw [← he]
    exact (continuousAt_id.prodMk (h.self_of_nhds.hol.continuousAt.comp (f := fun y : ℂ => (y,b))
      (continuousAt_id.prodMk continuousAt_const))).tendsto
  have hd : ∀ᶠ t in 𝓝 z, HasDerivAt (f ∘ g) 0 t := by
    filter_upwards [hg.eventually I.nearby,h] with t ht hT
    have hm : HasDerivAt g (1,fderiv ℂ T (t,b) (1,0)) t :=
      (hasDerivAt_id' t).prodMk (hT.hol.differentiableAt.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const t b)))
    have hzero : fderiv ℂ f (g t) (1,fderiv ℂ T (t,b) (1,0)) = 0 := by
      rw [ht.tangent.self_of_nhds,hT.ode]
      change G.P (g t) * (-(G.Q (g t) / G.P (g t))) + G.Q (g t) * 1 = 0
      rw [mul_neg,mul_div_cancel₀ _ ht.regular,mul_one,neg_add_cancel]
    exact hzero ▸ ht.hol.differentiableAt.hasFDerivAt.comp_hasDerivAt t hm
  obtain ⟨R,hR,hh⟩ := Metric.eventually_nhds_iff.mp hd
  filter_upwards [ball_mem_nhds z hR] with t ht
  have hc : (f ∘ g) t = (f ∘ g) z := by
    refine (convex_ball z R).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun y hy => (hh hy).differentiableAt.differentiableWithinAt) ?_ ht (mem_ball_self hR)
    intro y hy
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hy, (hh hy).hasFDerivAt.fderiv]
    ext
    simp
  exact hc.trans (congrArg f he)

/-- A horizontal arc is unique on its whole disk of definition. -/
theorem unique {T' : ℂ × ℂ → ℂ} (hr : 0 < r) (I : TransverseIntegral G V f (z,b))
    (h₀ : T (z,b) = b) (h₀' : T' (z,b) = b)
    (h : ∀ t ∈ ball z r, LeafTransport G V z T (t,b))
    (h' : ∀ t ∈ ball z r, LeafTransport G V z T' (t,b)) :
    ∀ t ∈ ball z r, T (t,b) = T' (t,b) := by
  have ev : ∀ᶠ t in 𝓝 z, t ∈ ball z r := ball_mem_nhds z hr
  have ha : AnalyticOnNhd ℂ (fun t => T (t,b)) (ball z r) :=
    fun t ht => (h t ht).hol.comp (f := fun t => (t,b)) (analyticAt_id.prod analyticAt_const)
  have ha' : AnalyticOnNhd ℂ (fun t => T' (t,b)) (ball z r) :=
    fun t ht => (h' t ht).hol.comp (f := fun t => (t,b)) (analyticAt_id.prod analyticAt_const)
  have hz := mem_ball_self (x := z) hr
  obtain ⟨e,he,hf,_⟩ := I.inverse_chart
  have hm : Tendsto (fun t => (t,T (t,b))) (𝓝 z) (𝓝 (z,b)) := by
    simpa [h₀] using (continuousAt_id.prodMk (ha z hz).continuousAt).tendsto
  have hm' : Tendsto (fun t => (t,T' (t,b))) (𝓝 z) (𝓝 (z,b)) := by
    simpa [h₀'] using (continuousAt_id.prodMk (ha' z hz).continuousAt).tendsto
  have hg : (fun t => T (t,b)) =ᶠ[𝓝 z] fun t => T' (t,b) := by
    filter_upwards [constant (ev.mono h) h₀ I,constant (ev.mono h') h₀' I,
      hm (e.open_source.mem_nhds he),hm' (e.open_source.mem_nhds he)] with t h₁ h₂ hs hs'
    have hx : e (t,T (t,b)) = e (t,T' (t,b)) := by rw [hf,hf,h₁,h₂]
    exact congrArg Prod.snd (e.injOn hs hs' hx)
  exact fun t ht => ha.eqOn_of_preconnected_of_eventuallyEq ha'
    (convex_ball _ _).isPreconnected hz hg ht

theorem congr {T' : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (h : LeafTransport G V z T p)
    (he : T' =ᶠ[𝓝 p] T) : LeafTransport G V z T' p := by
  refine ⟨h.hol.congr he.symm,?_,?_,?_,?_⟩
  · rw [he.fderiv_eq]
    exact h.vertical
  · rw [he.eq_of_nhds]
    exact h.regular
  · rw [he.eq_of_nhds]
    exact h.boundary
  · rw [he.fderiv_eq,he.eq_of_nhds]
    exact h.ode

end LeafTransport

private def motionRow (G : MetricFamily) (V : Set (ℂ × ℂ)) (z : ℂ) (r : ℝ)
    (T : ℂ × ℂ → ℂ) (b : ℂ) :=
  (∃ f, TransverseIntegral G V f (z,b)) ∧ T (z,b) = b ∧
    ∀ t ∈ ball z r, LeafTransport G V z T (t,b)

private theorem motion_radius (hb : IsCompact B)
    (h : ∀ b ∈ B, ∃ f, TransverseIntegral G V f (z,b)) :
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ B, ∃ T, ∀ᶠ y in 𝓝 b, motionRow G V z r T y := by
  have mono {r R : ℝ} (hl : r ≤ R) {w : ℂ}
      (hw : ∃ T, ∀ᶠ y in 𝓝 w, motionRow G V z R T y) :
      ∃ T, ∀ᶠ y in 𝓝 w, motionRow G V z r T y := by
    obtain ⟨T,hT⟩ := hw
    exact ⟨T,hT.mono fun _ h => ⟨h.1,h.2.1,fun t ht => h.2.2 t (ball_subset_ball hl ht)⟩⟩
  refine hb.induction_on (p := fun S => ∃ r : ℝ, 0 < r ∧
    ∀ b ∈ S, ∃ T, ∀ᶠ y in 𝓝 b, motionRow G V z r T y) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r,hr,h⟩
    exact ⟨r,hr,fun b hb => h b (hst hb)⟩
  · rintro s t ⟨r,hr,hs⟩ ⟨R,hR,ht⟩
    refine ⟨min r R,lt_min hr hR,?_⟩
    rintro b (h | h)
    · exact mono (min_le_left _ _) (hs b h)
    · exact mono (min_le_right _ _) (ht b h)
  · intro b hb
    obtain ⟨f,I⟩ := h b hb
    obtain ⟨T,hT,he⟩ := I.local_motion
    rw [nhds_prod_eq] at he
    obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp he
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hu
    have hz : Tendsto (fun w => (z,w)) (𝓝 b) (𝓝 (z,b)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hs : ∀ᶠ y in 𝓝 b, motionRow G V z r T y := by
      filter_upwards [hz.eventually I.nearby,hT,hv] with y hI ht hy
      exact ⟨⟨f,hI⟩,ht,fun t ht => he (hr' ht) hy⟩
    exact ⟨{y | ∀ᶠ w in 𝓝 y, motionRow G V z r T w},
      mem_nhdsWithin_of_mem_nhds hs.eventually_nhds,r,hr,fun _ hy => ⟨T,hy⟩⟩


/-- A single jointly holomorphic motion on a common disk and an open
neighborhood of the entire compact reference set. -/
theorem collar_motion (hb : IsCompact B)
    (h : ∀ b ∈ B, ∃ f, TransverseIntegral G V f (z,b)) :
    Nonempty (CollarMotion G V z B) := by
  classical
  obtain ⟨r,hr,hcover⟩ := motion_radius hb h
  let W := {b | ∃ T, ∀ᶠ y in 𝓝 b, motionRow G V z r T y}
  have ho : IsOpen W := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro b ⟨T,hT⟩
    exact hT.eventually_nhds.mono fun _ hy => ⟨T,hy⟩
  have hex (b : ℂ) : ∃ T, b ∈ W → ∀ᶠ y in 𝓝 b, motionRow G V z r T y := by
    by_cases hb : b ∈ W
    · obtain ⟨T,hT⟩ := hb
      exact ⟨T,fun _ => hT⟩
    · exact ⟨0,fun h => (hb h).elim⟩
  choose A hA using hex
  let T (p : ℂ × ℂ) := A p.2 p
  have hol (t : ℂ) (ht : t ∈ ball z r) (b : ℂ) (hb : b ∈ W) :
      LeafTransport G V z T (t,b) := by
    apply ((hA b hb).self_of_nhds.2.2 t ht).congr
    have h₁ : ∀ᶠ p in 𝓝 (t,b), p.1 ∈ ball z r :=
      continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds ht)
    have h₂ : ∀ᶠ p in 𝓝 (t,b), p.2 ∈ W :=
      continuousAt_snd.preimage_mem_nhds (ho.mem_nhds hb)
    have hs : Tendsto Prod.snd (𝓝 (t,b)) (𝓝 b) := continuousAt_snd.tendsto
    filter_upwards [h₁,h₂,hs.eventually (hA b hb)] with p hp hq hy
    have hx := (hA p.2 hq).self_of_nhds
    obtain ⟨_,I⟩ := hy.1
    exact LeafTransport.unique hr I hx.2.1 hy.2.1 hx.2.2 hy.2.2 p.1 hp
  exact ⟨⟨T,r,hr,W,ho,fun b hb => hcover b hb,fun b hb => (hA b hb).self_of_nhds.2.1,
    fun t ht b hb => (hol t ht b hb).hol,
    fun t ht b hb => (hol t ht b hb).vertical,
    fun t ht b hb => (hol t ht b hb).regular,
    fun t ht b hb => (hol t ht b hb).boundary,
    fun t ht b hb => (hol t ht b hb).ode⟩⟩

theorem RealBoxes.leaf_motion (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (U : ℂ × ℂ → ℝ)
    (hb : IsCompact B)
    (hm : ∀ b ∈ B, omittedPoint z a b ∈ recenter K v w u)
    (hp : ∀ b ∈ B, omittedP (centeredForm F v w u) z a b ≠ 0) :
    Nonempty (CollarMotion (omittedFamily (centeredForm F v w u) a U)
      (omittedReal (recenter K v w u) a) z B) :=
  collar_motion hb (fun b hb => h.omitted_integral hr hc U (hm b hb) (hp b hb))

end Levi.ConePencil
