import Levi.PencilSides
import Levi.PencilOrdinaryBoundary
import Mathlib.Analysis.Complex.OpenMapping

/-!
# A transverse crossing on every limiting member

A pencil member can only have finitely many contacts. Restricting a
local first integral to the member thus gives a nonconstant germ even
at a tangency. The open mapping theorem gives ordinary real crossings
arbitrarily close to any crossing. Both open sides therefore meet the
member, allowing an infinity point on either side.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec} {z c : ℂ}

theorem AtCenter.isolated_affine (h : AtCenter F) (z c : ℂ) :
    ∀ᶠ x in 𝓝[≠] c, F.A ![z,1,x] 2 ≠ 0 := by
  obtain ⟨s,_,he⟩ := h.card_bound (fun _ => 0) z
  have h₀ : c ∉ (s : Set ℂ) \ {c} := fun hn => hn.2 rfl
  have h₁ := (s.finite_toSet.diff (t := {c})).isClosed.isOpen_compl.mem_nhds h₀
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds h₁] with x hx hx'
  exact fun hz => hx' ⟨(he x).mpr hz,hx⟩

/-- At a real contact the first integral is still nonconstant on the fiber. -/
theorem RealBoxes.ordinary_near (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u)
    (hm : affinePoint (z,c) ∈ recenter K v w u) :
    ∃ᶠ x in 𝓝[≠] c, affinePoint (z,x) ∈ recenter K v w u ∧
      (centeredForm F v w u).A ![z,1,x] 2 ≠ 0 := by
  let g (x : ℂ) := x • v + (z • w + u)
  have he (x : ℂ) : g x = centeredMap v w u ![z,1,x] := by simp [g,centeredMap_apply,add_comm]
  have h₀ (x : ℂ) : (![z,1,x] : Vec) ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
  have hx : g c ≠ 0 := by
    rw [he]
    exact fun hz => h₀ c (hc.invertible.1 (hz.trans (map_zero _).symm))
  have hmem (x : ℂ) : affinePoint (z,x) ∈ recenter K v w u ↔ point (g x) ∈ K := by
    rw [he]
    exact hc.mem_recenter (h₀ x)
  have hg : AnalyticAt ℂ g c := (analyticAt_id.smul analyticAt_const).add analyticAt_const
  obtain ⟨H,hH,_,hreal⟩ := h.firstIntegral hr hx ((hmem _).mp hm)
  let f := H ∘ g
  have hf : AnalyticAt ℂ f c := hH.comp hg
  have hreal' : ∀ᶠ x in 𝓝 c, (affinePoint (z,x) ∈ recenter K v w u ↔ (f x).im = 0) ∧
      (deriv f x = 0 ↔ (centeredForm F v w u).A ![z,1,x] 2 = 0) := by
    filter_upwards [hg.continuousAt.eventually hreal,hg.continuousAt.eventually
      hH.eventually_analyticAt] with x hr' ha
    have hd : HasDerivAt g v x := by
      simpa [g] using ((hasDerivAt_id' x).smul_const v).add_const (z • w + u)
    refine ⟨(hmem x).trans hr'.1,?_⟩
    rw [(ha.differentiableAt.hasFDerivAt.comp_hasDerivAt x hd).deriv, hr'.2, he]
    rfl
  have hfinite := hc.atCenter.isolated_affine z c
  have hopen : 𝓝 (f c) ≤ map f (𝓝 c) := by
    refine hf.eventually_constant_or_nhds_le_map_nhds.resolve_left ?_
    intro hcon
    obtain ⟨x,hn,hr',heq⟩ := (hfinite.and ((hreal'.and
      hcon.eventually_nhds).filter_mono nhdsWithin_le_nhds)).exists
    apply hn
    apply hr'.2.mp
    exact (show f =ᶠ[𝓝 x] fun _ => f c from heq).deriv_eq.trans (deriv_const x _)
  apply Frequently.and_eventually _ hfinite
  intro hn
  have hh : ∀ᶠ x in 𝓝 c, (f x).im = 0 → f x = f c := by
    filter_upwards [hreal',eventually_nhdsWithin_iff.mp hn] with x hx he'
    intro hz
    by_cases he : x = c
    · rw [he]
    exact False.elim (he' he (hx.1.mpr hz))
  have hi : ∀ᶠ y in 𝓝 (f c), y.im = 0 → y = f c := hopen hh
  have ht : Tendsto (fun t : ℝ => f c + (t : ℂ)) (𝓝[≠] 0) (𝓝 (f c)) := by
    simpa using (Complex.continuous_ofReal.tendsto (0:ℝ)).const_add (f c)
      |>.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨t,ht',he⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually hi)).exists
  have hi' := hreal'.self_of_nhds.1.mp hm
  exact ht' (by simpa using he (by simp [hi']))

theorem RealBoxes.limiting_sides (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (sides : PencilSides (recenter K v w u))
    (hmeet : ∃ c, affinePoint (z,c) ∈ recenter K v w u) :
    ∀ i, ∃ a : ℂ, affinePoint (z,a) ∈ sides.side i := by
  obtain ⟨c,hc'⟩ := hmeet
  obtain ⟨b,hb,hn⟩ := (h.ordinary_near hr hc hc').exists
  obtain ⟨H,ha,hd,he⟩ := h.affine_straightening hr hc hb hn
  intro i
  obtain ⟨a,_,ha'⟩ := mem_closure_iff_nhds.mp (sides.accumulates i hb ha hd he) _ univ_mem
  exact ⟨a,ha'⟩

end Levi.ConePencil
