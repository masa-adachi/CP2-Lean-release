import Levi.NineJetContact
import Levi.NineDefs

/-!
# Normalized slope compatibility for recentered projective charts

The functions used in the majorant argument are the positive order
slope coefficients multiplied by powers of a holomorphic weight. Their
transformation formula follows from finite contact on the real graphs.
-/
noncomputable section
namespace Levi.CP2.Nine
open Set Filter Topology Metric Levi.Jets Levi.Jets.Change

theorem jets_analytic_at {f : X → ℂ} {p : X} {a b : ℝ} {z : ℂ} {h : ℂ → ℂ}
    (hf : Graph f a b) (hp : shift p z ∈ graphBox a b) (hh : AnalyticAt ℂ h z)
    (n : ℕ) : AnalyticAt ℂ (jets f p h n) z := by
  have ht : p.2 ∈ ball (0:ℝ) b := hp.2
  have hw : ball (0:ℂ) a ∈ 𝓝 (p.1 + z) := isOpen_ball.mem_nhds hp.1
  have hv : AnalyticAt ℂ (fun w => p.1+w) z := analyticAt_const.add analyticAt_id
  have hu : AnalyticAt ℂ (fun w => graphJet f (shift p w) n) z :=
    ((graphJet_holomorphic isOpen_ball isOpen_ball hf.smooth hf.hol hf.regular n ht).analyticAt
      hw).comp hv
  have h0 : AnalyticAt ℂ (fun w => graphSlope f (shift p w)) z :=
    ((plaqueSlope_holomorphic isOpen_ball hf.hol ht).analyticAt hw).comp hv
  have hs : AnalyticAt ℂ (fun w => if n = 0 then graphSlope f (shift p w) else 0) z := by
    by_cases hn : n = 0
    · simpa only [hn,if_true] using h0
    · simp only [hn,if_false]
      exact analyticAt_const
  exact (hu.sub hs).mul (hh.pow n)

private theorem ratio_analytic_center {a b c d : ℂ → ℂ}
    (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hc : AnalyticAt ℂ c 0) (hd : AnalyticAt ℂ d 0)
    (hr : a 0 ≠ 0) : AnalyticAt ℂ (ratio a b c d) (0,0) := by
  have hf : AnalyticAt ℂ (fun x : D₂ => x.1) (0,0) := analyticAt_fst
  have hg : AnalyticAt ℂ (fun x : D₂ => x.2) (0,0) := analyticAt_snd
  refine ((hc.comp_of_eq hf rfl).add ((hd.comp_of_eq hf rfl).mul hg)).div
    ((ha.comp_of_eq hf rfl).add ((hb.comp_of_eq hf rfl).mul hg)) ?_
  change a 0 + b 0 * 0 ≠ 0
  simpa using hr

theorem scaled_compatible {f F : X → ℂ} {a b A B : ℝ} {p q : X}
    {h Z Y a₀ a₁ b₀ b₁ : ℂ → ℂ} {c l : ℂ} {s : ℝ → ℝ}
    (hf : Graph f a b) (hq : q ∈ graphBox a b) (hF : Graph F A B) (hp : p ∈ graphBox A B)
    (hc : c ≠ 0) (hh : AnalyticAt ℂ h 0) (hn : h 0 ≠ 0)
    (hs0 : s 0 = 0) (hs : DifferentiableAt ℝ s 0)
    (hZ : AnalyticAt ℂ Z 0) (hY : AnalyticAt ℂ Y 0) (hz : Z 0 = 0)
    (ha₀ : AnalyticAt ℂ a₀ 0) (ha₁ : AnalyticAt ℂ a₁ 0)
    (hb₀ : AnalyticAt ℂ b₀ 0) (hb₁ : AnalyticAt ℂ b₁ 0) (hreg : a₀ 0 ≠ 0)
    (height : ∀ᶠ t in 𝓝 (0:ℝ), let y := arc f q c t;
      F (p.1+Z y,p.2+s t) - F (shift p (Z y)) = Y y * h (Z y))
    (slope : ∀ᶠ t in 𝓝 (0:ℝ), let y := arc f q c t;
      graphSlope f (q.1,q.2+t) - l = ratio a₀ a₁ b₀ b₁
        (y, graphSlope F (p.1+Z y,p.2+s t) - graphSlope F (shift p (Z y)))) :
    Nonempty (Compatible (coeff f q l c) (jets F p h) Z Y (ratio a₀ a₁ b₀ b₁)) := by
  obtain ⟨u,hu⟩ := Expansion.of_analytic ha₀
  obtain ⟨v,hv⟩ := Expansion.of_analytic ha₁
  obtain ⟨w,hw⟩ := Expansion.of_analytic hb₀
  obtain ⟨x,hx⟩ := Expansion.of_analytic hb₁
  let M : AnalyticMatrix :=
    ⟨⟨u,v,w,x,hu.center ▸ hreg⟩,a₀,a₁,b₀,b₁,hu,hv,hw,hx⟩
  have ht : Tendsto Z (𝓝 0) (𝓝 0) := by simpa only [hz] using hZ.continuousAt.tendsto
  obtain ⟨H⟩ := ChartContact.ofScaled (l := l) hf hq hF hp hc hh.continuousAt hn hs0 hs ht
    (ratio_analytic_center ha₀ ha₁ hb₀ hb₁ hreg) height slope
  have hp' : shift p 0 ∈ graphBox A B := by simpa [shift] using hp
  refine Compatible.of_contact (A := M) (old := coeff f q l c) (g := jets F p h)
    (Z := Z) (V := Y) H hZ hY (jets_analytic_at hF hp' hh) ?_
  exact Eventually.of_forall fun z => by simp [jets,coeff,graphJet,movingJet_zero]

end Levi.CP2.Nine
