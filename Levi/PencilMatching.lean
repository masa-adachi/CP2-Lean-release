import Levi.PencilHeight
import Levi.PencilLeafMotion

/-!
# Matching the two quotient estimates across the overlap

At height three evaluate the core quotient at a transported point.
At height one use a local inverse to go in the opposite direction.
Only bounded errors on two compact level sets are needed.
-/
noncomputable section
namespace Levi.ConePencil
open Set Filter Topology Metric
open scoped ContDiff

theorem compact_allowance {ι : Type} {l : Filter ι} {K : Set ℂ}
    {P : ι → ℂ → ℝ → Prop} (hk : IsCompact K)
    (hm : ∀ i w, Monotone (P i w))
    (hb : ∀ x ∈ K, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2 M) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ i in l, ∀ x ∈ K, P i x M := by
  refine hk.induction_on (p := fun V => ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t in l, ∀ x ∈ V, P t x M)
    ⟨0,le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨M,hn,ht⟩
    exact ⟨M,hn,ht.mono fun _ h x hx => h x (hst hx)⟩
  · rintro s t ⟨M,h₁,hs⟩ ⟨N,_,ht⟩
    refine ⟨max M N,h₁.trans (le_max_left _ _),?_⟩
    filter_upwards [hs,ht] with i hi hj
    rintro x (hx | hx)
    · exact hm i x (le_max_left _ _) (hi x hx)
    · exact hm i x (le_max_right _ _) (hj x hx)
  · intro x hx
    obtain ⟨M,hn,h⟩ := hb x hx
    obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp h
    exact ⟨{v | q v},mem_nhdsWithin_of_mem_nhds hq,M,hn,
      hp.mono fun _ ht _ hw => he ht hw⟩

variable {G : MetricFamily} {V : Set (ℂ × ℂ)} {z : ℂ} {D B : Set ℂ}
  {A : CollarMotion G V z B} {Y : HeightRegions D}
  {f g : (ℂ × ℝ) → ℂ → ℝ}

theorem CollarMotion.transport (A : CollarMotion G V z B) {w : ℂ} (hw : w ∈ A.W) :
    Tendsto (fun p : (ℂ × ℝ) × ℂ => A.T (p.1.1,p.2)) (paramFilter z ×ˢ 𝓝 w) (𝓝 w) := by
  have hc := (A.hol z (mem_ball_self A.pos) w hw).continuousAt.tendsto
  rw [A.initial _ hw] at hc
  exact hc.comp ((tendsto_fst.comp tendsto_fst).prodMk_nhds tendsto_snd)

namespace HeightRegions

private theorem abs_le_abs_sub_add_abs (x y : ℝ) : |x| ≤ |x-y| + |y| := by
  simpa only [sub_add_cancel] using abs_add_le (x-y) y

private theorem level_compact {r : ℝ} (Y : HeightRegions D) (hr : 0 < r) :
    IsCompact {w | Y.y w = r} :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_eq Y.cont continuous_const)
    (Y.bounded.subset fun w hw => (Y.positive w).mpr (hr.trans_eq (Eq.symm hw)))

def MatchError (A : CollarMotion G V z B) (D : Set ℂ)
    (f g : (ℂ × ℝ) → ℂ → ℝ) : Prop :=
  ∀ w ∈ D, w ∈ A.W → ∃ b : ℝ, Tendsto (fun q : (ℂ × ℝ) × ℂ =>
    g q.1 q.2 - f q.1 (A.T (q.1.1,q.2))) (paramFilter z ×ˢ 𝓝 w) (𝓝 b)

variable (hY : Y.Adapted A.W) (he : MatchError A D f g)
include hY he

theorem match_upper :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in paramFilter z, ∀ w, Y.y w = 3 →
      ∃ x ∈ Y.core, |g p w| ≤ |f p x| + L := by
  apply compact_allowance (P := fun p w L => ∃ x ∈ Y.core, |g p w| ≤ |f p x| + L)
    (Y.level_compact (by norm_num : (0:ℝ) < 3))
  · rintro i w a b hab ⟨x,hx,h⟩
    exact ⟨x,hx,h.trans (by gcongr)⟩
  intro w hw
  change Y.y w = 3 at hw
  have hd := (Y.positive w).mpr (by rw [hw]; norm_num)
  have hn := hY.near w hd hw.le
  obtain ⟨b,hb⟩ := he w hd hn
  have ht := Y.cont.continuousAt.tendsto.comp (A.transport hn)
  refine ⟨|b|+1,by positivity,?_⟩
  filter_upwards [hb.abs.eventually (gt_mem_nhds (lt_add_one |b|)),
    ht.eventually (lt_mem_nhds (show 1 < Y.y w by rw [hw]; norm_num))] with q hq hy
  refine ⟨A.T (q.1.1,q.2),show 1 ≤ Y.y (A.T (q.1.1,q.2)) from hy.le,?_⟩
  exact (abs_le_abs_sub_add_abs _ (f q.1 (A.T (q.1.1,q.2)))).trans
    ((add_le_add_right hq.le _).trans_eq (add_comm _ _))

theorem match_lower :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ p in paramFilter z, ∀ x, Y.y x = 1 →
      ∃ w ∈ Y.collar, Y.y w ≤ 2 ∧ |f p x| ≤ |g p w| + L := by
  apply compact_allowance (P := fun p x L =>
    ∃ w ∈ Y.collar, Y.y w ≤ 2 ∧ |f p x| ≤ |g p w| + L) (Y.level_compact zero_lt_one)
  · rintro i x a b hab ⟨w,hw,hy,h⟩
    exact ⟨w,hw,hy,h.trans (by gcongr)⟩
  intro x hx
  change Y.y x = 1 at hx
  have hd := (Y.positive x).mpr (by rw [hx]; norm_num)
  have hn := hY.near x hd (by rw [hx]; norm_num)
  obtain ⟨b,hb⟩ := he x hd hn
  obtain ⟨E,hE,he',hi⟩ := TransverseIntegral.inverse_chart_of_vertical
    (A.hol z (mem_ball_self A.pos) x hn) (A.vertical z (mem_ball_self A.pos) x hn)
  have heq : E (z,x) = (z,x) := (he' _).trans (Prod.ext rfl (A.initial x hn))
  have h₀ : E.symm (z,x) = (z,x) := by simpa only [heq] using E.left_inv hE
  rw [A.initial x hn] at hi
  have hq : Tendsto (fun q : (ℂ × ℝ) × ℂ => (q.1.1,q.2)) (paramFilter z ×ˢ 𝓝 x) (𝓝 (z,x)) :=
    (tendsto_fst.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hv := hi.continuousAt.tendsto.comp hq
  rw [h₀] at hv
  have hh := hb.comp (tendsto_fst.prodMk hv.snd_nhds)
  have hy := Y.cont.continuousAt.tendsto.comp hv.snd_nhds
  have hm : (z,x) ∈ E.target := heq ▸ E.map_source hE
  refine ⟨|b|+1,by positivity,?_⟩
  filter_upwards [hh.abs.eventually (gt_mem_nhds (lt_add_one |b|)),
    hy.eventually (lt_mem_nhds (show 0 < Y.y x by rw [hx]; norm_num)),
    hy.eventually (gt_mem_nhds (show Y.y x < 2 by rw [hx]; norm_num)),
    hq.eventually (E.open_target.eventually_mem hm)] with q h ha h' hm'
  let w := (E.symm (q.1.1,q.2)).2
  have hi' := (he' _).symm.trans (E.right_inv hm')
  have ht : A.T (q.1.1,w) = q.2 :=
    (congrArg A.T (show (q.1.1,w) = E.symm (q.1.1,q.2) from Prod.ext (congrArg Prod.fst hi').symm rfl)).trans (congrArg Prod.snd hi')
  change |g q.1 w - f q.1 (A.T (q.1.1,w))| < |b| + 1 at h
  rw [ht,abs_sub_comm] at h
  exact ⟨w,⟨ha,h'.trans (by norm_num)⟩,h'.le,(abs_le_abs_sub_add_abs _ (g q.1 w)).trans
    ((add_le_add_right h.le _).trans_eq (add_comm _ _))⟩

end HeightRegions
end Levi.ConePencil
