import Levi.JCompact
import Levi.JPolar
import Levi.JLyapunov
import Levi.JMinimum

/-!
# A compactness proof of the Jouanolou sector exclusion

The sector and the Lyapunov function are from Corrêa–Reis, §§7–8.
For exclusion it suffices to work with first derivatives. Normalize the
sum of the moduli and fix one argument. Impose inward-pointing barriers
at small moduli and small adjacent sums. Minimize angular spread and then,
on a thin closed sublevel of the spread, minimize the Lyapunov function.
No long-time existence or uniform convergence of trajectories is used.
-/
noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology

variable {S : Set Vec} {d : ℕ} {a b δ : ℝ} {r θ : Tri}

def normR (r : Tri) : Tri := fun i => r i / ∑ j, r j
def fixT (θ : Tri) : Tri := fun i => θ i - θ 0

theorem normR_sum (h : (∑ i, r i) ≠ 0) : (∑ i, normR r i) = 1 := by
  simp only [normR, ← Finset.sum_div, div_self h]

theorem Trapped.normalize (hs : Trapped d S) (h : vec r θ ∈ S) :
    vec (normR r) (fixT θ) ∈ S := by
  have he : vec (normR r) (fixT θ) =
      polar (∑ j, r j)⁻¹ (-(θ 0)) • vec r θ := by
    funext i
    simp only [vec, normR, fixT, Pi.smul_apply, smul_eq_mul, polar_mul]
    rw [div_eq_mul_inv, mul_comm, sub_eq_add_neg, add_comm (θ i)]
  exact he.symm ▸ hs.scale h _

theorem Trapped.aligned (hs : Trapped d S) (hr : ∀ i, 0 < r i)
    (hv : vec r 0 ∈ S) : ¬ (r 0 = r 2 ∧ r 1 = r 2) := by
  rintro ⟨h0,h1⟩
  have hn : vec r 0 ≠ 0 := nonzero_of_coord (i := 2) (polar_ne (hr 2) _)
  apply hs.regular hv hn (((r 2 : ℝ) : ℂ)^d / (r 2 : ℂ))
  have h2 : (r 2 : ℂ) ≠ 0 := by exact_mod_cast (hr 2).ne'
  have e (i : Fin 3) : vec r 0 i = (r 2 : ℂ) := by
    fin_cases i <;> simp [vec, polar, h0, h1]
  funext i
  rw [Pi.smul_apply, smul_eq_mul]
  exact (congrArg (fun z : ℂ => z^d) (e (i+1))).trans
    (by rw [e, div_mul_cancel₀ _ h2])

theorem Trapped.descent (hs : Trapped d S) (hd : 2 ≤ d)
    (hδ : (d:ℝ)*δ < Real.pi / 2) (hpos : 0 < δ)
    (B : Barrier d (Real.cos ((d:ℝ)*δ)) a b)
    (p : Tri × Tri) (hp : p ∈ region d S a b δ) :
    ∃ f : ℝ → Tri × Tri, f 0 = p ∧ ContinuousAt f 0 ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ region d S a b δ) ∧
      (0 < spread p.2 → ∀ᶠ t in 𝓝[>] (0:ℝ), spread (f t).2 < spread p.2) ∧
      HasDerivAt (fun t => V d (f t).1) (slope d p.1 p.2) 0 := by
  obtain ⟨r,θ⟩ := p
  rcases hp with ⟨hb,hsum,hzero,hsp,hv⟩
  change (∑ i, r i) = 1 at hsum
  change θ 0 = 0 at hzero
  change spread θ ≤ δ at hsp
  have hr := B.pos hb
  obtain ⟨R,T,hR,hT,hRd,hTd,hRT⟩ := hs.polar_arc hr hv
  let F := fun t => normR (R t)
  let G := fun t => fixT (T t)
  have hF : F 0 = r := by ext i; simp [F,normR,hR,hsum]
  have hG : G 0 = θ := by ext i; simp [G,fixT,hT,hzero]
  have hFd : ∀ i, HasDerivAt (fun t => F t i) (radial d r (cosines d θ) i) 0 :=
    hasDeriv_normalized hsum hR hRd
  have hGc : ContinuousAt G 0 := continuousAt_pi.mpr fun i =>
    ((hTd i).sub (hTd 0)).continuousAt
  have hFc : ContinuousAt F 0 := continuousAt_pi.mpr fun i => (hFd i).continuousAt
  have hdec (hgt : 0 < spread θ) :
      ∀ᶠ t in 𝓝[>] (0:ℝ), spread (G t) < spread θ := by
    have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg d)) hδ
    exact spread_decreases hd hr hgt hlt hG (fun i => (hTd i).sub (hTd 0))
  refine ⟨fun t => (F t,G t),Prod.ext hF hG,hFc.prodMk_nhds hGc,?_,hdec,?_⟩
  · have hbound := B.eventually_bounds hb hsum (cosines_bound hd hδ hsp) hF hFd
    have hangle : ∀ᶠ t in 𝓝[>] (0:ℝ), spread (G t) ≤ δ := by
      rcases lt_or_ge 0 (spread θ) with hh|hh
      · exact (hdec hh).mono fun _ ht => ht.le.trans hsp
      have hm : spread (G 0) < δ := hG.symm ▸ lt_of_le_of_lt hh hpos
      exact (((continuous_spread.continuousAt.comp hGc).tendsto.eventually
        (gt_mem_nhds hm)).filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
    have hcont : ContinuousAt (fun t => ∑ i, R t i) 0 := by
      simp only [Fin.sum_univ_three]
      exact ((hRd 0).continuousAt.add (hRd 1).continuousAt).add (hRd 2).continuousAt
    have ht := hcont.eventually_ne (show (∑ i, R 0 i) ≠ 0 by rw [hR,hsum]; exact one_ne_zero)
    filter_upwards [hbound,hangle,(ht.and hRT).filter_mono nhdsWithin_le_nhds]
      with t ht' hangle' hvt
    exact ⟨ht', normR_sum hvt.1,sub_self _,hangle',hs.normalize hvt.2⟩
  · exact V_hasDerivAt (θ := θ) hd hr hF
      (C := ∑ j, r (j+1)^d * cosines d θ j) hFd

theorem Trapped.sector_impossible (hs : Trapped d S) (hd : 2 ≤ d)
    (hr : ∀ i, 0 < r i) (hsmall : (d:ℝ) * spread θ < Real.pi / 2)
    (hv : vec r θ ∈ S) : False := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨δ,hlt,hδ'⟩ := exists_between ((lt_div_iff₀' hd').mpr hsmall)
  have hδ := (lt_div_iff₀' hd').mp hδ'
  have hp := (spread_nonneg θ).trans_lt hlt
  have hc : 0 < Real.cos ((d:ℝ)*δ) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos,mul_pos hd' hp],hδ⟩
  have ht : 0 < ∑ i, r i := Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
  obtain ⟨a,b,B,hb⟩ := exists_barrier d hc (r := normR r) (fun i => div_pos (hr i) ht)
  have hn : (region d S a b δ).Nonempty := by
    refine ⟨(normR r,fixT θ),hb,normR_sum ht.ne',sub_self _,?_,hs.normalize hv⟩
    exact (spread_sub θ (θ 0)).le.trans hlt.le
  apply compact_descent (compact_region hs B) hn (fun p => spread p.2)
    (fun p => V d p.1) (fun p => slope d p.1 p.2)
    (continuous_spread.comp continuous_snd).continuousOn _ _
    (fun p _ => spread_nonneg p.2) _ (hs.descent hd hδ hp B)
  · exact fun p hh => ((V_continuousAt d (B.pos hh.1)).comp continuousAt_fst).continuousWithinAt
  · exact fun p hh => (slope_continuousAt d (B.pos hh.1) p.2).continuousWithinAt
  · rintro ⟨s,φ⟩ ⟨hbs,_,hφ,_,hvs⟩ he
    change φ 0 = 0 at hφ
    change spread φ = 0 at he
    have hφ0 : φ = 0 := by
      funext i
      change φ i = 0
      linarith only [sub_le_spread φ i 0, sub_le_spread φ 0 i, hφ, he]
    change slope d s φ < 0
    change vec s φ ∈ S at hvs
    rw [hφ0] at hvs ⊢
    exact slope_neg hd (B.pos hbs) (hs.aligned (B.pos hbs) hvs)

end Levi.CP2.Jouanolou
