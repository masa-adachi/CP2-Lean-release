import Levi.JNear
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Linear contraction at every affine Jouanolou singularity

At a normalized zero (x,y,1) the coordinates x and y both have modulus
one. Multiplication by the scalar y makes the two off-diagonal entries
of the linearization negative conjugates. Their contributions cancel
in the real Hermitian pairing.
-/

noncomputable section
namespace Levi.CP2.Jouanolou
open Set Filter Topology
open scoped ComplexConjugate

private theorem decompose {v : Vec} (hv : v 2 = 1) : v = ![v 0,v 1,1] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hv

private theorem coords {d : ℕ} {v : Vec} (hv : v 2 = 1) (hs : (form d).A v = 0) :
    v 0 ^ (d^2+d+1) = 1 ∧ v 1 = (v 0 ^ d)⁻¹ :=
  (affine_zero d (v 0) (v 1)).mp (by rwa [← decompose hv])

theorem singular_norm {d : ℕ} {v : Vec} (hv : v 2 = 1) (hs : (form d).A v = 0) :
    ‖v‖ = 1 := by
  obtain ⟨hx,hy⟩ := coords hv hs
  have hnx := Complex.norm_eq_one_of_pow_eq_one hx (Nat.succ_ne_zero _)
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact hnx.le
    · change ‖v 1‖ ≤ 1
      rw [hy,norm_inv,norm_pow,hnx,one_pow,inv_one]
    · change ‖v 2‖ ≤ 1
      rw [hv,norm_one]
  · exact hnx.ge.trans (norm_le_pi_norm v 0)

theorem isolated_affine_zero {d : ℕ} {v : Vec} (_hv : v 2 = 1) (_hs : (form d).A v = 0) :
    ∀ᶠ u in 𝓝 v, u 2 = 1 → (form d).A u = 0 → u = v := by
  let T := (fun z : ℂ => (![z,(z^d)⁻¹,1] : Vec)) ''
    (Polynomial.nthRootsFinset (d^2+d+1) (1:ℂ) : Set ℂ)
  have hT : T.Finite := (Finset.finite_toSet _).image _
  have hmem (u : Vec) (hu : u 2 = 1) (h : (form d).A u = 0) : u ∈ T := by
    obtain ⟨hx,hy⟩ := coords hu h
    refine ⟨u 0, (Polynomial.mem_nthRootsFinset (Nat.succ_pos _) _).mpr hx,?_⟩
    change (![u 0,(u 0 ^ d)⁻¹,1] : Vec) = u
    rw [← hy,← decompose hu]
  have hnb : (T \ {v})ᶜ ∈ 𝓝 v :=
    (hT.diff (t := {v})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [hnb] with u hu hu' h
  exact by_contra fun hn => hu ⟨hmem u hu' h,hn⟩

private theorem phases {d : ℕ} (hd : 2 ≤ d) {v : Vec} (hv : v 2 = 1)
    (hs : (form d).A v = 0) :
    v 0 ^ d * v 1 = 1 ∧ v 1 * v 0 ^ (d-1) * v 1 = conj (v 1 ^ d) := by
  have ha := congrFun hs 0
  have hb := congrFun hs 1
  change v 1 * v 0 ^ d - v 2 * v 2 ^ d = 0 at ha
  change v 2 * v 1 ^ d - v 0 * v 0 ^ d = 0 at hb
  rw [hv,one_pow,one_mul,mul_comm,sub_eq_zero] at ha
  rw [hv,one_mul,sub_eq_zero] at hb
  refine ⟨ha,?_⟩
  obtain ⟨hx,hy⟩ := coords hv hs
  have hn : ‖v 1 ^ d‖ = 1 := by
    rw [hy,norm_pow,norm_inv,norm_pow,Complex.norm_eq_one_of_pow_eq_one hx
      (Nat.succ_ne_zero _),one_pow,inv_one,one_pow]
  rw [← Complex.inv_eq_conj hn]
  apply eq_inv_of_mul_eq_one_right
  rw [hb]
  calc
    _ = (v 0 ^ d * v 1) * (v 0 * v 0 ^ (d-1) * v 1) := by ring
    _ = 1 := by rw [← pow_succ',Nat.sub_add_cancel (by omega),ha,one_mul]

private theorem sink_re (d : ℕ) (x y a : ℂ) :
    (conj x * (-(d+1:ℂ) * x + (d:ℂ) * a * y)).re +
      (conj y * (-(d:ℂ) * conj a * x - y)).re =
       -((d:ℝ)+1) * Complex.normSq x - Complex.normSq y := by
  let z := (d:ℂ) * a * conj x * y
  have he : conj x * (-(d+1:ℂ) * x + (d:ℂ) * a * y) +
      conj y * (-(d:ℂ) * conj a * x - y) =
      -((d:ℂ)+1) * (x * conj x) - y * conj y + (z - conj z) := by
    simp only [z,map_mul,map_natCast,starRingEnd_self_apply]
    ring
  rw [← Complex.add_re,he,Complex.mul_conj,Complex.mul_conj,
    Complex.add_re,Complex.sub_re z (conj z),Complex.conj_re,sub_self,add_zero]
  simp [Complex.mul_re]

private theorem sink_formula {d : ℕ} (hd : 2 ≤ d) {v : Vec} (hv : v 2 = 1)
    (hs : (form d).A v = 0) (w : Vec) (hw : w 2 = 0) :
    pair w ((fderiv ℂ (field (form d)) v) (v 1 • w)) =
      -((d:ℝ)+1) * Complex.normSq (w 0) - Complex.normSq (w 1) := by
  obtain ⟨ha,hb⟩ := phases hd hv hs
  let γ := fun t : ℂ => v + t • (v 1 • w)
  have hγ : HasDerivAt γ (v 1 • w) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℂ)).smul_const (v 1 • w)).const_add v
  have h0 : γ 0 = v := by simp [γ]
  have hf : DifferentiableAt ℂ (field (form d)) v := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact (form d).entire 1 v
    · exact ((form d).entire 0 v).neg
    · exact differentiableAt_const _
  let D := (fderiv ℂ (field (form d)) v) (v 1 • w)
  have hD : HasDerivAt (field (form d) ∘ γ) D 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq _ hγ h0.symm
  have hγi := hasDerivAt_pi.mp hγ
  have he0 : D 0 = -(d+1:ℂ) * w 0 + (d:ℂ) * v 1 ^ d * w 1 := by
    have h := ((hγi 2).mul ((hγi 1).pow d)).sub ((hγi 0).mul ((hγi 0).pow d))
    apply (hasDerivAt_pi.mp hD 0).unique
    apply h.congr_deriv
    simp only [h0,Pi.smul_apply,smul_eq_mul,hw,hv,mul_zero,zero_mul,mul_one,one_mul,
      add_zero,zero_add]
    have hpow (x : ℂ) : x * x^(d-1) = x^d := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    calc
      _ = (d:ℂ) * (v 1 * v 1^(d-1)) * w 1 -
        ((v 0 ^ d * v 1) * w 0 + d * ((v 0 * v 0^(d-1)) * v 1) * w 0) := by ring
      _ = _ := by rw [hpow,hpow,ha]; ring
  have he1 : D 1 = -(d:ℂ) * conj (v 1 ^ d) * w 0 - w 1 := by
    have h := (((hγi 1).mul ((hγi 0).pow d)).sub ((hγi 2).mul ((hγi 2).pow d))).neg
    apply (hasDerivAt_pi.mp hD 1).unique
    apply h.congr_deriv
    simp only [h0,Pi.smul_apply,smul_eq_mul,hw,hv,mul_zero,zero_mul,mul_one,one_mul,
      add_zero,zero_add]
    calc
      _ = -((v 0 ^ d * v 1) * w 1 + d * (v 1 * v 0 ^ (d-1) * v 1) * w 0) := by ring
      _ = _ := by rw [ha,hb]; ring
  change pair w D = _
  rw [pair,Fin.sum_univ_three,he0,he1,hw,star_zero,zero_mul,Complex.zero_re,add_zero,
    Complex.star_def]
  exact sink_re d (w 0) (w 1) (v 1 ^ d)

theorem linear_sink {d : ℕ} (hd : 2 ≤ d) {v : Vec} (hv : v 2 = 1) (hs : (form d).A v = 0) :
    ∃ a : ℂ, ∀ w : Vec, w 2 = 0 → w ≠ 0 →
      pair w ((fderiv ℂ (field (form d)) v) (a • w)) < 0 := by
  refine ⟨v 1,?_⟩
  intro w hw hn
  rw [sink_formula hd hv hs w hw]
  have hpos : 0 < (d:ℝ) + 1 := by positivity
  apply sub_neg.mpr
  by_cases hz : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h
      apply hn
      funext i
      fin_cases i
      · exact hz
      · exact h
      · exact hw
    rw [hz,map_zero,mul_zero]
    exact Complex.normSq_pos.mpr h1
  · exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hpos)
        (Complex.normSq_pos.mpr hz)).trans_le (Complex.normSq_nonneg _)

end Levi.CP2.Jouanolou
