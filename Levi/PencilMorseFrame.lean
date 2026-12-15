import Levi.PencilParametric

/-!
# Affine first integrals at real tangencies

A plaque chart in the original ambient space yields a holomorphic first
integral in the affine pencil. Its vertical and horizontal derivatives
use the same unit. We keep the equivalence with the real level set in
both directions to transport boundary estimates on each ordinary fiber.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Set Filter Topology

variable {d : ℕ} {F : Form d} {K : Set P} {v w u : Vec} {p : ℂ × ℂ}

/-- A transverse first integral, centered by subtracting a real constant. -/
structure AffineIntegral (F : Form d) (K : Set P) (p : ℂ × ℂ) where
  V : ℂ × ℂ → ℂ
  g : ℂ × ℂ → ℂ
  hol : AnalyticAt ℂ V p
  unit : AnalyticAt ℂ g p
  regular : g p ≠ 0
  zero : V p = 0
  horizontal_ne : fderiv ℂ V p (1,0) ≠ 0
  real : ∀ᶠ y in 𝓝 p, affinePoint y ∈ K ↔ (V y).im = 0
  vertical : ∀ᶠ y in 𝓝 p, fderiv ℂ V y (0,1) = g y * F.A ![y.1,1,y.2] 2
  horizontal : ∀ᶠ y in 𝓝 p, fderiv ℂ V y (1,0) = g y * F.A ![y.1,1,y.2] 0

/-- The conormal kernel identities hold at every nearby affine point. -/
private theorem affine_firstIntegral (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (hm : affinePoint p ∈ recenter K v w u) :
    let B := fun a : ℂ × ℂ => (centeredForm F v w u).A ![a.1,1,a.2]
    ∃ V : ℂ × ℂ → ℂ, AnalyticAt ℂ V p ∧ V p = 0 ∧ B p ≠ 0 ∧
    ∀ᶠ a in 𝓝 p, (affinePoint a ∈ recenter K v w u ↔ (V a).im = 0) ∧
      ∀ e : ℂ × ℂ, fderiv ℂ V a e = 0 ↔ e.1 * B a 0 + e.2 * B a 2 = 0 := by
  let D : (ℂ × ℂ) →L[ℂ] Vec := (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight w +
    (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight v
  let g := fun q => D q + u
  have he (q : ℂ × ℂ) : g q = centeredMap v w u ![q.1,1,q.2] := by
    change q.1 • w + q.2 • v + u = _
    simp [centeredMap_apply,add_right_comm]
  have h₀ (q : ℂ × ℂ) : (![q.1,1,q.2] : Vec) ≠ 0 := nonzero_of_coord (i := 1) one_ne_zero
  have hx : g p ≠ 0 := by
    rw [he]
    exact fun hz => h₀ p (hc.invertible.1 (hz.trans (map_zero _).symm))
  have hmem (q : ℂ × ℂ) : affinePoint q ∈ recenter K v w u ↔ point (g q) ∈ K := by
    rw [he]
    exact hc.mem_recenter (h₀ q)
  have hg : AnalyticAt ℂ g p := (D.analyticAt _).add analyticAt_const
  obtain ⟨H,hH,hA,hreal⟩ := h.firstIntegral hr hx ((hmem _).mp hm)
  have him := hreal.self_of_nhds.1.mp ((hmem _).mp hm)
  let V := fun q => H (g q) - H (g p)
  refine ⟨V,(hH.comp hg).sub analyticAt_const,sub_self _,?_,?_⟩
  · intro hzero
    have hall (e : Vec) : pairing F (g p) e = 0 := by
      obtain ⟨a,rfl⟩ := hc.invertible.2 e
      rw [he,centeredMap_apply v w u a,pairing_add,pairing_add,pairing_smul,pairing_smul,
        pairing_smul]
      have h₀ : pairing F (centeredMap v w u ![p.1,1,p.2]) w = 0 := congrFun hzero 0
      have h₁ : pairing F (centeredMap v w u ![p.1,1,p.2]) u = 0 := congrFun hzero 1
      have h₂ : pairing F (centeredMap v w u ![p.1,1,p.2]) v = 0 := congrFun hzero 2
      simp [h₀,h₁,h₂]
    apply hA
    funext i
    simpa [pairing,Pi.single_apply] using hall (Pi.single i 1)
  · filter_upwards [hg.continuousAt.eventually hreal,
      hg.continuousAt.eventually hH.eventually_analyticAt] with a ha ha'
    refine ⟨by simp [V,him,hmem,ha.1],?_⟩
    intro e
    have hd := (ha'.differentiableAt.hasFDerivAt.comp a
      (D.hasFDerivAt.add_const u)).sub_const (H (g p))
    change fderiv ℂ (fun y => (H ∘ g) y - H (g p)) a e = 0 ↔ _
    rw [hd.fderiv,ContinuousLinearMap.comp_apply,ha.2,he,
      show D e = e.1 • w + e.2 • v from rfl,pairing_add,pairing_smul,pairing_smul]
    rfl

/-- At a real contact the horizontal derivative supplies a holomorphic unit. -/
theorem RealBoxes.contact_integral (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u)
    (hp : p ∈ contactLocus (centeredForm F v w u) (recenter K v w u)) :
    Nonempty (AffineIntegral (centeredForm F v w u) (recenter K v w u) p) := by
  let G := centeredForm F v w u
  let B := fun a : ℂ × ℂ => G.A ![a.1,1,a.2]
  obtain ⟨V,hV,hz,hB,he⟩ := affine_firstIntegral h hr hc (p := p) hp.1
  have h₂ : B p 2 = 0 := hp.2
  have h₀ : B p 0 ≠ 0 := by
    intro hh
    have hrad := G.radial ![p.1,1,p.2]
    change G.A ![p.1,1,p.2] 0 = 0 at hh
    change G.A ![p.1,1,p.2] 2 = 0 at h₂
    simp [Fin.sum_univ_three,hh,h₂] at hrad
    apply hB
    funext i
    match i with
    | 0 => exact hh
    | 1 => exact hrad
    | 2 => exact h₂
  have hQ : AnalyticAt ℂ (fun y => B y 0) p := affine_hol G _ _
  let H := fun y => fderiv ℂ V y (1,0)
  have hH : AnalyticAt ℂ H p :=
    ((ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)).analyticAt _).comp hV.fderiv
  have hn : H p ≠ 0 := fun hh => h₀ (by simpa using (he.self_of_nhds.2 (1,0)).mp hh)
  refine ⟨⟨V,fun y => H y / B y 0,hV,hH.div hQ h₀,div_ne_zero hn h₀,hz,hn,
    he.mono fun _ hy => hy.1,?_,?_⟩⟩
  · filter_upwards [he,hQ.continuousAt.eventually_ne h₀] with y hy hy'
    have hd : (B y 2,-B y 0) =
        B y 2 • ((1,0) : ℂ × ℂ) + (-B y 0) • ((0,1) : ℂ × ℂ) := by simp
    have hc' := (hy.2 (B y 2,-B y 0)).mpr (by change B y 2 * B y 0 + -B y 0 * B y 2 = 0; ring)
    rw [hd,map_add,map_smul,map_smul] at hc'
    change B y 2 * H y + -B y 0 * fderiv ℂ V y (0,1) = 0 at hc'
    change fderiv ℂ V y (0,1) = H y / B y 0 * B y 2
    field_simp
    linear_combination -hc'
  · filter_upwards [hQ.continuousAt.eventually_ne h₀] with y hy
    exact (div_mul_cancel₀ (H y) hy).symm


namespace AffineIntegral
variable (A : AffineIntegral F K p)

def shifted (x : ℂ × ℂ) := A.V (x+p)

theorem centered : A.shifted 0 = 0 := by simp [shifted,A.zero]

theorem chart (hp : p ∈ contactLocus F K)
    (hs : fderiv ℂ (fun x : ℂ × ℂ => F.A ![x.1,1,x.2] 2) p (0,1) ≠ 0) :
    Nonempty (ContactChart A.shifted) := by
  let T := fun y : ℂ × ℂ => y+p
  have hT : AnalyticAt ℂ T 0 := analyticAt_id.add analyticAt_const
  have h0 : T 0 = p := zero_add _
  have hV : AnalyticAt ℂ A.V (T 0) := by rw [h0]; exact A.hol
  have hder (x : ℂ × ℂ) (h : AnalyticAt ℂ A.V (T x)) :
      fderiv ℂ A.shifted x = fderiv ℂ A.V (T x) := by
    have he := (h.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℂ) x).add_const p)).fderiv
    exact he.trans (by apply ContinuousLinearMap.ext; intro u; rfl)
  have hc : contactW A.shifted 0 = 0 := by
    rw [contactW,hder 0 hV,h0,A.vertical.self_of_nhds,hp.2,mul_zero]
  refine normal_form (hV.comp hT) hc ?_ (by rw [hder 0 hV,h0]; exact A.horizontal_ne)
  let P := fun y : ℂ × ℂ => F.A ![y.1,1,y.2] 2
  have ht : Tendsto T (𝓝 0) (𝓝 p) := h0 ▸ hT.continuousAt.tendsto
  have he : contactW A.shifted =ᶠ[𝓝 0] ((fun y => A.g y * P y) ∘ T) := by
    filter_upwards [ht.eventually A.vertical,ht.eventually A.hol.eventually_analyticAt]
      with y hy hy'
    rw [contactW,hder y hy']
    exact hy
  have hd : DifferentiableAt ℂ (fun y => A.g y * P y) (T 0) := by
    rw [h0]
    exact A.unit.differentiableAt.mul (affine_diff F _ _)
  change fderiv ℂ (contactW A.shifted) 0 (0,1) ≠ 0
  rw [he.fderiv_eq,fderiv_comp _ hd hT.differentiableAt,h0,
    show fderiv ℂ T 0 = _ from ((hasFDerivAt_id (𝕜 := ℂ) (0:ℂ × ℂ)).add_const p).fderiv,
    ContinuousLinearMap.comp_apply,fderiv_mul A.unit.differentiableAt (show DifferentiableAt ℂ P p
      from affine_diff F _ _)]
  simpa [show P p = 0 from hp.2] using mul_ne_zero A.regular hs

end AffineIntegral

/-- A real fold in the original parameter and the affine fiber. -/
structure MorseChart (F : Form d) (M : Set P) (z c : ℂ) where
  I : AffineIntegral F M (z,c)
  A : ContactChart I.shifted

theorem RealBoxes.morse_chart (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u) (hj : SimpleContacts F K v) {z c : ℂ}
    (hp : (z,c) ∈ contactLocus (centeredForm F v w u) (recenter K v w u)) :
    Nonempty (MorseChart (centeredForm F v w u) (recenter K v w u) z c) := by
  obtain ⟨I⟩ := h.contact_integral hr hc hp
  obtain ⟨A⟩ := I.chart hp (hc.simple_of_jet hj _ hp)
  exact ⟨I,A⟩

end Levi.ConePencil
