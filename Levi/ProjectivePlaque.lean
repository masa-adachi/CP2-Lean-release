import Levi.PlaqueTheorem
import Levi.PlaqueFirst
import Levi.TransverseTheorem

/-!
# The corrected projective potential in Proposition 5.2

The coordinate identities are for the operator on all smooth germs
independently of K, the partition, or the solution. The same compact
neighborhood works for every real plaque direction.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric MeasureTheory Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped ContDiff Manifold

local notation "X" => ℂ × ℂ
variable {I : Type*} {B : Boxes P I} {K : Set P} {Δ N : Operator}
    {u : P → ℝ} {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    {d : ℕ} {F : Form d}

structure BoxDivergence (D : Background B Δ) where
  c : Basis (Fin 2 ⊕ Fin 2) ℝ X
  G : I → X → Bilinear (Cot X)
  J : I → X → ℝ
  smooth : ∀ i, ContDiffOn ℝ 1 (G i) (B.e i).target
  smoothB : ∀ i, ContDiffOn ℝ 1 (fun z => J i z * D.a i ((B.e i).symm z)) (B.e i).target
  elliptic : ∀ i z, z ∈ (B.e i).target → ∀ l ≠ 0, 0 < G i z l l
  cont : ∀ i, ContinuousOn (J i) (B.e i).target
  positive : ∀ i z, z ∈ (B.e i).target → 0 < J i z
  divergence : ∀ i z, z ∈ (B.e i).target → ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm z) →
    divFlux c (G i) (fun y => f ((B.e i).symm y)) z = J i z * Δ f ((B.e i).symm z)

def BoxEnergy (B : Boxes P I) (K : Set P) (q : I → X → ℝ) : Prop :=
  ∀ x ∈ K, ∀ i, x ∈ (B.e i).source → ∃ U ∈ 𝓝 (B.e i x),
    IsCompact U ∧ U ⊆ (B.e i).target ∧ FirstEnergy (offTrace B K i) U (q i) ∧
    ∀ v : X, v.2 = 0 → SecondEnergy (offTrace B K i) U (q i) v

theorem Background.box_energy (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hN : ControlsGradient B N) (L : BoxDivergence D) :
    BoxEnergy B K (fun i => D.plaqueQ K j χ i u) := by
  intro x hx i hi
  obtain ⟨V,hv,hV,hs,he⟩ := D.first_energy h hk (disk_lifting hk) A hu hN hx hi
  obtain ⟨U,⟨hu',hU⟩,hUV⟩ := (compact_basis_nhds _).mem_iff.mp hv
  refine ⟨U,hu',hU,hUV.trans hs,he.mono hUV,?_⟩
  intro v hz
  have hT : domain (offTrace B K i) V ⊆ (B.e i).target ∩ (Prod.snd ⁻¹' offTrace B K i) :=
    fun _ h => ⟨hs h.1,h.2⟩
  exact proposition_5_2 L.c (transverse_open_of_witness hk i) (fun _ h => h.1) hV hU hUV hz
    ((L.smooth i).mono hs) ((L.smoothB i).mono hs)
    (fun z h => L.elliptic i z (hs h))
    (fun z h => mul_pos (L.positive i z (hs h)) (D.pos i _ ((B.e i).map_target (hs h))))
    (D.smooth_plaque h hk (disk_lifting hk) A hu hT)
    (D.div_plaque h hk (disk_lifting hk) A hu hT L.c (L.J i)
      (fun z h => L.divergence i z (hs h.1))) he

end Levi.CP2
