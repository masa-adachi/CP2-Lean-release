import Levi.FrameField

/-!
# Plaque energy from local divergence presentations

A smooth lift of a projective chart can be chosen near each point.
For the first energy estimate we compare the symbol with the gradient in
that neighborhood. For second energy we shrink the neighborhood before
applying Proposition 5.2, keeping a single compact set for all directions.
-/
noncomputable section
namespace Levi.CP2
open Set Filter Topology Metric Levi.FlowBox Levi.Transverse Levi.Transverse.Plaque
open scoped Manifold ContDiff

local notation "X" => ℂ × ℂ
variable {I : Type*} {B : Boxes P I} {K : Set P} {Δ N : Operator} {u : P → ℝ}
  {d : ℕ} {F : Form d}

/-- A divergence presentation of the scalar operator near each box coordinate. -/
def LocalDivergence (D : Background B Δ) : Prop :=
  ∀ i z, z ∈ (B.e i).target →
    ∃ (U : Set X) (c : Basis (Fin 2 ⊕ Fin 2) ℝ X) (G : X → Bilinear (Cot X)) (J : X → ℝ),
      IsOpen U ∧ z ∈ U ∧ U ⊆ (B.e i).target ∧ ContDiffOn ℝ 1 G U ∧
      ContDiffOn ℝ 1 (fun y => J y * D.a i ((B.e i).symm y)) U ∧
      (∀ y ∈ U, ∀ l ≠ 0, 0 < G y l l) ∧ ContinuousOn J U ∧ (∀ y ∈ U, 0 < J y) ∧
      (∀ y ∈ U, ∀ f : P → ℝ, SmoothScalarAt f ((B.e i).symm y) →
        divFlux c G (fun w => f ((B.e i).symm w)) y = J y * Δ f ((B.e i).symm y))

theorem BoxDivergence.localDivergence {D : Background B Δ} (L : BoxDivergence D) :
    LocalDivergence D := by
  intro i z hz
  exact ⟨(B.e i).target, L.c, L.G i, L.J i, (B.e i).open_target, hz, Subset.rfl,
    L.smooth i, L.smoothB i, L.elliptic i, L.cont i, L.positive i, L.divergence i⟩

theorem LocalDivergence.controlsGradient {D : Background B Δ} (L : LocalDivergence D)
    (h : Presents F B) (hN : GradientIdentity Δ N) : ControlsGradient B N := by
  intro i x hi
  obtain ⟨U,c,G,J,ho,hx,hs,hg,_,hp,hj,_,hop⟩ := L i _ ((B.e i).map_source hi)
  refine gradient_bound_of_symbol (B := B) (i := i) (x := x)
    (ho.mem_nhds hx) hg.continuousOn hp hj ?_
  intro z hz f hf
  obtain ⟨hn,he⟩ := hN _ f hf
  refine ⟨hn,?_⟩
  have hf₀ := h.weight_pull_box ((B.e i).map_target (hs hz)) hf
  rw [(B.e i).right_inv (hs hz)] at hf₀
  have hf₂ : ContDiffAt ℝ 2 (fun y => f ((B.e i).symm y)) z :=
    hf₀.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hdiv := divFlux_sq c (hg.contDiffAt (ho.mem_nhds hz)) hf₂
  have hf' : SmoothScalarAt (fun y => f y * f y) ((B.e i).symm z) := hf.mul hf
  rw [hop z hz f hf,hop z hz _ hf',he] at hdiv
  dsimp only
  linarith only [hdiv]

theorem Background.local_energies (D : Background B Δ) (h : Presents F B)
    (hk : B.atlas.Witness K) {n : ℕ} {j : Fin n → I} {χ : Fin n → P → ℝ}
    (A : BoxPartition B K j χ)
    (hu : Corrected (D.initial h hk (disk_lifting hk) A) Δ N u)
    (hn : GradientIdentity Δ N) (L : LocalDivergence D) :
    BoxEnergy B K (fun i => D.plaqueQ K j χ i u) := by
  intro x hx i hi
  obtain ⟨V,hv,hV,hs,he⟩ :=
    D.first_energy h hk (disk_lifting hk) A hu (L.controlsGradient h hn) hx hi
  obtain ⟨U,c,G,J,ho,hx',_,hg,hb,hp,_,hpos,hop⟩ := L i _ ((B.e i).map_source hi)
  obtain ⟨W,⟨hw,hW⟩,hw'⟩ :=
    (compact_basis_nhds _).mem_iff.mp (inter_mem hv (ho.mem_nhds hx'))
  have hWV : W ⊆ V := hw'.trans inter_subset_left
  refine ⟨W,hw,hW,hWV.trans hs,he.mono hWV,?_⟩
  intro v hz
  have hT : domain (offTrace B K i) (V ∩ U) ⊆
      (B.e i).target ∩ (Prod.snd ⁻¹' offTrace B K i) :=
    fun _ h => ⟨hs h.1.1,h.2⟩
  exact proposition_5_2 c (transverse_open_of_witness hk i) (fun _ h => h.1)
    (hV.inter ho) hW hw' hz (hg.mono inter_subset_right) (hb.mono inter_subset_right)
    (fun z h => hp z h.2)
    (fun z h => mul_pos (hpos z h.2) (D.pos i _ ((B.e i).map_target (hs h.1))))
    (D.smooth_plaque h hk (disk_lifting hk) A hu hT)
    (D.div_plaque h hk (disk_lifting hk) A hu hT c J (fun z h => hop z h.1.2))
    (he.mono inter_subset_left)

end Levi.CP2
