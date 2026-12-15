import Levi.PencilObstruction
import Levi.PencilFiber
import Levi.NoEquation

/-!
# The projective input to the pencil obstruction

The exceptional direction lies at infinity in the affine base coordinate.
Define the coefficient in the other chart by pulling the one-form back by
inversion. The multiplicity of its exceptional pole will be computed from
the homogeneous defining form, using its radial identity.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {B : ℂ → ℂ} {z : ℂ}

/-- Pull a meromorphic or continuous one-form back under inversion, with
values at the origin left immaterial. -/
def invertForm (B : ℂ → ℂ) (t : ℂ) := -B t⁻¹ / t^2

theorem invertForm_change (B : ℂ → ℂ) :
    ∀ᶠ t in cocompact ℂ, B t = -invertForm B t⁻¹ / t^2 := by
  filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
  have hn : t ≠ 0 := ht
  unfold invertForm
  rw [inv_inv]
  field_simp

/-- Data in the chart of the center o = [0:0:1], with tangent line y = 0.
The last equality specifies the contribution of the unique nearby root
in the original frame. No implicit branch or pole is supplied. -/
structure CenterData (F : Form d) (B : ℂ → ℂ) where
  tangent : centerA F.A 0 = 0
  regular : centerC F.A 0 ≠ 0
  noninflection : fderiv ℂ (centerA F.A) 0 (1,0) ≠ 0
  H : ℂ × ℂ → ℝ
  metric : ContDiffAt ℝ 1 H 0
  other : ℂ → ℂ
  continuous : ContinuousAt other 0
  assemble : ∀ᶠ p in 𝓝 (0 : ℂ × ℂ), p.1 ≠ 0 → p.2 ≠ 0 → pencilP F.A p = 0 →
    invertForm B p.1 = frameCoeff (pencilP F.A) (pencilQ F.A)
      (fun q => H q - Real.log ‖q.2⁻¹ ^ (d+2)‖) p + other p.1

def CenterData.chart (C : CenterData F B) : ExceptionalChart d (invertForm B) :=
  ExceptionalChart.ofHomogeneous F.hom F.radial F.analytic C.tangent C.regular
    C.noninflection C.H C.metric C.other C.continuous C.assemble

theorem CenterData.equation_13 (C : CenterData F B) :
    ∃ R : ℂ → ℂ, ContinuousAt R 0 ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      invertForm B t = (((d : ℂ) + 2)^2/2) / t + R t :=
  C.chart.expansion

/-- At every regular parameter the base form is assembled from finitely many
cut domains. Each has its own bounded coordinate and its own list of tangencies. -/
structure RegularFiber (B : ℂ → ℂ) (z : ℂ) where
  count : ℕ
  pieces : Fin count → MetricFamily.Component z
  assemble : B =ᶠ[𝓝 z] fun t => ∑ i, ∑ j,
    ((pieces i).family.root ((pieces i).s j)).B t

def RegularFiber.chamber (D : RegularFiber B z) : Chamber B z where
  count := D.count
  domains i := (D.pieces i).toCutDomain
  formula := D.assemble

theorem RegularFiber.equation_9 (D : RegularFiber B z) :
    dbar B z = ↑(4 / Real.pi * ∑ i, (D.pieces i).toCutDomain.energy) :=
  D.chamber.equation_9

/-- The normalized residue in the cubic case. -/
theorem cubic_residue {G : Form 3} (C : CenterData G B) :
    Tendsto (fun t => t * invertForm B t) (𝓝[≠] 0) (𝓝 (25/2 : ℂ)) := by
  simpa only [show (((3 : ℕ) : ℂ) + 2)^2/2 = 25/2 by norm_num] using C.chart.residue

/-- A projective form with its normalized center and a family of regular
fibers cannot have all the required limits at the critical parameters. -/
theorem projective_obstruction (C : CenterData F B)
    {ι : Type*} [Fintype ι] {s : Set ℂ} (hs : s.Finite)
    {γ : ι → ℝ → ℂ} (hγ : ∀ i, ContDiffOn ℝ 1 (γ i) (Icc 0 1))
    (regular : ∀ z ∉ criticalSet s γ, Nonempty (RegularFiber B z))
    (limits : ∀ z ∈ criticalSet s γ, ∃ b, Tendsto B (𝓝[(criticalSet s γ)ᶜ] z) (𝓝 b)) :
    False :=
  pencil_obstruction_of_arcs C.chart (invertForm_change B) hs hγ
    (fun z hz => (regular z hz).map RegularFiber.chamber) limits

end Levi.ConePencil
