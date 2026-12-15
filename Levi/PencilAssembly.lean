import Levi.PencilCritical
import Levi.PencilRegular
import Levi.PencilCenterGluing
import Levi.PencilRecenter
import Levi.PencilDiscriminant

/-!
# The obstruction for a pencil of locally described metrics

All coefficients here are functions of the original form and the reduced
log metric. The exceptional set is determined by the polar polynomial
and the real hypersurface. No choice of a global coefficient, exceptional
set, residue, sign or limiting values enters the input.
-/
noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {M : Set P} {v w u : Vec}

/-- Multiple roots in the affine family. -/
def multiples (F : Form d) : Set ℂ :=
  {t | ∃ w, (affineFamily F (fun _ => 0)).p t w = 0 ∧
    deriv ((affineFamily F (fun _ => 0)).p t) w = 0}

def badParameters (F : Form d) (M : Set P) : Set ℂ :=
  multiples F ∪ contactValues F M

/-- Analytic input on the ordinary cuts, their degenerations and the one
distinguished member of the pencil. All three use the same metric. -/
structure PencilAtlas (F : Form d) (M : Set P) where
  U : ℂ × ℂ → ℝ
  distinguished : Distinguished F U
  regular : ∀ z ∉ badParameters F M, Nonempty (RegularCut F U z)
  curvature : ∀ t ∉ badParameters F M, ∀ w, affinePoint (t,w) ∉ M →
    FiberEquation (affineFamily F U) t w
  critical : ∀ z ∈ badParameters F M, Degeneration F M U (badParameters F M) z

/-- The last step in the centered coordinates. We use the actual affine
divisor, including all its moving roots even on disconnected cuts. -/
theorem no_pencil_atlas (hF : AtCenter F) (hM : ContactGeometry F M)
    (hs : ∀ w, (finiteFamily F (fun _ => 0)).p 0 w = 0 →
      deriv ((finiteFamily F (fun _ => 0)).p 0) w ≠ 0) :
    IsEmpty (PencilAtlas F M) := by
  constructor
  intro D
  obtain ⟨s,hd,he⟩ := hF.exact_finite_roots D.distinguished.V hs
  obtain ⟨C⟩ := D.distinguished.data_of_roots hs hF s hd (fun w hw => (he w).mp hw)
  have hm : (multiples F).Finite := hF.finite_multiple (fun _ => 0) (fun _ => 0) hs
  have ht : Thin (badParameters F M) := (Thin.of_finite hm).union hM.thin
  have hc : IsCompact (badParameters F M) := hm.isCompact.union hM.compact_values
  have hp (z : ℂ) (hz : z ∉ badParameters F M) :
      PositiveAt (baseSum (affineFamily F D.U)) z :=
    (D.regular z hz).elim fun A => A.positive hF
  have hsimp : ∀ t ∉ badParameters F M, SimpleSlice (affineFamily F D.U) t :=
    fun _ ht w hw hw' => ht (.inl ⟨w,hw,hw'⟩)
  obtain ⟨G,hG,hpos,hagree⟩ := extend_coefficient ht hc hp
    (fun z hz => (D.critical z hz).has_limit hF hM hsimp D.curvature)
  have hlim := inverse_chart_limit C.chart.residue (hagree.trans (invertForm_change _))
  apply no_positive_residue hG ht hpos (a := ((d:ℝ) + 2)^2/2) (by positivity)
  simpa only [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_ofNat] using hlim

theorem GenericCenter.no_atlas (hc : GenericCenter F M v w u)
    (ht : TangentTransverse F M v) (hk : IsCompact M)
    (hs : ∀ x : Vec, x ≠ 0 → point x ∈ M → pairing F x v = 0 → firstJet F x v v ≠ 0)
    (hr : ∀ p ∈ contactLocus (centeredForm F v w u) (recenter M v w u),
      RealStraightening (centeredForm F v w u) (recenter M v w u) p) :
    IsEmpty (PencilAtlas (centeredForm F v w u) (recenter M v w u)) :=
  no_pencil_atlas hc.normalized.atCenter
    (hc.geometry ht hk (hc.normalized.simple_of_jet hs) hr) (hc.finite_simple _)

end Levi.ConePencil
