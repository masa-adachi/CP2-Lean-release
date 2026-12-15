import Levi.AdaptedFrame
import Levi.Manuscript

/-!
# Reduction of §7 to contact estimates for the chosen views

The conormal, graph views and slope frames are chosen before imposing
any estimates. The remaining data are a common centered family with
controlled transitions and moving contacts for each chosen graph.
-/
noncomputable section
namespace Levi.CP2.Manuscript
open Set Levi.Jets

variable {K : Set P}

def chosenConormal (h : SmoothLeviFlat K) : P → P :=
  Classical.choose h.framed

theorem chosenConormal_carries (h : SmoothLeviFlat K) :
    Carries K (chosenConormal h) :=
  (Classical.choose_spec h.framed).1

theorem chosenConormal_at (h : SmoothLeviFlat K) (p : K) :
    Incident p (chosenConormal h p) ∧ ConormalAt K p (chosenConormal h p) :=
  (Classical.choose_spec h.framed).2.1 p p.property

def chosenView (h : SmoothLeviFlat K) : ∀ p : K, GraphView K p :=
  Classical.choose (Classical.choose_spec h.framed).2.2

def chosenFrame (h : SmoothLeviFlat K) : ∀ p : K, SlopeFrame (chosenView h p) (chosenConormal h) :=
  Classical.choice (Classical.choose_spec (Classical.choose_spec h.framed).2.2)

/-- Sufficient analytic input for §7. The centered family and radius are
common to all base points. The moving contact estimates may depend on
the chosen view, and apply throughout its graph box. -/
def ContactInput : Prop :=
  ∀ (K : Set P) (h : SmoothLeviFlat K),
    ∃ ι : Type, Nonempty ι ∧ ∃ (g : ι → ℕ → ℂ → ℂ) (R : ℝ),
      Nonempty (ContactCharts ι g R) ∧
        ∀ p : K, Nonempty (MovingContact ι
          (↥(graphBox (chosenView h p).a (chosenView h p).b)) g
          (fun q => graphJet (chosenView h p).f q.val))

theorem preparation_of_contact (ct : ContactInput) : Preparation := by
  intro K h
  obtain ⟨ι,hι,g,R,⟨C⟩,M⟩ := ct K h
  exact ⟨chosenConormal h,chosenConormal_carries h,
    ⟨⟨chosenView h,chosenFrame h,ι,hι,g,R,C,fun p => Classical.choice (M p)⟩⟩⟩

theorem theoremB_of_contact (a : Construction) (ct : ContactInput) (g : Globalization) :
    SmoothNonexistence :=
  theoremB_of_steps a (preparation_of_contact ct) g

end Levi.CP2.Manuscript
