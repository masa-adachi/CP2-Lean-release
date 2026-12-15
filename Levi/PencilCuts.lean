import Levi.PencilRawPiece
import Levi.PencilAssembly

/-!
# A cut described without moving roots

The chart domains cover the polar divisor at a single value of the base.
Disjointness and coverage are ordinary set conditions. We obtain the
branches, their number, and the flux estimates from this description.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set

variable {d : ℕ} {F : Form d} {U : ℂ × ℂ → ℝ} {z : ℂ}

structure CutCharts (F : Form d) (U : ℂ × ℂ → ℝ) (z : ℂ) where
  count : ℕ
  piece : Fin count → MetricFamily.RawPiece z
  W : Fin count → ℂ × ℂ → ℂ
  g : Fin count → ℂ × ℂ → ℂ
  charts : ∀ i, ∀ w ∈ (piece i).zeros, ∀ᶠ p in 𝓝 (z,w), (piece i).family.P p = 0 →
    ChartTransition (piece i).family (affineFamily F U) p id (W i) (g i)
  disjoint : ∀ i j, ∀ x ∈ (piece i).zeros, ∀ y ∈ (piece j).zeros,
    W i (z,x) = W j (z,y) → i = j ∧ x = y
  covers : ∀ w, (affineFamily F U).p z w = 0 → ∃ i, ∃ x ∈ (piece i).zeros, W i (z,x) = w

namespace CutCharts
variable (D : CutCharts F U z)

abbrev Index := Σ i, Fin (D.piece i).n

def location (a : D.Index) := D.W a.1 (z,(D.piece a.1).s a.2 z)

theorem changes (i : Fin D.count) (j : Fin (D.piece i).n) :
    ∀ᶠ t in 𝓝 z, ChartTransition (D.piece i).family (affineFamily F U)
      (t,(D.piece i).s j t) id (D.W i) (D.g i) := by
  have ht : Tendsto (fun t => (t,(D.piece i).s j t)) (𝓝 z) (𝓝 (z,(D.piece i).s j z)) :=
    (continuousAt_id.prodMk ((D.piece i).hol j).continuousAt).tendsto
  filter_upwards [ht.eventually (D.charts i _ ⟨(D.piece i).inside j,(D.piece i).zero j⟩),
    (D.piece i).roots j] with t hc hr
  exact hc hr

theorem injective : Function.Injective D.location := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  obtain ⟨rfl,hs⟩ := D.disjoint i k _ ⟨(D.piece i).inside j,(D.piece i).zero j⟩
    _ ⟨(D.piece k).inside l,(D.piece k).zero l⟩ he
  obtain rfl := (D.piece i).distinct hs
  rfl

theorem degree (hF : AtCenter F) (hs : SimpleSlice (affineFamily F U) z) :
    (∑ i, (D.piece i).n) = d := by
  obtain ⟨s,hd,he⟩ := hF.exact_affine_roots U z hs
  let f : D.Index → ↥s := fun a =>
    ⟨D.location a,(he _).mpr (D.changes a.1 a.2).self_of_nhds.target_root⟩
  have hb : Function.Bijective f := by
    refine ⟨fun _ _ h => D.injective (congrArg Subtype.val h),?_⟩
    rintro ⟨w,hw⟩
    obtain ⟨i,x,hx,h⟩ := D.covers w ((he _).mp hw)
    obtain ⟨j,hj⟩ := (D.piece i).exhaustive x hx.1 hx.2
    refine ⟨⟨i,j⟩,Subtype.ext ?_⟩
    change D.W i (z,(D.piece i).s j z) = w
    rw [hj,h]
  have hc := Fintype.card_congr (Equiv.ofBijective f hb)
  rw [Fintype.card_sigma,Fintype.card_coe,hd] at hc
  simpa only [Fintype.card_fin] using hc

def regular (hF : AtCenter F) (hs : SimpleSlice (affineFamily F U) z) :
    RegularCut F U z where
  count := D.count
  piece i := (D.piece i).toBounded
  W := D.W
  g := D.g
  charts := D.changes
  degree := D.degree hF hs
  distinct := D.injective

end CutCharts
end Levi.ConePencil
