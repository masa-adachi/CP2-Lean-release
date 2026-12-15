import Levi.Applications

/-!
# The two-torus argument in Part VI, page 11

We prove the determinant obstruction and descent from a dense family of
cosets. Existence of an averaged integral class, the intersection formula
for the two sections, and the elliptic geometry of *regular* fibers are
geometric hypotheses. No elliptic quotient is assumed before base points
have been eliminated.
-/
open Levi.Forms Levi.Applications Levi.Minimal Set
noncomputable section

namespace Levi.Gauss

def value (h : Herm) (u v w z : ℝ) :=
  h.a*(u^2+v^2) + h.b*(w^2+z^2) + 2*(u*(h.x*w-h.y*z)+v*(h.y*w+h.x*z))

def Positive (h : Herm) : Prop :=
  ∀ u v w z : ℝ, 0 < u^2+v^2+w^2+z^2 → 0 < value h u v w z

theorem complete_square (h : Herm) (u v w z : ℝ) :
    h.a * value h u v w z = (h.a*u+h.x*w-h.y*z)^2 +
      (h.a*v+h.y*w+h.x*z)^2 + h.wedge h / 2 * (w^2+z^2) := by
  unfold Herm.wedge value
  ring

theorem positive_of_square {h : Herm} (ha : 0 ≤ h.a) (hs : 0 < h.wedge h) :
    Positive h := by
  have hap : 0 < h.a := by
    apply lt_of_le_of_ne ha
    intro he
    unfold Herm.wedge at hs
    rw [← he] at hs
    nlinarith [sq_nonneg h.x, sq_nonneg h.y]
  intro u v w z hn
  by_cases hw : 0 < w^2+z^2
  · refine pos_of_mul_pos_right ?_ hap.le
    rw [complete_square]
    exact add_pos_of_nonneg_of_pos (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_pos (half_pos hs) hw)
  · have ew : w = 0 := by nlinarith [sq_nonneg z]
    have ez : z = 0 := by nlinarith [sq_nonneg w]
    subst w; subst z
    simp at hn
    simpa [value] using mul_pos hap hn

/-- The normalized Haar volume is one. The predicate records which constant
forms represent integral cohomology classes. -/
theorem nonprojective {integralClass : Herm → Prop} {h : Herm}
    (kodaira : ∀ k, integralClass k → ¬ Positive k)
    (hc : integralClass h) (ha : 0 ≤ h.a) : h.wedge h ≤ 0 :=
  le_of_not_gt fun hp => kodaira h hc (positive_of_square ha hp)

variable {X B D I T : Type*} [TopologicalSpace X] [TopologicalSpace T]

structure BaseLocus (X : Type*) (s : ℝ) where
  points : Finset X
  mult : X → ℝ
  positive : ∀ x ∈ points, 0 < mult x
  intersection : s = ∑ x ∈ points, mult x

variable {s : ℝ}

omit [TopologicalSpace X] in
theorem BaseLocus.free (P : BaseLocus X s) (hs : s ≤ 0) : P.points = ∅ := by
  by_contra h
  have hp := Finset.sum_pos P.positive (Finset.nonempty_iff_ne_empty.mpr h)
  exact not_lt.mpr hs (P.intersection.symm ▸ hp)

variable [AddCommGroup X] [ContinuousAdd X] [AddCommGroup B] [TopologicalSpace D] [T2Space D]

theorem descends {p : X →+ B} {G : X → D} {R : Set X}
    (onto : Function.Surjective p) (hg : Continuous G) (honto : Function.Surjective G)
    (dense : Dense R) (regular : ∀ x ∈ R, ∀ u, p u = 0 → G (x+u) = G x) :
    ∃ g : B → D, Function.Surjective g ∧ ∀ x, G x = g (p x) := by
  have inv (u : X) (hu : p u = 0) (x : X) : G (x+u) = G x := by
    have he : IsClosed {y : X | G (y+u) = G y} :=
      isClosed_eq (hg.comp (continuous_id.add continuous_const)) hg
    exact closure_minimal (fun y hy => regular y hy u hu) he (dense x)
  obtain ⟨f,hf⟩ := onto.hasRightInverse
  let g : B → D := fun b => G (f b)
  have eq (x : X) : G x = g (p x) := by
    have hz : p (f (p x) - x) = 0 := by rw [map_sub, hf (p x), sub_self]
    have e := inv _ hz x
    rw [add_sub_cancel] at e
    exact e.symm
  refine ⟨g, ?_, eq⟩
  intro d
  obtain ⟨x,hx⟩ := honto d
  exact ⟨p x, (eq x).symm.trans hx⟩

/-- Hypotheses for a now holomorphic Gauss map on the torus. R can be
the inverse image of the regular values. Local tangency means that the
fiber near a point of M is in the same leaf whenever G is vertical on it. -/
structure RegularFibers (F : Atlas X I T) (M : Set X) (B D : Type*)
    [AddCommGroup B] [TopologicalSpace D] where
  p : X →+ B
  onto : Function.Surjective p
  G : X → D
  hg : Continuous G
  gonto : Function.Surjective G
  R : Set X
  dense : Dense R
  regular : ∀ x ∈ R, ∀ u, p u = 0 → G (x+u) = G x
  vertical : D
  connected : ∀ b, IsPreconnected {x | p x = b}
  meets : ∀ b, ({x | p x = b} ∩ M).Nonempty
  tangent : ∀ b, (∀ x, p x = b → G x = vertical) →
    ∀ x ∈ {z | p z = b} ∩ M,
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ {z | p z = b} ⊆ F.leaf x

variable {F : Atlas X I T} {M : Set X}

theorem vertical_fiber (P : RegularFibers F M B D)
    (hm : IsClosed M) (sat : F.Saturated M) : ∃ b, {x | P.p x = b} ⊆ M := by
  obtain ⟨g,hg,hG⟩ := descends P.onto P.hg P.gonto P.dense P.regular
  obtain ⟨b,hb⟩ := hg P.vertical
  refine ⟨b, propagate hm sat (P.connected b) (P.meets b) (P.tangent b ?_)⟩
  intro x hx
  rw [hG, hx, hb]

theorem torus_fiber {Y : Type*} [MeasurableSpace Y] {μ : MeasureTheory.Measure Y}
    [MeasureTheory.IsFiniteMeasure μ] (C : Collar μ s)
    (L : BaseLocus X s) (P : L.points = ∅ → RegularFibers F M B D)
    (hm : IsClosed M) (sat : F.Saturated M) :
    ∃ p : X →+ B, Function.Surjective p ∧ ∃ b, {x | p x = b} ⊆ M := by
  let A := P (L.free C.nonpos)
  exact ⟨A.p, A.onto, vertical_fiber A hm sat⟩

theorem nonprojective_fiber {integralClass : Herm → Prop} {h : Herm}
    (kodaira : ∀ k, integralClass k → ¬ Positive k)
    (hc : integralClass h) (ha : 0 ≤ h.a)
    (L : BaseLocus X (h.wedge h)) (P : L.points = ∅ → RegularFibers F M B D)
    (hm : IsClosed M) (sat : F.Saturated M) :
    ∃ p : X →+ B, Function.Surjective p ∧ ∃ b, {x | p x = b} ⊆ M := by
  let A := P (L.free (nonprojective kodaira hc ha))
  exact ⟨A.p, A.onto, vertical_fiber A hm sat⟩

end Levi.Gauss
