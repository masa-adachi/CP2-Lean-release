import Levi.PencilSurvivorCore
import Levi.PencilMorsePiece
import Levi.PencilMorseFrame

/-!
# A common collar at every real point of a limiting fiber

The first integral can fail to be a coordinate at a tangency. Its restriction
to the fiber still has an isolated zero. On a small surrounding circle it
is bounded away from zero, uniformly in the parameter. The preimages of
a smaller disk give local pieces for the comparison theorem, which allows
interior critical points. The same argument thus applies on and off the
contact locus, without making a choice of inverse branches.
-/

noncomputable section
namespace Levi.ConePencil
open Levi.CP2 Filter Topology Set Metric

variable {d : ℕ} {F : Form d} {M K : Set P} {z c : ℂ} {v w u : Vec}

/-- The frame of a first integral, allowing arbitrary contact order. -/
structure CollarFrame (F : Form d) (M : Set P) (z c : ℂ) where
  V : ℂ × ℂ → ℂ
  g : ℂ × ℂ → ℂ
  hol : AnalyticAt ℂ V (z,c)
  unit : AnalyticAt ℂ g (z,c)
  regular : g (z,c) ≠ 0
  zero : V (z,c) = 0
  real : ∀ᶠ y in 𝓝 (z,c), affinePoint y ∈ M ↔ (V y).im = 0
  vertical : ∀ᶠ y in 𝓝 (z,c), fderiv ℂ V y (0,1) = g y * F.A ![y.1,1,y.2] 2

theorem RealBoxes.collar_frame (h : RealBoxes F K)
    (hr : ∀ x (hx : x ≠ 0), mk x hx ∈ K → F.A x ≠ 0)
    (hc : NormalizedCenter F v w u)
    (hm : affinePoint (z,c) ∈ recenter K v w u) :
    Nonempty (CollarFrame (centeredForm F v w u) (recenter K v w u) z c) := by
  let G := centeredForm F v w u
  by_cases hn : G.A ![z,1,c] 2 = 0
  · obtain ⟨A⟩ := h.contact_integral hr hc (p := (z,c)) ⟨hm,hn⟩
    exact ⟨⟨A.V,A.g,A.hol,A.unit,A.regular,A.zero,A.real,A.vertical⟩⟩
  obtain ⟨H,hH,hd,he⟩ := h.affine_straightening hr hc hm hn
  let V := fun p => H p - H (z,c)
  let P := fun p : ℂ × ℂ => G.A ![p.1,1,p.2] 2
  let D := fun p => fderiv ℂ V p (0,1)
  have hp : AnalyticAt ℂ P (z,c) := affine_hol G _ _
  have hv : AnalyticAt ℂ V (z,c) := hH.sub analyticAt_const
  have hD : AnalyticAt ℂ D (z,c) :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0,1) : ℂ × ℂ)).analyticAt _).comp hv.fderiv
  have hn' : D (z,c) ≠ 0 := by
    change fderiv ℂ (fun p => H p - H (z,c)) (z,c) (0,1) ≠ 0
    rwa [(hH.differentiableAt.hasFDerivAt.sub_const (H (z,c))).fderiv]
  refine ⟨⟨V,fun p => D p / P p,hv,hD.div hp hn,div_ne_zero hn' hn,sub_self _,?_,?_⟩⟩
  · filter_upwards [he] with p hp'
    simpa [V,he.self_of_nhds.mp hm] using hp'
  · filter_upwards [hp.continuousAt.eventually_ne hn] with p hp'
    exact (div_mul_cancel₀ (D p) hp').symm

namespace CollarFrame
variable (A : CollarFrame F M z c)

private theorem slice :
    ∀ᶠ p in 𝓝 (z,c), SliceFrame F M p.1 (fun y => A.V (p.1,y)) id
      (fun y => A.g (p.1,y)) (fun y => A.V (p.1,y)) p.2 := by
  filter_upwards [A.hol.eventually_analyticAt.eventually_nhds,A.unit.eventually_analyticAt,
    A.unit.continuousAt.eventually_ne A.regular,A.real.eventually_nhds,
    A.vertical.eventually_nhds] with p ha hb hn hr hv
  have hy : AnalyticAt ℂ (fun y => (p.1,y)) p.2 := analyticAt_const.prod analyticAt_id
  refine ⟨ha.self_of_nhds.comp hy,hb.comp hy,hn,analyticAt_id,EventuallyEq.rfl,?_,
    hy.continuousAt.eventually hr⟩
  filter_upwards [hy.continuousAt.eventually (ha.and hv)] with y h
  exact ((h.1.differentiableAt.hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y p.1).prodMk (hasDerivAt_id' y))).deriv).trans h.2

private theorem isolated (hc : AtCenter F) :
    ∀ᶠ y in 𝓝[≠] c, A.V (z,y) ≠ 0 := by
  let f := fun y => A.V (z,y)
  have ha : AnalyticAt ℂ f c := A.slice.self_of_nhds.hol
  apply ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
  intro hz
  have hh : f =ᶠ[𝓝 c] fun _ => 0 := hz
  have hv : ∀ᶠ y in 𝓝 c, A.g (z,y) ≠ 0 := by
    exact ((continuousAt_const.prodMk continuousAt_id) :
      ContinuousAt (fun y => (z,y)) c).eventually (A.unit.continuousAt.eventually_ne A.regular)
  obtain ⟨y,hn,hy,hd,hg⟩ := ((hc.isolated_affine z c).and
    ((hh.eventually_nhds.and (A.slice.self_of_nhds.vertical.and hv)).filter_mono
      nhdsWithin_le_nhds)).exists
  have hd' : deriv f y = 0 := (show f =ᶠ[𝓝 y] fun _ => 0 from hy).deriv_eq.trans
    (deriv_const y _)
  exact mul_ne_zero hg hn (hd.symm.trans hd')

/-- Fix a radius in the image by compactness of a surrounding circle. -/
private theorem radius {r : ℝ}
    (h : ∀ y ∈ sphere c r, AnalyticAt ℂ A.V (z,y) ∧ A.V (z,y) ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 z, ∀ y ∈ sphere c r, R < ‖A.V (t,y)‖ := by
  have hh : ∀ᶠ p in 𝓝 ((0:ℝ),z), ∀ y ∈ sphere c r, p.1 < ‖A.V (p.2,y)‖ := by
    apply (isCompact_sphere c r).eventually_forall_of_forall_eventually
    intro y hy
    have hb : ContinuousAt (fun q : (ℝ × ℂ) × ℂ => (q.1.2,q.2)) (((0:ℝ),z),y) :=
      continuousAt_fst.snd.prodMk continuousAt_snd
    have ha := (h y hy).1.continuousAt.comp (f := fun q : (ℝ × ℂ) × ℂ => (q.1.2,q.2)) hb
    exact continuousAt_fst.fst.eventually_lt ha.norm (norm_pos_iff.mpr (h y hy).2)
  rw [nhds_prod_eq] at hh
  obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp hh
  obtain ⟨R,hR,hR'⟩ := ((hp.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  exact ⟨R,hR',hq.mono fun _ ht => he hR ht⟩


private theorem disk_estimate {t : ℂ} (S : SolvedPencil F M)
    (ht : t ∉ badParameters F M) {r R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hs : ∀ x ∈ closedBall c r,
      SliceFrame F M t (fun y => A.V (t,y)) id (fun y => A.g (t,y)) (fun y => A.V (t,y)) x ∧
      (affinePoint (t,x) ∉ M → -L ≤ S.U (t,x) - Real.log ‖A.g (t,x)‖))
    (he : ∀ x ∈ sphere c r, R < ‖A.V (t,x)‖)
    {y : ℂ} (hy : y ∈ ball c r) (hn : 0 < height (A.V (t,y)))
    (hi : ‖A.V (t,y)‖ ≤ R / 2) :
    |S.U (t,y) - Real.log ‖A.g (t,y)‖ + Real.log (2 * height (A.V (t,y)))| ≤
      boundaryConstant R (L * R + 1 / 2) * height (A.V (t,y)) := by
  let f (x : ℂ) := A.V (t,x)
  let D := {x | x ∈ ball c r ∧ 0 < height (f x) ∧ ‖f x‖ < R}
  have hsub : D ⊆ ball c r := fun _ h => h.1
  have hcl : closure D ⊆ closedBall c r :=
    closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall
  have hh : Continuous height := Complex.continuous_im.abs
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hx,hp,hq⟩
    have hc : ContinuousAt f x := (hs x (ball_subset_closedBall hx)).1.hol.continuousAt
    exact inter_mem (isOpen_ball.mem_nhds hx)
      (inter_mem ((hh.continuousAt.comp hc).eventually (lt_mem_nhds hp))
        (hc.norm.eventually (gt_mem_nhds hq)))
  have hb : Bornology.IsBounded D := isBounded_ball.subset hsub
  have hd : BoundaryPiece D f (fun x => S.U (t,x) - Real.log ‖A.g (t,x)‖) R L := by
    refine boundary_piece_of_frame S ht hR hL D ho hb f id (fun y => A.g (t,y)) f
      (fun _ h => h.2) (fun x hx => (hs x (hcl hx)).1) ?_
    intro x hx hpos
    rw [ho.frontier_eq] at hx
    have hm := hcl hx.1
    have hn := (hs x hm).1
    refine ⟨?_,(hs x hm).2 (hn.off_real hpos)⟩
    have hc : ContinuousAt f x := hn.hol.continuousAt
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hx.1
    have hl : ‖f x‖ ≤ R := le_of_tendsto (hc.norm.tendsto.mono_left
      (nhdsWithin_le_nhds (s := D))) (eventually_mem_nhdsWithin.mono fun _ h => h.2.2.le)
    have hi : x ∈ ball c r := by
      apply mem_ball.mpr
      exact (mem_closedBall.mp hm).lt_of_ne fun h => hl.not_lt (he x (mem_sphere.mpr h))
    exact hl.eq_of_not_lt fun hl' => hx.2 ⟨hi,hpos,hl'⟩
  exact hd.uniform_estimate (z := y) ⟨hy,hn,hi.trans_lt (half_lt_self hR)⟩ hi

private theorem estimate (hc : AtCenter F) (S : SolvedPencil F M)
    (hl : ∃ L : ℝ, ∀ᶠ q in 𝓝 (z,c), q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ S.U q) :
    ∃ C : ℝ, ∀ᶠ q in 𝓝 (z,c), q.1 ∉ badParameters F M → 0 < height (A.V q) →
      |S.U q - Real.log ‖A.g q‖ + Real.log (2 * height (A.V q))| ≤ C * height (A.V q) := by
  obtain ⟨m,hm⟩ := hl
  let B := Real.log ‖A.g (z,c)‖ + 1
  have hu := A.unit.continuousAt.norm.log (norm_ne_zero_iff.mpr A.regular)
  have hB : ∀ᶠ q in 𝓝 (z,c), Real.log ‖A.g q‖ < B :=
    hu.eventually (gt_mem_nhds (lt_add_one _))
  have hh := A.slice.and (hm.and (hB.and A.hol.eventually_analyticAt))
  rw [nhds_prod_eq] at hh
  obtain ⟨p,hp,q,hq,he⟩ := eventually_prod_iff.mp hh
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hq (eventually_nhdsWithin_iff.mp (A.isolated hc)))
  obtain ⟨R,hR,hcircle⟩ := A.radius (r := r) (by
    intro y hy
    have hv := hs (sphere_subset_closedBall hy)
    refine ⟨(he hp.self_of_nhds hv.1).2.2.2,hv.2 ?_⟩
    exact fun heq => hr.ne (by simpa [show y = c from heq] using mem_sphere.mp hy))
  let L := max 0 (B-m)
  refine ⟨boundaryConstant R (L * R + 1 / 2),?_⟩
  have hI := A.hol.continuousAt.norm.eventually
    (gt_mem_nhds (show ‖A.V (z,c)‖ < R/2 by rw [A.zero,norm_zero]; positivity))
  filter_upwards [continuousAt_fst.eventually (hp.and hcircle),
    continuousAt_snd.eventually (ball_mem_nhds c hr),hI] with y hy hb hi ht hn
  refine A.disk_estimate S ht hR (le_max_left _ _) ?_ hy.2 hb hn hi.le
  intro x hx
  obtain ⟨h₁,h₂,h₃,_⟩ := he hy.1 (hs hx).1
  refine ⟨h₁,?_⟩
  intro hx'
  have hm' : m ≤ S.U (y.1,x) := h₂ ht hx'
  have hB' : Real.log ‖A.g (y.1,x)‖ < B := h₃
  have hL : B-m ≤ L := le_max_right _ _
  linarith


include A in
/-- Comparison passes to a common profile along the limiting fiber.
A vanishing positive slack absorbs both changes of frame and of height. -/
theorem profile (hc : AtCenter F) (S : SolvedPencil F M)
    (hl : ∃ L : ℝ, ∀ᶠ q in 𝓝 (z,c), q.1 ∉ badParameters F M → affinePoint q ∉ M → L ≤ S.U q) :
    ∃ profile err : ℂ → ℝ, Tendsto err (𝓝 c) (𝓝 0) ∧
      ∀ᶠ x in 𝓝 c, affinePoint (z,x) ∉ M →
        ∀ᶠ t in 𝓝[(badParameters F M)ᶜ] z, |S.U (t,x) - profile x| ≤ err x := by
  obtain ⟨C,he⟩ := A.estimate hc S hl
  let H (p : ℂ × ℂ) := height (A.V p)
  let P (p : ℂ × ℂ) := Real.log ‖A.g p‖ - Real.log (2 * H p)
  have hh : Continuous height := Complex.continuous_im.abs
  have hz : H (z,c) = 0 := by simp [H,A.zero,height]
  have hH : ContinuousAt H (z,c) := hh.continuousAt.comp A.hol.continuousAt
  have hx : ContinuousAt (fun x => (z,x)) c := continuousAt_const.prodMk continuousAt_id
  refine ⟨fun x => P (z,x),fun x => C * H (z,x) + ‖x-c‖,?_,?_⟩
  · have ht : ContinuousAt (fun x => C * H (z,x) + ‖x-c‖) c :=
      (continuousAt_const.mul (hH.comp hx)).add (continuousAt_id.sub continuousAt_const).norm
    simpa [hz] using ht.tendsto
  filter_upwards [hx.eventually A.real,hx.eventually A.hol.eventually_analyticAt,
    hx.eventually A.unit.eventually_analyticAt,hx.eventually (A.unit.continuousAt.eventually_ne
    A.regular),hx.eventually he.eventually_nhds] with x hr ha hu hne he' hm
  have hn : 0 < H (z,x) := abs_pos.mpr (mt hr.mpr hm)
  have hx' : x ≠ c := fun he => by rw [he,hz] at hn; exact (lt_irrefl _ hn)
  have hh' : ContinuousAt H (z,x) := hh.continuousAt.comp ha.continuousAt
  have hp : ContinuousAt P (z,x) :=
    (hu.continuousAt.norm.log (norm_ne_zero_iff.mpr hne)).sub
      ((continuousAt_const.mul hh').log (mul_ne_zero two_ne_zero hn.ne'))
  have ht : ContinuousAt (fun p => C * H p + |P p - P (z,x)|) (z,x) :=
    (continuousAt_const.mul hh').add (hp.sub continuousAt_const).abs
  have hle : C * H (z,x) + |P (z,x) - P (z,x)| < C * H (z,x) + ‖x-c‖ := by
    simpa using norm_pos_iff.mpr (sub_ne_zero.mpr hx')
  have hj : ContinuousAt (fun t => (t,x)) z := continuousAt_id.prodMk continuousAt_const
  filter_upwards [self_mem_nhdsWithin,(hj.eventually (he'.and
    ((hh'.eventually (lt_mem_nhds hn)).and (ht.eventually (gt_mem_nhds hle))))).filter_mono
    nhdsWithin_le_nhds] with t ht' hh₁
  have hb : |S.U (t,x) - P (t,x)| ≤ C * H (t,x) := by
    dsimp only [P]
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact hh₁.1 ht' hh₁.2.1
  exact (abs_sub_le _ (P (t,x)) _).trans
    ((add_le_add_right hb _).trans hh₁.2.2.le)

end CollarFrame
end Levi.ConePencil
