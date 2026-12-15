import Levi.DensityContinuous
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A maximizing holomorphic disk for the transverse radius

For a bounded open target, every family of disks with common center in the
target has a locally uniformly convergent ultrafilter limit. The image stays
in the open target by propagation of the puncture estimate. This gives an
extremizer without presupposing uniformization or disk lifting.
-/

noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric

local notation "𝔻" => ball (0 : ℂ) 1

variable {Ω : Set ℂ} {x p : ℂ} {D : ℝ} {ι : Type*} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {l : Filter ι}

private theorem equicontinuity_disk (hb : Ω ⊆ ball p D) (hF : ∀ i, DiskAt Ω x (F i))
    (hx : x ∈ Ω) {z : ℂ} (hz : z ∈ 𝔻) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 z, ∀ i, dist (F i y) (F i z) < ε := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  have hp : 0 < D := dist_nonneg.trans_lt (mem_ball.mp (hb hx))
  have hh : 0 < 2 * D / r := by positivity
  filter_upwards [ball_mem_nhds z hr,ball_mem_nhds z (div_pos hε hh)] with y hy hy' i
  have hm : MapsTo (F i) (ball z r) (ball (F i z) (2*D)) := by
    intro w hw
    have h₁ := mem_ball.mp (hb ((hF i).image (hs hw)))
    have h₂ := mem_ball.mp (hb ((hF i).image hz))
    rw [dist_comm] at h₂
    exact mem_ball.mpr ((dist_triangle _ p _).trans_lt (by linarith only [h₁,h₂]))
  exact (Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).hol.mono hs) hm hy).trans_lt
    ((lt_div_iff₀' hh).mp (mem_ball.mp hy'))

/-- Local uniformity of pointwise convergence, by the scaled Schwarz bound. -/
theorem disk_locally_uniform [l.NeBot] (hb : Ω ⊆ ball p D) (hx : x ∈ Ω)
    (hF : ∀ i, DiskAt Ω x (F i))
    (hf : ∀ z ∈ 𝔻, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    TendstoLocallyUniformlyOn F f l 𝔻 := by
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε z hz
  have he : 0 < ε / 3 := by positivity
  have hU := equicontinuity_disk hb hF hx hz he
  refine ⟨𝔻 ∩ {y | ∀ i, dist (F i y) (F i z) < ε/3},
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hU),?_⟩
  filter_upwards [(hf z hz).eventually (ball_mem_nhds _ he)] with i hi y hy
  have hyz : dist (f y) (f z) ≤ ε / 3 :=
    le_of_tendsto ((hf y hy.1).dist (hf z hz)) (Eventually.of_forall fun k => (hy.2 k).le)
  have ht := dist_triangle (f y) (f z) (F i y)
  have ht' := dist_triangle (f z) (F i z) (F i y)
  have h1 := mem_ball.mp hi
  have h2 := hy.2 i
  rw [dist_comm] at h1 h2
  linarith only [hyz,ht,ht',h1,h2]

/-- If a limit touches a point outside the target, nearby points have
the same image. The radius of this neighborhood does not depend on any
neighborhood chosen in the target. -/
private theorem disk_limit_constant_near [l.NeBot] (hb : Ω ⊆ ball p D)
    (hF : ∀ i, DiskAt Ω x (F i))
    (hf : ∀ z ∈ 𝔻, Tendsto (fun i => F i z) l (𝓝 (f z)))
    {z : ℂ} (hz : z ∈ 𝔻) (ho : f z ∉ Ω) : ∀ᶠ y in 𝓝 z, f y = f z := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  let a := fun t : ℂ => t * (r : ℂ) + z
  have ha : MapsTo a 𝔻 𝔻 := by
    intro t ht
    apply hs
    rw [mem_ball,dist_eq_norm,show a t = _ from rfl,add_sub_cancel_right,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_left hr (mem_ball_zero_iff.mp ht)
  have hA (i : ι) : DiskAt Ω (F i z) (F i ∘ a) :=
    ⟨by simp [a],(hF i).hol.comp ((differentiableOn_id.mul_const _).add_const _) ha,
      (hF i).image.comp ha⟩
  have hb' : Ω ⊆ ball (f z) (D + dist p (f z)) := by
    intro v hv
    exact mem_ball.mpr ((dist_triangle _ p _).trans_lt (add_lt_add_right (mem_ball.mp (hb hv)) _))
  have ht : Tendsto (fun i => F i z) l (𝓝[Ω] (f z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hf z hz,Eventually.of_forall fun i => (hF i).image hz⟩
  filter_upwards [ball_mem_nhds z (half_pos hr)] with y hy
  let t := (y - z) / (r : ℂ)
  have ht' : t ∈ ball (0:ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff,show t = _ from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hr,div_lt_iff₀ hr,← dist_eq_norm]
    linarith only [mem_ball.mp hy]
  have he : a t = y := by
    have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [a,t,div_mul_cancel₀ _ hn,sub_add_cancel]
  have hty : t ∈ 𝔻 := ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1) ht'
  have hlim : Tendsto (fun i => F i (a t)) l (𝓝 (f z)) := by
    intro V hV
    change ∀ᶠ i in l, F i (a t) ∈ V
    filter_upwards [ht.eventually (eventually_maps_subdisk ho hb' hV
      (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1))] with i hi
    exact hi _ (hA i) ht'
  exact he ▸ tendsto_nhds_unique (hf _ (ha hty)) hlim

/-- Pointwise limits of normalized disks into a bounded open set
remain normalized disks in the same set. -/
theorem disk_limit [l.NeBot] (ho : IsOpen Ω) (hb : Ω ⊆ ball p D) (hx : x ∈ Ω)
    (hF : ∀ i, DiskAt Ω x (F i))
    (hf : ∀ z ∈ 𝔻, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    DiskAt Ω x f := by
  have h0 : (0:ℂ) ∈ 𝔻 := mem_ball_self one_pos
  have hc : f 0 = x := tendsto_nhds_unique (hf 0 h0)
    (tendsto_const_nhds.congr (fun i => (hF i).center.symm))
  have hd := (disk_locally_uniform hb hx hF hf).differentiableOn
    (Eventually.of_forall (fun i => (hF i).hol)) isOpen_ball
  have step (z : ℂ) (hz : z ∈ 𝔻) : ∀ᶠ y in 𝓝[𝔻] z, f z ∈ Ω ↔ f y ∈ Ω := by
    by_cases h : f z ∈ Ω
    · filter_upwards [(hd.continuousOn z hz).preimage_mem_nhdsWithin (ho.mem_nhds h)] with y hy
      exact iff_of_true h hy
    · filter_upwards [eventually_nhdsWithin_of_eventually_nhds
        (disk_limit_constant_near hb hF hf hz h)] with y hy
      rw [hy]
  refine ⟨hc,hd,fun z hz => ?_⟩
  have hiff := (convex_ball (0:ℂ) 1).isPreconnected.induction₂ (fun a b => f a ∈ Ω ↔ f b ∈ Ω)
    step (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ h => h.symm) h0 hz
  exact hiff.mp (by rwa [hc])

/-- Normal-family compactness along any ultrafilter of normalized disks.
The derivative at the center converges along the same filter. -/
theorem disk_ultralimit (ho : IsOpen Ω) (hb : Ω ⊆ ball p D) (hx : x ∈ Ω)
    (hF : ∀ i, DiskAt Ω x (F i)) (u : Ultrafilter ι) :
    ∃ f, DiskAt Ω x f ∧ TendstoLocallyUniformlyOn F f (u : Filter ι) 𝔻 ∧
      Tendsto (fun i => deriv (F i) 0) (u : Filter ι) (𝓝 (deriv f 0)) := by
  classical
  have hv (z : ℂ) : ∃ w : ℂ, z ∈ 𝔻 → Tendsto (fun i => F i z) (u : Filter ι) (𝓝 w) := by
    by_cases hz : z ∈ 𝔻
    · have hmap : (Ultrafilter.map (fun i => F i z) u : Filter ℂ) ≤ 𝓟 (closedBall p D) := by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact Eventually.of_forall (fun i => ball_subset_closedBall (hb ((hF i).image hz)))
      obtain ⟨w,_,hw⟩ := (isCompact_closedBall p D).ultrafilter_le_nhds _ hmap
      rw [Ultrafilter.coe_map] at hw
      exact ⟨w,fun _ => hw⟩
    · exact ⟨0,fun h => False.elim (hz h)⟩
  choose f hf using hv
  have ht := disk_locally_uniform hb hx hF hf
  have hh := ht.deriv (Eventually.of_forall fun i => (hF i).hol) isOpen_ball
  exact ⟨f,disk_limit ho hb hx hF hf,ht,hh.tendsto_at (mem_ball_self one_pos)⟩

/-- The extremal derivative is attained, and is nonzero at the center. -/
theorem exists_extremal_disk (ho : IsOpen Ω) (hp : p ∉ Ω) (hb : Ω ⊆ ball p D)
    (hx : x ∈ Ω) : ∃ f, DiskAt Ω x f ∧ ‖deriv f 0‖ = radius Ω x ∧ deriv f 0 ≠ 0 := by
  have hr := radius_pos hp hb (ho.mem_nhds hx)
  have hbd : BddAbove (derivatives Ω x) := by
    by_contra h
    exact hr.ne' (Real.sSup_of_not_bddAbove h)
  have hne : (derivatives Ω x).Nonempty :=
    ⟨_,fun _ => x,⟨rfl,differentiableOn_const _,fun _ _ => hx⟩,rfl⟩
  obtain ⟨a,_,ha,ha'⟩ := exists_seq_tendsto_sSup hne hbd
  choose F hF he using fun i => (show ∃ f, DiskAt Ω x f ∧ a i = ‖deriv f 0‖ from ha' i)
  obtain ⟨g,hg,_,ht⟩ := disk_ultralimit ho hb hx hF (Ultrafilter.of atTop)
  have heq : ‖deriv g 0‖ = radius Ω x := tendsto_nhds_unique ht.norm
    ((ha.mono_left (Ultrafilter.of_le _)).congr he)
  exact ⟨g,hg,heq,norm_pos_iff.mp (heq.symm ▸ hr)⟩

end Levi.Transverse
