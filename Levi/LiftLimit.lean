import Levi.ExtremalDisk
import Levi.OverlapGradient

/-!
# Closedness of the disk lifting condition

For a normalized holomorphic self-map of the unit disk we ask for lifts
only of test disks in the target open set. At this stage the image of the
self-map may be strictly larger than that open set. The lifting property
passes to limits by first shrinking the test disk, translating its center,
and then letting the shrinking factor tend to one.
-/
noncomputable section
namespace Levi.Transverse
open Filter Set Topology Metric
local notation "𝔻" => ball (0 : ℂ) 1

variable {ι : Type*} {u : Ultrafilter ι} {F G : ι → ℂ → ℂ} {f g : ℂ → ℂ} {a x : ℂ}
    {Ω : Set ℂ}

/-- Both the map to lift through and the test disk may vary. The point
in the domain where the lift starts stays fixed. -/
theorem limit_lift (ha : a ∈ 𝔻) (hc : ContinuousOn f 𝔻)
    (hF : TendstoLocallyUniformlyOn F f (u : Filter ι) 𝔻)
    (hG : ∀ z ∈ 𝔻, Tendsto (fun i => G i z) (u : Filter ι) (𝓝 (g z)))
    (hl : ∀ᶠ i in (u : Filter ι), ∃ φ, DiskAt 𝔻 a φ ∧ EqOn (F i ∘ φ) (G i) 𝔻) :
    ∃ φ, DiskAt 𝔻 a φ ∧ EqOn (f ∘ φ) g 𝔻 := by
  classical
  let P := fun i => ∃ φ, DiskAt 𝔻 a φ ∧ EqOn (F i ∘ φ) (G i) 𝔻
  have h (i : ι) : ∃ φ, DiskAt 𝔻 a φ ∧ (P i → EqOn (F i ∘ φ) (G i) 𝔻) := by
    by_cases hp : P i
    · obtain ⟨φ,hφ,he⟩ := hp
      exact ⟨φ,hφ,fun _ => he⟩
    · exact ⟨fun _ => a,⟨rfl,differentiableOn_const _,fun _ _ => ha⟩,
        fun hi => False.elim (hp hi)⟩
  choose φ hφ he using h
  obtain ⟨ψ,hψ,ht,_⟩ := disk_ultralimit isOpen_ball (Subset.rfl : 𝔻 ⊆ 𝔻) ha hφ u
  refine ⟨ψ,hψ,?_⟩
  intro z hz
  have hψz : Tendsto (fun i => φ i z) (u : Filter ι) (𝓝[𝔻] (ψ z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.tendsto_at hz,Eventually.of_forall fun i => (hφ i).image hz⟩
  have hs := hF.tendsto_comp (hc _ (hψ.image hz)) (hψ.image hz) hψz
  exact tendsto_nhds_unique (hs.congr' (hl.mono (fun i hi => he i hi hz))) (hG z hz)

/-- Moving the value at the prescribed center leaves a slightly shrunk
test disk inside the target for all sufficiently small translations. -/
theorem DiskAt.shrink_translate (hg : DiskAt Ω x g) (ho : IsOpen Ω)
    {r : ℝ} (hr : 0 < r) (hs : r < 1) :
    ∀ᶠ y in 𝓝 x, DiskAt Ω y (fun z => g (z * (r:ℂ)) + (y - x)) := by
  have hsub : closedBall (0:ℂ) r ⊆ 𝔻 := closedBall_subset_ball hs
  have hm : MapsTo (fun z => z * (r:ℂ)) 𝔻 (closedBall (0:ℂ) r) := by
    intro z hz
    apply ball_subset_closedBall
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_lt_of_lt_one_left hr (mem_ball_zero_iff.mp hz)
  have hc := (isCompact_closedBall (0:ℂ) r).image_of_continuousOn (hg.hol.continuousOn.mono hsub)
  obtain ⟨δ,hδ,hd⟩ := hc.exists_thickening_subset_open ho
    ((hg.image.mono_left hsub).image_subset)
  filter_upwards [ball_mem_nhds x hδ] with y hy
  refine ⟨by simp [hg.center],(hg.hol.comp (differentiableOn_id.mul_const _) (hm.mono_right hsub)).add_const _,?_⟩
  intro z hz
  apply hd
  refine mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ (hm hz),?_⟩
  simpa only [dist_eq_norm,add_sub_cancel_left] using mem_ball.mp hy

/-- The projection condition is closed for limits of holomorphic disk maps. -/
theorem lifts_of_ultralimit (ho : IsOpen Ω) (hf : DiskAt 𝔻 x f)
    (hF : TendstoLocallyUniformlyOn F f (u : Filter ι) 𝔻)
    (hl : ∀ i, LiftsAtAllCenters Ω (F i)) :
    LiftsAtAllCenters Ω f := by
  intro z hz g hg
  have small (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      ∃ φ, DiskAt 𝔻 z φ ∧ EqOn (f ∘ φ) (fun t => g (t * (r:ℂ))) 𝔻 := by
    let G := fun i t => g (t * (r:ℂ)) + (F i z - f z)
    have ht := hF.tendsto_at hz
    have hG (t : ℂ) (_ : t ∈ 𝔻) :
        Tendsto (fun i => G i t) (u : Filter ι) (𝓝 (g (t * (r:ℂ)))) := by
      simpa only [G,sub_self,add_zero] using
        (ht.sub_const (f z)).const_add (g (t * (r:ℂ)))
    exact limit_lift hz hf.hol.continuousOn hF hG
      ((ht.eventually (hg.shrink_translate ho hr.1 hr.2)).mono (fun i hi => hl i z hz _ hi))
  obtain ⟨r,_,hr,hr'⟩ := exists_seq_strictMono_tendsto' (zero_lt_one : (0:ℝ) < 1)
  let v := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto r (v : Filter ℕ) (𝓝 1) := hr'.mono_left (Ultrafilter.of_le _)
  have hc : TendstoLocallyUniformlyOn (fun _ : ℕ => f) f (v : Filter ℕ) 𝔻 :=
    disk_locally_uniform (Subset.rfl : 𝔻 ⊆ 𝔻) (hf.center ▸ hf.image (mem_ball_self one_pos))
      (fun _ => hf) (fun _ _ => tendsto_const_nhds)
  apply limit_lift (G := fun n t => g (t * (r n:ℂ))) hz hf.hol.continuousOn hc
  · intro t ht'
    have h : Tendsto (fun n => t * (r n : ℂ)) (v : Filter ℕ) (𝓝 t) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp ht).const_mul t
    exact ((hg.hol.continuousOn.continuousAt (isOpen_ball.mem_nhds ht')).tendsto.comp h)
  · exact Eventually.of_forall fun n => small _ (hr n)

end Levi.Transverse
