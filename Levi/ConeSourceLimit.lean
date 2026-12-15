import Levi.ConeResidual

/-!
# Convergence of the right hand side and the lifted Laplacians

Joint limits in a product filter express precisely the needed uniform
control in small neighborhoods. This avoids global bounds on the
coefficients on the open complement.
-/
noncomputable section
namespace Levi.CP2.ConeMetric
open Set Filter Topology Metric Levi.FlowBox
open scoped ContDiff Manifold
variable {I : Type*} {B : Boxes P I} {K : Set P} {S : Initial B K}
variable {U : Set Vec} {w : ℕ → Vec → ℝ} {f g : Vec → ℝ}

private theorem joint (ho : IsOpen U) (hf : ContinuousOn f U)
    (hw : TendstoLocallyUniformlyOn w f atTop U) {x : Vec} (hx : x ∈ U) :
    Tendsto (fun p : ℕ × Vec => w p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have hu := tendstoLocallyUniformlyOn_iff_filter.mp hw x hx
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)] at hu
  have hv := (hf.continuousAt (ho.mem_nhds hx)).tendsto.comp
    (tendsto_snd (f := (atTop : Filter ℕ)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOnFilter_iff.mp hu _ (half_pos he),
    Metric.tendsto_nhds.mp hv _ (half_pos he)] with p h₁ h₂
  change dist (f p.2) (f x) < ε / 2 at h₂
  exact (dist_triangle _ (f p.2) _).trans_lt
    ((add_lt_add (dist_comm (f p.2) (w p.1 p.2) ▸ h₁ : dist (w p.1 p.2) (f p.2) < ε/2) h₂).trans_eq (add_halves ε))

theorem ApproxFamily.lap_limit (A : ApproxFamily S) (hc : IsClosed K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hf : ContinuousOn f (coneOpen K))
    (hw : TendstoLocallyUniformlyOn (fun n => A.lifted (φ n)) f atTop (coneOpen K)) :
    TendstoLocallyUniformlyOn (fun n => flatLap (A.lifted (φ n)))
      (fun v => source S v (f v)) atTop (coneOpen K) := by
  apply tendstoLocallyUniformlyOn_iff_filter.mpr
  intro x hx
  have ho := cone_isOpen hc
  rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds hx)]
  have hw' := joint ho hf hw hx
  have hs := (source_cont S hc hx (f x)).tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℕ))).prodMk_nhds hw')
  have ht := (source_cont S hc hx (f x)).tendsto.comp
    ((tendsto_snd (f := (atTop : Filter ℕ))).prodMk_nhds
      ((hf.continuousAt (ho.mem_nhds hx)).tendsto.comp tendsto_snd))
  have hr := (A.residual hx).comp (hφ.tendsto_atTop.prodMap (show Tendsto id (𝓝 x) (𝓝 x) from tendsto_id))
  have hl : Tendsto (fun p : ℕ × Vec => flatLap (A.lifted (φ p.1)) p.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (source S x (f x))) := by
    simpa only [Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq,sub_add_cancel,zero_add] using
      hr.add hs
  have hd := ht.dist hl
  rw [dist_self] at hd
  exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε he => hd.eventually (gt_mem_nhds he)

theorem graph_of_limit (ho : IsOpen U) (hs : ∀ n, ∀ x ∈ U, ContDiffAt ℝ ∞ (w n) x)
    (hf : TendstoLocallyUniformlyOn w f atTop U)
    (hg : TendstoLocallyUniformlyOn (fun n => flatLap (w n)) g atTop U) :
    GraphOn U f g := by
  intro x hx
  obtain ⟨V,⟨hv,hV⟩,hs'⟩ := (compact_basis_nhds _).mem_iff.mp (ho.mem_nhds hx)
  refine ⟨V,hv,hs',w,fun n y hy => hs n y (hs' hy),?_,?_⟩
  · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hf _ hs' hV
  · exact (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp hg _ hs' hV

end Levi.CP2.ConeMetric
