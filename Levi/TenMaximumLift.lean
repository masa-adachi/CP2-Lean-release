import Levi.TenSection

/-!
# Comparing section values on local lifts

The degree in the base point is e and the degree in each auxiliary
point is one. On lifts of lengths between 1/2 and 2 the total cost of
changing representatives is at most 4^(e+m). No bound on derivatives
of the auxiliary maps is needed.
-/
noncomputable section
namespace Levi.CP2.Ten
open Set Filter Topology Metric

variable {m e : ℕ} {κ : Type} [Fintype κ] {G : Fin m → P → P}
    {x : P} {v v' : Vec} {w w' : Fin m → Vec}

def Framed (G : Fin m → P → P) (v : Vec) (w : Fin m → Vec) : Prop :=
  1/2 ≤ ‖v‖ ∧ ‖v‖ ≤ 2 ∧ ∀ j, 1/2 ≤ ‖w j‖ ∧ ‖w j‖ ≤ 2 ∧ point (w j) = G j (point v)

def blend (F : κ → Section m e) (a : κ → ℂ) (v : Vec) (w : Fin m → Vec) :=
  ∑ k, a k * (F k).ev v w

private theorem lift_ne (h : 1/2 ≤ ‖v‖) : v ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h)

private theorem scalar (hv : Over v x) (hv' : Over v' x) :
    ∃ c : ℂ, v = c • v' := by
  have h : point v' = point v := hv'.2.trans hv.2.symm
  rw [point_eq hv.1,point_eq hv'.1] at h
  obtain ⟨c,_,hc⟩ := (mk_eq_iff hv'.1 hv.1).mp h
  exact ⟨c,hc⟩

private theorem scale_le (hv : ‖v‖ ≤ 2) (hv' : 1/2 ≤ ‖v'‖)
    {c : ℂ} (hc : v = c • v') : ‖c‖ ≤ 4 := by
  rw [hc,norm_smul] at hv
  linarith [mul_le_mul_of_nonneg_left hv' (norm_nonneg c)]

private theorem blend_smul (F : κ → Section m e) (a : κ → ℂ)
    (c : ℂ) (u : Fin m → ℂ) (hv : v = c • v') (hw : ∀ j, w j = u j • w' j) :
    blend F a v w = c^e * (∏ j, u j) * blend F a v' w' := by
  have he : w = fun j => u j • w' j := funext hw
  rw [hv,he]
  simp only [blend,Section.hom,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem Framed.compare (h : Framed G v w) (h' : Framed G v' w')
    (he : point v = point v') (F : κ → Section m e) (a : κ → ℂ) :
    ‖blend F a v w‖ ≤ 4^(e+m) * ‖blend F a v' w'‖ := by
  obtain ⟨c,hc⟩ := scalar (show Over v (point v') from ⟨lift_ne h.1,he⟩)
    (show Over v' (point v') from ⟨lift_ne h'.1,rfl⟩)
  have hu (j : Fin m) : ∃ d : ℂ, w j = d • w' j :=
    scalar (show Over (w j) (G j (point v')) from
      ⟨lift_ne (h.2.2 j).1,(h.2.2 j).2.2.trans (congrArg (G j) he)⟩)
      (show Over (w' j) (G j (point v')) from ⟨lift_ne (h'.2.2 j).1,(h'.2.2 j).2.2⟩)
  choose u hwu using hu
  rw [blend_smul F a c u hc hwu,norm_mul,norm_mul,norm_pow,norm_prod,pow_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (scale_le h.2.1 h'.1 hc) e) _
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
  have hp : ∏ j, ‖u j‖ ≤ ∏ _ : Fin m, (4:ℝ) :=
    Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun j _ => scale_le (h.2.2 j).2.1 (h'.2.2 j).1 (hwu j))
  simpa using hp

theorem Framed.vanish (h : Framed G v' w') (he : point v' = x)
    {F : κ → Section m e} {a : κ → ℂ} (hz : blend F a v' w' = 0)
    (hv : Over v x) (hw : ∀ j, Over (w j) (G j x)) : blend F a v w = 0 := by
  obtain ⟨c,hc⟩ := scalar hv (show Over v' x from ⟨lift_ne h.1,he⟩)
  have hu (j : Fin m) : ∃ d : ℂ, w j = d • w' j :=
    scalar (hw j) (show Over (w' j) (G j x) from
      ⟨lift_ne (h.2.2 j).1,(h.2.2 j).2.2.trans (congrArg (G j) he)⟩)
  choose u hwu using hu
  rw [blend_smul F a c u hc hwu,hz,mul_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem nice_lifts {V : Set P} {u : E → Vec} (hu : Nice V u)
    (hg : ∀ j, LocalLift (G j) V) :
    ∃ W : E → Fin m → Vec, ∀ z : E, ‖z‖ ≤ 1 →
      DifferentiableAt ℂ u z ∧ DifferentiableAt ℂ W z ∧ Framed G (u z) (W z) := by
  unfold LocalLift at hg
  choose i hi using hg
  let W := fun z : E => fun j : Fin m => rep (i j) (chart (i j) (G j (point (u z))))
  refine ⟨W,?_⟩
  intro z hz
  obtain ⟨hd,hl,hr,hV⟩ := hu z hz
  refine ⟨hd,?_,hl,hr,?_⟩
  · apply differentiableAt_pi.mpr
    intro j
    exact ((hi j _ hV).2.2 (u z) (lift_ne hl) rfl).comp z hd
  · intro j
    have h₁ : ‖W z j (i j)‖ = 1 := by simp [W,rep_self]
    refine ⟨le_trans (by linarith : 1/2 ≤ ‖W z j (i j)‖) (norm_le_pi_norm _ _),
      (hi j _ hV).2.1,?_⟩
    exact (point_eq (rep_ne _ _)).trans ((chart (i j)).left_inv (hi j _ hV).1)

theorem eval_diff {u : E → Vec} {W : E → Fin m → Vec} {z : E}
    (s : Section m e) (hu : DifferentiableAt ℂ u z) (hw : DifferentiableAt ℂ W z) :
    DifferentiableAt ℂ (fun y => s.ev (u y) (W y)) z :=
  (s.hol _).comp z (f := fun y => (u y,W y)) (hu.prodMk hw)

theorem blend_diff {u : E → Vec} {W : E → Fin m → Vec} {z : E}
    (F : κ → Section m e) (a : κ → ℂ) (hu : DifferentiableAt ℂ u z)
    (hw : DifferentiableAt ℂ W z) :
    DifferentiableAt ℂ (fun y => blend F a (u y) (W y)) z :=
  DifferentiableAt.sum fun k _ => (eval_diff (F k) hu hw).const_mul _

end Levi.CP2.Ten
