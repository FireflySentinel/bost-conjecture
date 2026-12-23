module

public import Definitions.Spec.Structure

public import Bost.Spec.Stable

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

theorem large_coord {v : Euclid (B 𝕜)} (h : 1/2 ≤ ‖v‖) : 1 ≤ ‖coord 𝕜 v‖ := by
  change 1 ≤ ‖(2 : ℝ) • ((fun i => v (.inl i)),v (.inr ()))‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 2),Prod.norm_def]
  have e : ‖v‖ ≤ max ‖fun i => v (.inl i)‖ ‖v (.inr ())‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    rintro (i|⟨⟩)
    · exact le_trans (norm_le_pi_norm (fun i => v (.inl i)) i) (le_max_left _ _)
    · exact le_max_right _ _
  linarith

def rootIdx (i : Next 𝕜 ι ⊕ Next 𝕜 ι) : ι ⊕ ι := Sum.elim Prod.fst Prod.fst i

def tensor (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) :=
  conjugate 1 (bottMat y.val.2 (coord 𝕜 v)) (bottMat (base ι (Ell1 G 𝕜)) (coord 𝕜 v))

omit [TopologicalSpace X] [Center X] in
theorem tensor_outer (y : Idems 𝕜 G X ι) {v : Euclid (B 𝕜)} (h : 1/2 ≤ ‖v‖) :
    tensor y v = base (Next 𝕜 ι) _ := by
  unfold tensor
  rw [bottMat_of_large y.val.2 (large_coord h),← bottMat_of_large (base ι (Ell1 G 𝕜)) (large_coord h)]
  exact conjugate_self (bottMat_idem base_mul _)

theorem tensor_ctrl (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) (t : I) :
    Ctrl (fun i => Center.hom (t * rate v) (y.val.1 (rootIdx i))) (tensor y v) := by
  rcases le_total (1/2) ‖v‖ with h|h
  · rw [tensor_outer y h]
    exact ctrl_base _
  simp only [rate_small h,mul_zero,Center.start]
  have hc := ctrl_conjugate (ctrl_bottMat y.property.2 (coord 𝕜 v))
    (ctrl_bottMat (ctrl_base (G := G) (𝕜 := 𝕜) y.val.1) (coord 𝕜 v)) 1
  rintro (i|i) (j|j) g hn <;> exact hc _ _ g hn

def structureMap (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) : Idems 𝕜 G X (Next 𝕜 ι) :=
  ⟨(fun i => Center.hom (rate v) (y.val.1 (rootIdx i)),tensor y v),
    conjugate_idem (bottMat_idem y.property.1 _) (bottMat_idem base_mul _) _,
    by simpa only [one_mul] using tensor_ctrl y v 1⟩

theorem structure_cont {Z : Type*} [TopologicalSpace Z] {y : Z → Idems 𝕜 G X ι}
    {v : Z → Euclid (B 𝕜)} (hy : Continuous y) (hv : Continuous v) :
    Continuous fun z => structureMap (y z) (v z) := by
  have cv : ∀ f : Z → Idems 𝕜 G X (Next 𝕜 ι), (Continuous fun z => (f z).val) → Continuous f :=
    fun f h => h.subtype_mk (fun z => (f z).property)
  apply cv
  exact (continuous_pi fun i => Center.cont.comp ((cont_rate.comp hv).prodMk
    ((continuous_apply (rootIdx i)).comp hy.subtype_val.fst))).prodMk
    (cont_conjugate (continuous_bottMat hy.subtype_val.snd ((coord 𝕜).continuous.comp hv))
      (continuous_bottMat continuous_const ((coord 𝕜).continuous.comp hv)) continuous_const)

theorem structure_outer (y : Idems 𝕜 G X ι) {v : Euclid (B 𝕜)} (h : 1 ≤ ‖v‖) :
    structureMap y v = origin _ _ _ _ := by
  apply Subtype.ext
  exact Prod.ext (funext fun i => by change Center.hom (rate v) _ = _; rw [rate_big h,Center.finish]; rfl)
    (tensor_outer y (by linarith))

theorem structure_origin (v : Euclid (B 𝕜)) :
    structureMap (origin 𝕜 G X ι) v = origin _ _ _ _ := by
  apply Subtype.ext
  exact Prod.ext (funext fun i => Center.fix _)
    (conjugate_self (bottMat_idem (base_mul (𝕜 := 𝕜) (G := G) (ι := ι)) (coord 𝕜 v)))

end Bost.Spec
