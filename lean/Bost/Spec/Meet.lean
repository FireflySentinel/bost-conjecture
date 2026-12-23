module

public import Bost.Spec.Carry

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open DL ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

def clipFlag (t : I) (x y : Flagged 𝕜 G ι) (h : DL.forget x.val = DL.forget y.val) :
    Flagged 𝕜 G ι := by
  have hy : Admits x.val.val.1 y.val.val.2 := by
    change Admits (DL.forget x.val) _
    rw [h]
    exact y.val.property
  exact ⟨⟨(x.val.val.1,_),x.val.property.cut hy t⟩,x.property⟩

omit [DecidableEq ι] in
theorem clipFlag_one (x y : Flagged 𝕜 G ι) (h : DL.forget x.val = DL.forget y.val) :
    clipFlag 1 x y h = x := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun a => ?_)))
  change min _ (max ((1 : I) : ℝ) (y.val.val.2 a)) = _
  simp [max_eq_left (y.val.property.1.le_one a),min_eq_left (x.val.property.1.le_one a)]

omit [DecidableEq ι] in
theorem clipFlag_zero (x y : Flagged 𝕜 G ι) (h : DL.forget x.val = DL.forget y.val) :
    clipFlag 0 x y h = clipFlag 0 y x h.symm := by
  refine Subtype.ext (Subtype.ext (Prod.ext h (funext fun a => ?_)))
  change min (x.val.val.2 a) (max ((0 : I) : ℝ) (y.val.val.2 a)) = min _ (max ((0 : I) : ℝ) _)
  simp [max_eq_right (y.val.property.1.nonneg a),max_eq_right (x.val.property.1.nonneg a),min_comm]

omit [DecidableEq ι] in
theorem clipFlag_self (t : I) (x : Flagged 𝕜 G ι) : clipFlag t x x rfl = x := by
  refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun a => ?_)))
  exact min_eq_left (le_max_right _ _)

omit [DecidableEq ι] in
theorem clipFlag_cont {t : V → I} {x y : V → Flagged 𝕜 G ι}
    (h : ∀ z, DL.forget (x z).val = DL.forget (y z).val)
    (ht : Continuous t) (hx : Continuous x) (hy : Continuous y) :
    Continuous fun z => clipFlag (t z) (x z) (y z) (h z) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have cx := hx.subtype_val.subtype_val
  have cy := hy.subtype_val.subtype_val
  exact cx.fst.prodMk (continuous_pi fun a => ((continuous_apply a).comp cx.snd).min
    (ht.subtype_val.max ((continuous_apply a).comp cy.snd)))

end Bost.Spec
