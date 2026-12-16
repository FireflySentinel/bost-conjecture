import Bost.Strict.Natural
open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

variable {T U : Orbit G}

/-- The point of the balanced product given by `v : T → X` and an idempotent over `T`. -/
def cell (v : Weight T X) (p : Reduced 𝕜 G T.T ι) : Coend 𝕜 G X ι :=
  Quot.mk _ ⟨T,v,p⟩

omit [BottData 𝕜] in
theorem cell_cont (v : Weight T X) : Continuous (cell (𝕜 := 𝕜) (ι := ι) v) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))

omit [TopologicalSpace X] [BottData 𝕜] in
theorem cell_bal (a : Arrow T U) (v : Weight U X) (p : Reduced 𝕜 G T.T ι) :
    cell (pull a v) p = cell v (map a.val a.property p) := Quot.sound (Rel.bal a v p)

theorem cell_spin (v : Weight T (EFin G)) (p : Reduced 𝕜 G T.T ι) (b : Euclid (B 𝕜)) :
    shiftC b (cell v p) = cell v (spinR b p) := by
  induction p using Quotient.inductionOn with | _ p => exact shiftC_from b v p

omit [BottData 𝕜] in
theorem cell_right (v : Weight T (EFin G)) (p : Reduced 𝕜 G T.T ι) (t : T.T) :
    extendR κ (cell v p) = cell v (extendRR κ t p) := by
  induction p using Quotient.inductionOn with | _ p => exact extendR_from t v p

omit [BottData 𝕜] in
theorem cell_left (v : Weight T (EFin G)) (p : Reduced 𝕜 G T.T ι) (t : T.T) :
    extendL κ (cell v p) = cell v (extendLR κ t p) := by
  induction p using Quotient.inductionOn with | _ p => exact extendL_from t v p

omit [BottData 𝕜] in
theorem cell_rename (v : Weight T (EFin G)) (p : Reduced 𝕜 G T.T κ) (r : Rename 𝕜 G ι κ) :
    r.act (cell v p) = cell v (r.actR p) := by
  induction p using Quotient.inductionOn with | _ p => exact r.act_from v p

omit [BottData 𝕜] in
theorem cell_point (v : Weight T (EFin G)) (p : Reduced 𝕜 G T.T ι) :
    (point (cell v p)).val.2 = matrix p := point_mk ⟨T,v,p⟩

theorem weight_discrete [DiscreteTopology X] (T : Orbit G) :
    DiscreteTopology (Weight T X) := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro v
  let t := Classical.arbitrary T.T
  have h : ({v} : Set (Weight T X)) = (fun w : Weight T X => w.val t) ⁻¹' {v.val t} := by
    ext w
    constructor
    · rintro rfl
      rfl
    · intro h
      change w.val t = v.val t at h
      apply Subtype.ext
      funext x
      obtain ⟨g,hg⟩ := T.trans x t
      rw [hg,w.property,v.property,h]
  rw [h]
  exact (isOpen_discrete _).preimage ((continuous_apply t).comp continuous_subtype_val)

omit [BottData 𝕜] in
theorem eval_discrete [DiscreteTopology X] :
    Continuous (eval (𝕜 := 𝕜) (G := G) (X := X) (ι := ι)) := by
  apply continuous_quot_lift
  apply continuous_sigma
  intro T
  let := weight_discrete (X := X) T
  apply continuous_prod_of_discrete_left.mpr
  intro v
  exact cont_map v.val v.property continuous_of_discreteTopology

def identity (T : Orbit G) : Weight T T.T := ⟨id,fun _ _ => rfl⟩

def coYoneda (T : Orbit G) : Coend 𝕜 G T.T ι ≃ₜ Reduced 𝕜 G T.T ι where
  toFun := eval
  invFun := cell (identity T)
  left_inv x := by
    obtain ⟨U,v,p,rfl⟩ := fromOrbit_surj x
    exact (cell_bal v (identity T) (reduce p)).symm
  right_inv p := by
    induction p using Quotient.inductionOn with | _ p => rfl
  continuous_toFun := eval_discrete
  continuous_invFun := cell_cont _

end Bost.Strict
