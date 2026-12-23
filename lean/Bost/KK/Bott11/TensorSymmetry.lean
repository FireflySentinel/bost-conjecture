module

public import Bost.KK.Bott11.PlaneTensor

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence ScalarIndex MeyerNest RealTensor

universe u v

set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

section Comm

variable (D A : Type u)
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

def commLinear : D ⊗[ℝ] A →ₗ[ℝ] Carrier A D :=
  (tens A D).comp (TensorProduct.comm ℝ D A).toLinearMap

theorem norm_commLinear_le (z : D ⊗[ℝ] A) : ‖commLinear D A z‖ ≤ ‖tens D A z‖ := by
  change ‖(commLinear D A z : Ambient A D)‖ ≤ ‖tens D A z‖
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun i => ?_
  let q : Pair D A :=
    { C := (choice i).C
      left := (choice i).right
      right := (choice i).left
      commute := fun d a => ((choice i).commute a d).symm }
  have h : (commLinear D A z : Ambient A D) i = q.eval z := by
    induction z with
    | tmul d a => exact (choice i).commute a d
    | add x y hx hy =>
      rw [map_add, map_add, ← hx, ← hy]
      rfl
  rw [h]
  exact norm_eval_le q z

def commCLM : Carrier D A →L[ℝ] Carrier A D := (commLinear D A).extendOfNorm (tens D A)

theorem commCLM_tmul (d : D) (a : A) : commCLM D A (tmul d a) = tmul a d :=
  LinearMap.extendOfNorm_eq denseRange_tens
    ⟨1, fun z => (one_mul ‖tens D A z‖).symm ▸ norm_commLinear_le D A z⟩ (d ⊗ₜ a)

def commHom : Carrier D A →⋆ₙₐ[ℝ] Carrier A D :=
  ofCLM (commCLM D A)
    (fun d e a b => by rw [commCLM_tmul, commCLM_tmul, commCLM_tmul, tmul_mul])
    (fun d a => by rw [commCLM_tmul, commCLM_tmul, star_tmul])

theorem commHom_tmul (d : D) (a : A) : commHom D A (tmul d a) = tmul a d := commCLM_tmul D A d a

theorem continuous_commHom : Continuous (commHom D A) := (commCLM D A).continuous

theorem commHom_commHom (x : Carrier D A) : commHom A D (commHom D A x) = x :=
  DFunLike.congr_fun (hom_ext (f := (commHom A D).comp (commHom D A))
    (g := NonUnitalStarAlgHom.id ℝ _) ((continuous_commHom A D).comp (continuous_commHom D A))
    continuous_id fun d a => by
      rw [NonUnitalStarAlgHom.comp_apply, commHom_tmul, commHom_tmul]
      rfl) x

end Comm

theorem punit_action (A : Obj.{u} ℝ PUnit.{1}) (g : PUnit.{1}) (a : A.alg.carrier) :
    A.alg.action g a = a := by
  rw [Subsingleton.elim g 1, A.alg.action.one_apply]

def commEquivHom (D A : Obj.{u} ℝ PUnit.{1}) : EquivHom (object D A) (object A D) where
  toHom := commHom D.alg.carrier A.alg.carrier
  equivariant g x := by
    rw [punit_action (object D A), punit_action (object A D)]

section Lid

variable {G : Type v} [Group G] [TopologicalSpace G] (A : Obj.{u} ℝ G)

def lidLinear : (unitObj.{u}).alg.carrier ⊗[ℝ] A.alg.carrier →ₗ[ℝ] A.alg.carrier :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun d a => d.down • a)
    (fun _ _ a => add_smul _ _ a)
    (fun r d a => mul_smul r d.down a)
    (fun d a b => smul_add d.down a b)
    (fun r d a => smul_comm d.down r a))

def scalarPair {C : Type u} [NonUnitalCStarAlgebra C] (j : Cy A →⋆ₙₐ[ℂ] C)
    (e : ℂ →⋆ₙₐ[ℂ] C) (h : ∀ c x, e c * j x = j (c • x)) (h' : ∀ c x, j x * e c = j (c • x)) :
    Pair (unitObj.{u}).alg.carrier A.alg.carrier where
  C := C
  left :=
    { toFun := fun d => e (d.down : ℂ)
      map_smul' := fun r d => by
        change e ((r * d.down : ℝ) : ℂ) = (r : ℂ) • e (d.down : ℂ)
        rw [Complex.ofReal_mul, ← smul_eq_mul, map_smul]
      map_zero' := by
        change e ((0 : ℝ) : ℂ) = 0
        rw [Complex.ofReal_zero, map_zero]
      map_add' := fun d d' => by
        change e ((d.down + d'.down : ℝ) : ℂ) = e (d.down : ℂ) + e (d'.down : ℂ)
        rw [Complex.ofReal_add, map_add]
      map_mul' := fun d d' => by
        change e ((d.down * d'.down : ℝ) : ℂ) = e (d.down : ℂ) * e (d'.down : ℂ)
        rw [Complex.ofReal_mul, map_mul]
      map_star' := fun d => by
        change e (d.down : ℂ) = star (e (d.down : ℂ))
        rw [← map_star, Complex.star_def, Complex.conj_ofReal] }
  right :=
    { toFun := fun a => j ((form A).ι a)
      map_smul' := fun r a => by
        change j ((form A).ι (r • a)) = (r : ℂ) • j ((form A).ι a)
        rw [(form A).ι_smul, map_smul]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun a b => by rw [map_add, map_add]
      map_mul' := fun a b => by rw [map_mul, map_mul]
      map_star' := fun a => by rw [map_star, map_star] }
  commute _ _ := (h _ _).trans (h' _ _).symm

theorem scalarPair_eval {C : Type u} [NonUnitalCStarAlgebra C] (j : Cy A →⋆ₙₐ[ℂ] C)
    (e : ℂ →⋆ₙₐ[ℂ] C) (h : ∀ c x, e c * j x = j (c • x)) (h' : ∀ c x, j x * e c = j (c • x))
    (z : (unitObj.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    (scalarPair A j e h h').eval z = j ((form A).ι (lidLinear A z)) := by
  induction z with
  | tmul d a =>
    change e (d.down : ℂ) * j ((form A).ι a) = j ((form A).ι (d.down • a))
    rw [h, (form A).ι_smul]
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add, map_add, map_add]
    rfl

theorem norm_lidLinear_le (z : (unitObj.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖lidLinear A z‖ ≤ ‖tens (unitObj.{u}).alg.carrier A.alg.carrier z‖ := by
  let j : Cy A →⋆ₙₐ[ℂ] Unitization ℂ (Cy A) := Unitization.inrNonUnitalStarAlgHom ℂ (Cy A)
  let e : ℂ →⋆ₙₐ[ℂ] Unitization ℂ (Cy A) :=
    NonUnitalStarAlgHom.ofClass (StarAlgHom.ofId ℂ (Unitization ℂ (Cy A)))
  have h (c : ℂ) (x : Cy A) : e c * j x = j (c • x) := by
    change algebraMap ℂ (Unitization ℂ (Cy A)) c * (x : Unitization ℂ (Cy A)) =
      ((c • x : Cy A) : Unitization ℂ (Cy A))
    rw [Unitization.inr_smul, Algebra.smul_def]
  have h' (c : ℂ) (x : Cy A) : j x * e c = j (c • x) :=
    (Algebra.commutes c (j x)).symm.trans (h c x)
  have hn := norm_eval_le (scalarPair A j e h h') z
  rw [scalarPair_eval] at hn
  exact ((form A).norm_ι _).symm.trans_le
    ((Unitization.norm_inr ((form A).ι (lidLinear A z))).symm.trans_le hn)

theorem norm_tens_le_lidLinear (z : (unitObj.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    ‖tens (unitObj.{u}).alg.carrier A.alg.carrier z‖ ≤ ‖lidLinear A z‖ := by
  refine lp.norm_le_of_forall_le (norm_nonneg _) fun i => ?_
  change ‖elementaryLinear (unitObj.{u}).alg.carrier A.alg.carrier z i‖ ≤ _
  rw [elementaryLinear_apply]
  have h : (choice i).eval z = (choice i).left oneElement * (choice i).right (lidLinear A z) := by
    induction z with
    | tmul d a =>
      have hd : d = d.down • oneElement := ULift.down_injective (mul_one d.down).symm
      change (choice i).left d * (choice i).right a =
        (choice i).left oneElement * (choice i).right (d.down • a)
      conv_lhs => rw [hd]
      rw [map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
    | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, mul_add]
  rw [h]
  have h1 : ‖(choice i).left oneElement‖ ≤ 1 :=
    (norm_hom_le (choice i).left oneElement).trans_eq (norm_one (α := ℝ))
  exact (norm_mul_le _ _).trans (by
    simpa only [one_mul] using mul_le_mul h1 (norm_hom_le (choice i).right (lidLinear A z))
      (norm_nonneg _) zero_le_one)

def lidCLM : Product unitObj.{u} A →L[ℝ] A.alg.carrier :=
  (lidLinear A).extendOfNorm (tens (unitObj.{u}).alg.carrier A.alg.carrier)

theorem lidCLM_tens (z : (unitObj.{u}).alg.carrier ⊗[ℝ] A.alg.carrier) :
    lidCLM A (tens _ _ z) = lidLinear A z :=
  LinearMap.extendOfNorm_eq denseRange_tens
    ⟨1, fun z => (one_mul ‖tens (unitObj.{u}).alg.carrier A.alg.carrier z‖).symm ▸
      norm_lidLinear_le A z⟩ z

theorem lidCLM_tmul (d : (unitObj.{u}).alg.carrier) (a : A.alg.carrier) :
    lidCLM A (tmul d a) = d.down • a := lidCLM_tens A (d ⊗ₜ a)

def lidHom : Product unitObj.{u} A →⋆ₙₐ[ℝ] A.alg.carrier :=
  ofCLM (lidCLM A)
    (fun d e a b => by
      rw [lidCLM_tmul, lidCLM_tmul, lidCLM_tmul, smul_mul_smul_comm]
      rfl)
    (fun d a => by
      have := A.admissible.1
      rw [lidCLM_tmul, lidCLM_tmul, star_smul]
      rfl)

theorem lidHom_tmul (d : (unitObj.{u}).alg.carrier) (a : A.alg.carrier) :
    lidHom A (tmul d a) = d.down • a := lidCLM_tmul A d a

theorem norm_lidCLM (x : Product unitObj.{u} A) : ‖lidCLM A x‖ = ‖x‖ := by
  refine denseRange_tens.induction_on x
    (isClosed_eq (lidCLM A).continuous.norm continuous_norm) fun z => ?_
  rw [lidCLM_tens]
  exact le_antisymm (norm_lidLinear_le A z) (norm_tens_le_lidLinear A z)

theorem lidHom_bijective : Function.Bijective (lidHom A) := by
  refine ⟨(AddMonoidHomClass.isometry_of_norm (lidCLM A) (norm_lidCLM A)).injective,
    fun a => ⟨tmul oneElement a, ?_⟩⟩
  rw [lidHom_tmul]
  exact one_smul ℝ a

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def lidEquivHom : EquivHom (object unitObj.{u} A) A where
  toHom := lidHom A
  equivariant g x := by
    change lidCLM A (actionMap unitObj A g x) = A.alg.action g (lidCLM A x)
    have hr : Continuous (actionMap unitObj.{u} A g) := continuous_map _ _
    refine denseRange_tens.induction_on x
      (isClosed_eq ((lidCLM A).continuous.comp hr)
        ((A.alg.action.continuous g).comp (lidCLM A).continuous)) fun z => ?_
    induction z with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, map_add]
    | tmul d a =>
      rw [tens_tmul, actionMap_tmul, lidCLM_tmul, lidCLM_tmul]
      exact (A.alg.action.smul_toMonoidHom g d.down a).symm

def lidIso : object unitObj.{u} A ≅ A :=
  KKCone.isoOfBijective (lidEquivHom A) (lidHom_bijective A)

end Lid

end Bost.KK.Bott11
