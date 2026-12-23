module

public import Bost.KK.External.TensorModel
public import Bost.KK.External.TensorMultiplier
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section
open Bost.Analytic OAI.WeakPureInfiniteness ContinuousLinearMap TopologicalSpace Filter
open scoped CStarAlgebra

namespace Bost.KK.External.TensorModel

universe u

variable {B N L₀ : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra N] [NonUnitalCStarAlgebra L₀]
  {M : HilbertModule.{0,u,u} ℂ B}

structure OperatorEmbedding (e : ModuleEmbedding (N := N) (L₀ := L₀) M) where
  corner : M.adjointable →⋆ₙₐ[ℂ] L₀
  corner_vec : ∀ T x, corner T * e.vec x = e.vec (T.val x)

variable {e : ModuleEmbedding (N := N) (L₀ := L₀) M} (o : OperatorEmbedding e)

local notation "L" => L₀

local notation "R" => MinimalTensor (L) N
local notation "U" => MinimalTensor (Unitization ℂ (L)) (Unitization ℂ N)
local notation "W" => vectors e
local notation "H" => hilb e


variable (e)

def restrictOp (F : R →L[ℂ] R) (hF : ∀ x : W, F x.val ∈ W) : W →L[ℂ] W :=
  (F.comp (W).subtypeL).codRestrict W hF

theorem norm_restrictOp_le (F : R →L[ℂ] R) (hF : ∀ x : W, F x.val ∈ W) :
    ‖restrictOp e F hF‖ ≤ ‖F‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact F.le_opNorm x.val

theorem restrictOp_adjoint (F F' : R →L[ℂ] R) (hF : ∀ x : W, F x.val ∈ W) (hF' : ∀ x : W, F' x.val ∈ W)
    (a : U) (hf : ∀ x, unitizedEmbedding (F x) = a * unitizedEmbedding x)
    (hf' : ∀ x, unitizedEmbedding (F' x) = star a * unitizedEmbedding x) :
    (H).IsAdjoint (restrictOp e F hF) (restrictOp e F' hF') := by
  intro x y
  change ↥W at x y
  apply coeff_injective e
  apply unitizedEmbedding_injective
  change unitizedEmbedding (tensorCoeff e (pair e (restrictOp e F hF x) y)) =
    unitizedEmbedding (tensorCoeff e (pair e x (restrictOp e F' hF' y)))
  rw [tensorCoeff_pair,tensorCoeff_pair,map_mul,map_mul,map_star]
  change star (unitizedEmbedding (F x.val)) * unitizedEmbedding y.val =
    star (unitizedEmbedding x.val) * unitizedEmbedding (F' y.val)
  rw [hf,hf',star_mul,mul_assoc]

variable {e}

def ampAmbient (T : M.adjointable) : R →L[ℂ] R := unitizedLeft (o.corner T : Unitization ℂ (L))

theorem ampAmbient_tmul (T : M.adjointable) (v : M.V) (n : N) :
    ampAmbient o T (tmul e v n).val = (tmul e (T.val v) n).val := by
  rw [ampAmbient,tmul_val,tmul_val,unitizedLeft_elementary]
  simp only [Unitization.fst_inr,zero_smul,Unitization.snd_inr,zero_add,o.corner_vec]

theorem ampAmbient_mem (T : M.adjointable) (x : W) : ampAmbient o T x.val ∈ W :=
  closure_span_map_mem (ampAmbient o T).toLinearMap (ampAmbient o T).continuous W isClosed_closure
    (by rintro _ ⟨⟨v,n⟩,rfl⟩; exact (ampAmbient_tmul o T v n).symm ▸ (tmul e (T.val v) n).property) x.property

def ampOp (T : M.adjointable) : W →L[ℂ] W := restrictOp e (ampAmbient o T) (ampAmbient_mem o T)

@[simp] theorem ampOp_tmul (T : M.adjointable) (v : M.V) (n : N) :
    ampOp o T (tmul e v n) = tmul e (T.val v) n := Subtype.ext (ampAmbient_tmul o T v n)

theorem ampOp_adjoint (T : M.adjointable) : (H).IsAdjoint (ampOp o T) (ampOp o (star T)) := by
  apply restrictOp_adjoint e _ _ _ _ (minimalElementary (o.corner T : Unitization ℂ (L)) 1)
  · exact unitizedLeft_spec _
  · intro x
    rw [ampAmbient,unitizedLeft_spec,elementary_star,star_one,map_star,Unitization.inr_star]

def amp : M.adjointable →⋆ₐ[ℂ] (H).adjointable where
  toFun T := ⟨ampOp o T,ampOp o (star T),ampOp_adjoint o T⟩
  map_zero' := Subtype.ext (ext_tmul e fun v n => by
    change ampOp o 0 (tmul e v n) = 0
    rw [ampOp_tmul]
    apply Subtype.ext
    apply Subtype.ext
    change spatialElementary (e.vec (0 : M.V)) n = 0
    rw [map_zero,spatialElementary_zero_left])
  map_add' T S := Subtype.ext (ext_tmul e fun v n => by
    change ampOp o (T+S) (tmul e v n) = ampOp o T (tmul e v n) + ampOp o S (tmul e v n)
    rw [ampOp_tmul,ampOp_tmul,ampOp_tmul]
    apply Subtype.ext
    apply Subtype.ext
    change spatialElementary (e.vec (T.val v + S.val v)) n = _
    rw [map_add,spatialElementary_add_left]; rfl)
  map_mul' T S := Subtype.ext (ext_tmul e fun v n => by
    change ampOp o (T*S) (tmul e v n) = ampOp o T (ampOp o S (tmul e v n))
    rw [ampOp_tmul,ampOp_tmul,ampOp_tmul]; rfl)
  map_one' := Subtype.ext (ext_tmul e fun v n => by change ampOp o 1 (tmul e v n) = tmul e v n; rw [ampOp_tmul]; rfl)
  commutes' r := Subtype.ext (ext_tmul e fun v n => by
    change ampOp o (algebraMap ℂ M.adjointable r) (tmul e v n) = r • tmul e v n
    rw [ampOp_tmul,Algebra.algebraMap_eq_smul_one]
    apply Subtype.ext
    apply Subtype.ext
    change spatialElementary (e.vec (r • v)) n = _
    rw [map_smul,spatialElementary_smul_left]; rfl)
  map_star' T := Subtype.ext (((H).isAdjoint_star ⟨ampOp o T,ampOp o (star T),ampOp_adjoint o T⟩).unique
    (ampOp_adjoint o T)).symm

@[simp] theorem amp_tmul (T : M.adjointable) (v : M.V) (n : N) :
    (amp o T).val (tmul e v n) = tmul e (T.val v) n := ampOp_tmul o T v n

variable (e)

def lmulAmbient (n : N) : R →L[ℂ] R := unitizedRight (n : Unitization ℂ N)

theorem lmulAmbient_tmul (d : N) (v : M.V) (n : N) :
    lmulAmbient (L₀ := L₀) d (tmul e v n).val = (tmul e v (d*n)).val := by
  rw [lmulAmbient,tmul_val,tmul_val,unitizedRight_elementary]
  simp only [Unitization.fst_inr,zero_smul,Unitization.snd_inr,zero_add]

theorem lmulAmbient_mem (n : N) (x : W) : lmulAmbient (L₀ := L₀) n x.val ∈ W :=
  closure_span_map_mem (lmulAmbient (L₀ := L₀) n).toLinearMap (lmulAmbient (L₀ := L₀) n).continuous W isClosed_closure
    (by rintro _ ⟨⟨v,m⟩,rfl⟩; exact (lmulAmbient_tmul e n v m).symm ▸ (tmul e v (n*m)).property) x.property

def lmulOp (n : N) : W →L[ℂ] W := restrictOp e (lmulAmbient (L₀ := L₀) n) (lmulAmbient_mem e n)

@[simp] theorem lmulOp_tmul (d : N) (v : M.V) (n : N) :
    lmulOp e d (tmul e v n) = tmul e v (d*n) := Subtype.ext (lmulAmbient_tmul e d v n)

theorem lmulOp_adjoint (n : N) : (H).IsAdjoint (lmulOp e n) (lmulOp e (star n)) := by
  apply restrictOp_adjoint e _ _ _ _ (minimalElementary 1 (n : Unitization ℂ N))
  · exact unitizedRight_spec _
  · intro x
    rw [lmulAmbient,unitizedRight_spec,elementary_star,star_one,Unitization.inr_star]

def lmul : N →⋆ₙₐ[ℂ] (H).adjointable where
  toFun n := ⟨lmulOp e n,lmulOp e (star n),lmulOp_adjoint e n⟩
  map_zero' := Subtype.ext (ext_tmul e fun v n => by
    change lmulOp e 0 (tmul e v n) = 0
    rw [lmulOp_tmul,zero_mul]
    apply Subtype.ext
    apply Subtype.ext
    change spatialElementary (e.vec v) (0 : N) = 0
    exact spatialElementary_zero_right _)
  map_add' d f := Subtype.ext (ext_tmul e fun v n => by
    change lmulOp e (d+f) (tmul e v n) = lmulOp e d (tmul e v n) + lmulOp e f (tmul e v n)
    rw [lmulOp_tmul,lmulOp_tmul,lmulOp_tmul,add_mul]
    apply Subtype.ext
    exact Subtype.ext (spatialElementary_add_right _ _ _))
  map_mul' d f := Subtype.ext (ext_tmul e fun v n => by
    change lmulOp e (d*f) (tmul e v n) = lmulOp e d (lmulOp e f (tmul e v n))
    rw [lmulOp_tmul,lmulOp_tmul,lmulOp_tmul,mul_assoc])
  map_smul' r d := Subtype.ext (ext_tmul e fun v n => by
    change lmulOp e (r • d) (tmul e v n) = r • lmulOp e d (tmul e v n)
    rw [lmulOp_tmul,lmulOp_tmul,smul_mul_assoc]
    apply Subtype.ext
    exact Subtype.ext (spatialElementary_smul_right _ _ _))
  map_star' d := Subtype.ext (((H).isAdjoint_star ⟨lmulOp e d,lmulOp e (star d),lmulOp_adjoint e d⟩).unique
    (lmulOp_adjoint e d)).symm

@[simp] theorem lmul_tmul (d : N) (v : M.V) (n : N) : (lmul e d).val (tmul e v n) = tmul e v (d*n) := lmulOp_tmul e d v n

variable {e}

theorem amp_lmul_comm (T : M.adjointable) (n : N) : (amp o T).val * (lmul e n).val = (lmul e n).val * (amp o T).val :=
  ext_tmul e fun v m => by
    change ampOp o T (lmulOp e n (tmul e v m)) = lmulOp e n (ampOp o T (tmul e v m))
    rw [lmulOp_tmul,ampOp_tmul,ampOp_tmul,lmulOp_tmul]

section Representation

variable {A : Type u} [NonUnitalCStarAlgebra A] (φ : A →⋆ₙₐ[ℂ] M.adjointable)

def representationAmbient : MinimalTensor A N →⋆ₙₐ[ℂ] R :=
  minimalMapBoth ((o.corner).comp φ) (NonUnitalStarAlgHom.id ℂ N)

theorem representationAmbient_tmul (a : A) (n : N) (v : M.V) (m : N) :
    representationAmbient o φ (minimalElementary a n) * (tmul e v m).val = (tmul e ((φ a).val v) (n*m)).val := by
  rw [representationAmbient,minimalMapBoth_elementary,tmul_val,tmul_val,elementary_mul]
  change minimalElementary (o.corner (φ a) * e.vec v) (n*m) = _
  rw [o.corner_vec]

theorem representationAmbient_mem (a : MinimalTensor A N) (x : W) : representationAmbient o φ a * x.val ∈ W := by
  have h (b : A) (n : N) (x : W) : representationAmbient o φ (minimalElementary b n) * x.val ∈ W := by
    let F := ContinuousLinearMap.mul ℂ R (representationAmbient o φ (minimalElementary b n))
    exact closure_span_map_mem F.toLinearMap F.continuous W isClosed_closure
      (by
        rintro _ ⟨⟨v,m⟩,rfl⟩
        change representationAmbient o φ (minimalElementary b n) * (tmul e v m).val ∈ W
        rw [representationAmbient_tmul]
        exact (tmul e ((φ b).val v) (n*m)).property) x.property
  let T : MinimalTensor A N →L[ℂ] R := ((representationAmbient o φ) : MinimalTensor A N →ₗ[ℂ] R).mkContinuous 1
    (fun z => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le (representationAmbient o φ) z)
  let F := ((ContinuousLinearMap.mul ℂ R).flip x.val).comp T
  exact closure_span_map_mem F.toLinearMap F.continuous W isClosed_closure
    (by rintro _ ⟨⟨b,n⟩,rfl⟩; exact h b n x) (dense_minimalElementary a)

def repOp (a : MinimalTensor A N) : W →L[ℂ] W := restrictOp e (ContinuousLinearMap.mul ℂ R (representationAmbient o φ a)) (representationAmbient_mem o φ a)

theorem norm_repOp (a : MinimalTensor A N) : ‖repOp o φ a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖representationAmbient o φ a * x.val‖ ≤ _
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le _ a) (norm_nonneg _))

theorem repOp_adjoint (a : MinimalTensor A N) : (H).IsAdjoint (repOp o φ a) (repOp o φ (star a)) := by
  intro x y
  change ↥W at x y
  apply coeff_injective e
  change tensorCoeff e (pair e (repOp o φ a x) y) = tensorCoeff e (pair e x (repOp o φ (star a) y))
  rw [tensorCoeff_pair,tensorCoeff_pair]
  change star (representationAmbient o φ a * x.val) * y.val = star x.val * (representationAmbient o φ (star a) * y.val)
  rw [star_mul,map_star,mul_assoc]

def representation : MinimalTensor A N →ₙₐ[ℂ] (W →L[ℂ] W) where
  toFun := repOp o φ
  map_zero' := ContinuousLinearMap.ext fun x => Subtype.ext (by change representationAmbient o φ 0 * x.val = 0; rw [map_zero,zero_mul])
  map_add' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by change representationAmbient o φ (a+b) * x.val = _; rw [map_add,add_mul]; rfl)
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (by change representationAmbient o φ (a*b) * x.val = _; rw [map_mul,mul_assoc]; rfl)
  map_smul' r a := ContinuousLinearMap.ext fun x => Subtype.ext (by change representationAmbient o φ (r • a) * x.val = _; rw [map_smul,smul_mul_assoc]; rfl)

theorem representation_elementary (a : A) (n : N) : representation o φ (minimalElementary a n) = (amp o (φ a)).val * (lmul e n).val :=
  ext_tmul e fun v m => by
    change repOp o φ (minimalElementary a n) (tmul e v m) = ampOp o (φ a) (lmulOp e n (tmul e v m))
    rw [lmulOp_tmul,ampOp_tmul]
    exact Subtype.ext (representationAmbient_tmul o φ a n v m)

end Representation

end Bost.KK.External.TensorModel
