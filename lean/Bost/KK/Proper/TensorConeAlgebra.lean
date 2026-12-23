module

public import Bost.KK.InductionTensorFlipCore
public import Bost.KK.External.TensorZero
public import Bost.KK.External.TensorDense
public import Bost.Almost.C0ConstantTensor
public import Bost.KK.External.TensorObject
public import Bost.MeyerNest.KKCone.Paths

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open scoped ZeroAtInfty

namespace Bost.KK.Proper

open Bost.Analytic Bost.KK Bost.KK.External Bost.Statement
open OAI.WeakPureInfiniteness
open MeyerNest.KKCone MeyerNest.Loop unitInterval

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} ℂ G} (f : EquivHom X Y) (D : Obj.{u} ℂ G)

local notation "C" => obj f
local notation "F" => Obj.tensorRightHom D f
local notation "P" => Obj.tensorRightHom D (proj f)
local notation "Q" => fun t => Obj.tensorRightHom D (eval f t)
local notation "A" => Bost.Statement.GAlgebra.carrier (Obj.alg (Obj.tensor C D))

theorem tensorConeEval_continuous (a : A) :
    Continuous fun t => (Q t).toHom a := by
  let r (t : I) : MinimalTensor (C).alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (Y.tensor D).alg.carrier :=
    (Q t).toHom.comp shrinkUp
  let L (t : I) : MinimalTensor (C).alg.carrier D.alg.carrier →L[ℂ] (Y.tensor D).alg.carrier :=
    ⟨(r t : MinimalTensor (C).alg.carrier D.alg.carrier →ₗ[ℂ] (Y.tensor D).alg.carrier),
      nonUnitalStarHom_continuous (r t)⟩
  have hL (t : I) : ‖L t‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun z => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le (r t) z)
  have hC : ∀ z ∈ range (fun p : (C).alg.carrier × D.alg.carrier => minimalElementary p.1 p.2),
      Continuous (fun t => L t z) := by
    rintro _ ⟨⟨x,d⟩,rfl⟩
    have he (t : I) : L t (minimalElementary x d) = shrinkUp (minimalElementary ((eval f t).toHom x) d) :=
      tensorMap_elem _ _ _ _
    have ht : Continuous fun t => minimalElementary ((eval f t).toHom x) d :=
      ((spatialBilinear Y.alg.carrier D.alg.carrier).flip d).continuous.comp (eval_continuous f x)
      |>.subtype_mk _
    exact (shrinkIsometry.symm.continuous.comp ht).congr (fun t => (he t).symm)
  have h := ContinuousKasparovCycle.continuous_of_dense_bounded_span L 1 zero_le_one hL
    dense_minimalElementary hC (shrinkDown a)
  exact h.congr fun t => by
    change (Q t).toHom (shrinkUp (shrinkDown a)) = _
    rw [show shrinkUp (shrinkDown a)=a from shrinkEquiv.symm_apply_apply a]

theorem tensorConeEval_zero (a : A) : (Q 0).toHom a=0 := by
  have h : eval f 0 = EquivHom.zero C Y := EquivHom.ext (eval_zero f)
  change (Obj.tensorRightHom D (eval f 0)).toHom a=0
  rw [h]
  change tensorMap 0 (NonUnitalStarAlgHom.id ℂ D.alg.carrier) a=0
  exact DFunLike.congr_fun (tensorMap_zero_left (D:=D.alg.carrier)) a

theorem tensorConeEval_one (a : A) : (Q 1).toHom a=(F).toHom ((P).toHom a) := by
  have h : eval f 1 = (proj f).comp f := EquivHom.ext (eval_one f)
  change (Obj.tensorRightHom D (eval f 1)).toHom a=(F).toHom ((P).toHom a)
  rw [h]
  change tensorMap (f.toHom.comp (proj f).toHom) (NonUnitalStarAlgHom.id ℂ _) a = _
  exact DFunLike.congr_fun (tensorMap_comp (proj f).toHom (NonUnitalStarAlgHom.id ℂ _)
    f.toHom (NonUnitalStarAlgHom.id ℂ _)) a

def tensorConeHom : EquivHom ((C).tensor D) (obj F) :=
  intoCone F P Q (tensorConeEval_continuous f D) (tensorConeEval_zero f D) (tensorConeEval_one f D)

theorem tensorConeHom_proj (a : A) :
    (proj F).toHom ((tensorConeHom f D).toHom a)=(P).toHom a := rfl

theorem tensorConeHom_eval (a : A) (t : I) :
    (eval F t).toHom ((tensorConeHom f D).toHom a)=(Q t).toHom a := rfl

def coneTestCarrier : Option I → Type u
  | none => X.alg.carrier
  | some _ => Y.alg.carrier

instance (i : Option I) : NonUnitalCStarAlgebra (coneTestCarrier (X:=X) (Y:=Y) i) := by
  cases i <;> dsimp [coneTestCarrier] <;> infer_instance

def coneTest (i : Option I) : (C).alg.carrier →⋆ₙₐ[ℂ] coneTestCarrier (X:=X) (Y:=Y) i :=
  match i with
  | none => (proj f).toHom
  | some t => (eval f t).toHom

theorem coneTest_norm (a : (C).alg.carrier) (M : ℝ) (hM : 0≤M)
    (h : ∀ i, ‖coneTest f i a‖≤M) : ‖a‖≤M := by
  change max ‖a.val.1‖ ‖a.val.2‖≤M
  apply max_le
  · exact h none
  · exact (ContinuousMap.norm_le _ hM).mpr (fun t => h (some t))

theorem tensorConeHom_injective : Function.Injective (tensorConeHom f D).toHom := by
  intro a b e
  apply sub_eq_zero.mp
  apply shrinkEquiv.injective
  change shrinkDown (a-b)=shrinkDown (0:A)
  refine Eq.trans ?_ (map_zero (shrinkDown : SmallCStar.{u} (MinimalTensor (C).alg.carrier D.alg.carrier) →⋆ₙₐ[ℂ] MinimalTensor (C).alg.carrier D.alg.carrier)).symm
  apply minimalMapBoth_jointly_injective_left (coneTest f) (coneTest_norm f)
  intro i
  cases i with
  | none =>
    have h := congrArg (proj F).toHom e
    rw [tensorConeHom_proj,tensorConeHom_proj] at h
    have hz : (P).toHom (a-b)=0 := by rw [map_sub,h,sub_self]
    apply (shrinkEquiv : SmallCStar.{u} (MinimalTensor X.alg.carrier D.alg.carrier) ≃ MinimalTensor X.alg.carrier D.alg.carrier).symm.injective
    exact hz.trans (map_zero (shrinkUp : MinimalTensor X.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (X.tensor D).alg.carrier)).symm
  | some t =>
    have h := congrArg (eval F t).toHom e
    rw [tensorConeHom_eval,tensorConeHom_eval] at h
    have hz : (Q t).toHom (a-b)=0 := by rw [map_sub,h,sub_self]
    apply (shrinkEquiv : SmallCStar.{u} (MinimalTensor Y.alg.carrier D.alg.carrier) ≃ MinimalTensor Y.alg.carrier D.alg.carrier).symm.injective
    exact hz.trans (map_zero (shrinkUp : MinimalTensor Y.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (Y.tensor D).alg.carrier)).symm

def coneLift (a : X.alg.carrier) : (C).alg.carrier :=
  ⟨(a,⟨fun t : I => (t.val:ℂ) • f.toHom a,Complex.continuous_ofReal.comp continuous_subtype_val |>.smul continuous_const⟩),
    by
      constructor
      · change ((0:ℝ):ℂ) • f.toHom a=0
        rw [Complex.ofReal_zero,zero_smul]
      · change ((1:ℝ):ℂ) • f.toHom a=f.toHom a
        rw [Complex.ofReal_one,one_smul]⟩

theorem coneLift_proj (a : X.alg.carrier) : (proj f).toHom (coneLift f a)=a := rfl

theorem coneLift_eval (a : X.alg.carrier) (t : I) :
    (eval f t).toHom (coneLift f a)=(t.val:ℂ) • f.toHom a := rfl

def coneLiftCLM : X.alg.carrier →L[ℂ] (C).alg.carrier :=
  LinearMap.mkContinuous
    { toFun := coneLift f
      map_add' a b := by
        apply ext_obj f
        · rw [map_add,coneLift_proj,coneLift_proj,coneLift_proj]
        · intro t
          rw [map_add,coneLift_eval,coneLift_eval,coneLift_eval,map_add,smul_add]
      map_smul' c a := by
        change coneLift f (c • a)=c • coneLift f a
        apply ext_obj f
        · rw [map_smul,coneLift_proj,coneLift_proj]
        · intro t
          rw [map_smul,coneLift_eval,coneLift_eval,map_smul,smul_comm] }
    1 (fun a => by
      rw [one_mul]
      change max ‖a‖ ‖(coneLift f a).val.2‖≤‖a‖
      apply max_le le_rfl
      apply (ContinuousMap.norm_le _ (norm_nonneg a)).mpr
      intro t
      change ‖(t.val:ℂ) • f.toHom a‖≤‖a‖
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.prop.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.prop.2).trans (f.norm_le a))

theorem tensorConeLift_elementary (a : X.alg.carrier) (d : D.alg.carrier) :
    (tensorConeHom f D).toHom (shrinkUp (minimalElementary (coneLift f a) d)) =
      coneLift F (shrinkUp (minimalElementary a d)) := by
  apply ext_obj F
  · refine (tensorConeHom_proj f D _).trans ?_
    refine Eq.trans ?_ (coneLift_proj F _).symm
    change tensorMap (proj f).toHom (NonUnitalStarAlgHom.id ℂ _) _=_
    rw [tensorMap_elem,coneLift_proj]
    rfl
  · intro t
    refine (tensorConeHom_eval f D _ t).trans ?_
    refine Eq.trans ?_ (coneLift_eval F _ t).symm
    change tensorMap (eval f t).toHom (NonUnitalStarAlgHom.id ℂ _) _ =
      (t.val:ℂ) • tensorMap f.toHom (NonUnitalStarAlgHom.id ℂ _) (shrinkUp (minimalElementary a d))
    rw [tensorMap_elem,tensorMap_elem,coneLift_eval]
    refine Eq.trans ?_ (map_smul (shrinkUp : MinimalTensor Y.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (Y.tensor D).alg.carrier) _ _)
    congr 1
    apply Subtype.ext
    exact spatialElementary_smul_left _ _ _

theorem tensorConeLift_mem_range (a : (X.tensor D).alg.carrier) :
    coneLift F a ∈ range (tensorConeHom f D).toHom := by
  let r := (tensorConeHom f D).toHom
  let T : Submodule ℂ (obj F).alg.carrier :=
    (r : A →ₗ[ℂ] (obj F).alg.carrier).range
  have hT : IsClosed (T : Set (obj F).alg.carrier) := nonUnitalStarHom_isClosed_range r
  let s : MinimalTensor X.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (X.tensor D).alg.carrier := shrinkUp
  let L := (coneLiftCLM F).comp ((s : MinimalTensor X.alg.carrier D.alg.carrier →ₗ[ℂ]
    (X.tensor D).alg.carrier).mkContinuous 1
      (fun z => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le s z))
  have hs : L (shrinkDown a) = coneLift F a := by
    change coneLift F (shrinkUp (shrinkDown a))=_
    rw [show shrinkUp (shrinkDown a)=a from shrinkEquiv.symm_apply_apply a]
  rw [← hs]
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary L T hT
  intro x d
  refine ⟨shrinkUp (minimalElementary (coneLift f x) d),?_⟩
  exact tensorConeLift_elementary f D x d

def tensorSuspEval (t : I) : EquivHom (Y.susp.tensor D) (Y.tensor D) :=
  Obj.tensorRightHom D (atTime Y t)

private theorem tensorSuspEval_comp (t : I) :
    (Obj.tensorRightHom D (incl f)).comp (Q t) = tensorSuspEval (Y:=Y) D t := by
  apply EquivHom.ext
  intro a
  change ((tensorMap (eval f t).toHom (NonUnitalStarAlgHom.id ℂ _)).comp
    (tensorMap (incl f).toHom (NonUnitalStarAlgHom.id ℂ _))) a=_
  rw [← tensorMap_comp]
  have he : (eval f t).toHom.comp (incl f).toHom = (atTime Y t).toHom :=
    NonUnitalStarAlgHom.ext (fun y => eval_incl f y t)
  rw [he]
  rfl

include f in
theorem tensorSuspEval_continuous (a : (Y.susp.tensor D).alg.carrier) :
    Continuous fun t => (tensorSuspEval (Y:=Y) D t).toHom a :=
  (tensorConeEval_continuous f D ((Obj.tensorRightHom D (incl f)).toHom a)).congr (fun t =>
    congrArg (fun q => q.toHom a) (tensorSuspEval_comp f D t))

include f in
theorem tensorSuspEval_zero (a : (Y.susp.tensor D).alg.carrier) :
    (tensorSuspEval (Y:=Y) D 0).toHom a=0 := by
  rw [← tensorSuspEval_comp f D]
  exact tensorConeEval_zero f D _

theorem tensorSuspEval_one (a : (Y.susp.tensor D).alg.carrier) :
    (tensorSuspEval (Y:=Y) D 1).toHom a=0 := by
  have h : atTime Y 1 = EquivHom.zero Y.susp Y := EquivHom.ext (atTime_one Y)
  change (Obj.tensorRightHom D (atTime Y 1)).toHom a=0
  rw [h]
  change tensorMap 0 (NonUnitalStarAlgHom.id ℂ D.alg.carrier) a=0
  exact DFunLike.congr_fun (tensorMap_zero_left (D:=D.alg.carrier)) a

def tensorSuspHom : EquivHom (Y.susp.tensor D) (Y.tensor D).susp :=
  into (tensorSuspEval (Y:=Y) D) (tensorSuspEval_continuous f D)
    (tensorSuspEval_zero f D) (tensorSuspEval_one D)

theorem tensorSuspHom_eval (a : (Y.susp.tensor D).alg.carrier) (t : I) :
    (atTime (Y.tensor D) t).toHom ((tensorSuspHom f D).toHom a)=
      (tensorSuspEval (Y:=Y) D t).toHom a := atTime_into _ _ _ _ _ _

theorem tensorSuspHom_injective : Function.Injective (tensorSuspHom f D).toHom := by
  intro a b h
  apply sub_eq_zero.mp
  apply shrinkEquiv.injective
  change shrinkDown (a-b)=shrinkDown (0:(Y.susp.tensor D).alg.carrier)
  refine Eq.trans ?_ (map_zero (shrinkDown : SmallCStar.{u} (MinimalTensor Y.susp.alg.carrier D.alg.carrier) →⋆ₙₐ[ℂ] MinimalTensor Y.susp.alg.carrier D.alg.carrier)).symm
  apply minimalMapBoth_jointly_injective_left (fun t : I => (atTime Y t).toHom) (fun z M hM he => by
    rw [← (isometry_toInterval Y).norm_map_of_map_zero (map_zero (toInterval Y)) z]
    exact (ContinuousMap.norm_le _ hM).mpr he)
  intro t
  have he := congrArg (atTime (Y.tensor D) t).toHom h
  rw [tensorSuspHom_eval,tensorSuspHom_eval] at he
  have he' : (tensorSuspEval (Y:=Y) D t).toHom (a-b)=0 := by rw [map_sub,he,sub_self]
  apply (shrinkEquiv : SmallCStar.{u} (MinimalTensor Y.alg.carrier D.alg.carrier) ≃ MinimalTensor Y.alg.carrier D.alg.carrier).symm.injective
  exact he'.trans (map_zero (shrinkUp : MinimalTensor Y.alg.carrier D.alg.carrier →⋆ₙₐ[ℂ] (Y.tensor D).alg.carrier)).symm

private def cubeLiftDown :
    C₀(ULift.{u} (openCube 1),Y.alg.carrier) →⋆ₙₐ[ℂ] Y.susp.alg.carrier where
  toFun f := ⟨⟨fun x => f (ULift.up x), f.continuous.comp continuous_uliftUp⟩,
    f.zero_at_infty'.comp Homeomorph.ulift.symm.isClosedEmbedding.tendsto_cocompact⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

private theorem constantEval_diagonal (z : MinimalTensor C₀(ULift.{u} (openCube 1),Y.alg.carrier) D.alg.carrier)
    (t : I) (ht : Bost.MeyerNest.Cone.diag t ∈ openCube 1) :
    ConstantTensor.constantEval (ULift.up.{u} (⟨Bost.MeyerNest.Cone.diag t,ht⟩ : openCube 1)) z =
      minimalMapBoth (atTime Y t).toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
        (minimalMapBoth (cubeLiftDown (Y:=Y)) (NonUnitalStarAlgHom.id ℂ D.alg.carrier) z) := by
  have he : c0EvalHom Y.alg.carrier (ULift.up.{u} (⟨Bost.MeyerNest.Cone.diag t,ht⟩ : openCube 1)) =
      (atTime Y t).toHom.comp (cubeLiftDown (Y:=Y)) := by
    apply NonUnitalStarAlgHom.ext
    intro a
    change a (ULift.up ⟨Bost.MeyerNest.Cone.diag t,ht⟩) = evalAt (Bost.MeyerNest.Cone.diag t) (cubeLiftDown (Y:=Y) a)
    unfold evalAt
    rw [dite_eq_left ht]
    rfl
  unfold ConstantTensor.constantEval
  rw [he]
  exact DFunLike.congr_fun (minimalMapBoth_comp (cubeLiftDown (Y:=Y)) (NonUnitalStarAlgHom.id ℂ D.alg.carrier)
    (atTime Y t).toHom (NonUnitalStarAlgHom.id ℂ D.alg.carrier)) z

theorem tensorSuspHom_surjective : Function.Surjective (tensorSuspHom f D).toHom := by
  intro a
  have : LocallyCompactSpace (ULift.{u} (openCube 1)) := Homeomorph.ulift.isOpenEmbedding.locallyCompactSpace
  let j : (Y.tensor D).alg.carrier →⋆ₙₐ[ℂ] MinimalTensor Y.alg.carrier D.alg.carrier := shrinkDown
  have hzero : Tendsto j (𝓝 0) (𝓝 0) := by
    have h := (nonUnitalStarHom_continuous j).tendsto 0
    rwa [map_zero] at h
  let a' : C₀(openCube 1,(Y.tensor D).alg.carrier) := a
  let b : C₀(ULift.{u} (openCube 1),MinimalTensor Y.alg.carrier D.alg.carrier) :=
    ⟨⟨fun x => j (a' x.down), (nonUnitalStarHom_continuous j).comp (a'.continuous.comp continuous_uliftDown)⟩,
      hzero.comp (a'.zero_at_infty'.comp Homeomorph.ulift.isClosedEmbedding.tendsto_cocompact)⟩
  obtain ⟨z',hz⟩ := ConstantTensor.constantTensorHom_surjective b
  let z : MinimalTensor Y.susp.alg.carrier D.alg.carrier :=
    minimalMapBoth (cubeLiftDown (Y:=Y)) (NonUnitalStarAlgHom.id ℂ D.alg.carrier) z'
  refine ⟨shrinkUp z,?_⟩
  apply atTime_injective
  intro t
  refine (tensorSuspHom_eval f D _ t).trans ?_
  by_cases ht : Bost.MeyerNest.Cone.diag t ∈ openCube 1
  · apply shrinkEquiv.injective
    have he := congrArg (fun q : C₀(ULift.{u} (openCube 1),MinimalTensor Y.alg.carrier D.alg.carrier) =>
      q (ULift.up ⟨Bost.MeyerNest.Cone.diag t,ht⟩)) hz
    rw [ConstantTensor.constantTensorHom_apply,constantEval_diagonal D z' t ht] at he
    change shrinkEquiv (shrinkEquiv.symm (minimalMapBoth (atTime Y t).toHom (NonUnitalStarAlgHom.id ℂ _) (shrinkEquiv (shrinkEquiv.symm z)))) =
      shrinkEquiv ((atTime (Y.tensor D) t).toHom a)
    simp only [Equiv.apply_symm_apply]
    rw [atTime_raw,show evalAt (Bost.MeyerNest.Cone.diag t) a = a' ⟨Bost.MeyerNest.Cone.diag t,ht⟩ from dite_eq_left ht]
    exact he
  · have he : (atTime Y t).toHom=0 := by
      ext x
      rw [atTime_raw]
      exact dite_eq_right ht
    change tensorMap (atTime Y t).toHom (NonUnitalStarAlgHom.id ℂ _) (shrinkUp z)=_
    rw [he,tensorMap_zero_left,atTime_raw]
    unfold evalAt
    rw [dite_eq_right ht]
    rfl

theorem tensorConeHom_incl (a : (Y.susp.tensor D).alg.carrier) :
    (tensorConeHom f D).toHom ((Obj.tensorRightHom D (incl f)).toHom a) =
      (incl F).toHom ((tensorSuspHom f D).toHom a) := by
  apply ext_obj F
  · rw [tensorConeHom_proj,proj_incl]
    change ((tensorMap (proj f).toHom (NonUnitalStarAlgHom.id ℂ _)).comp
      (tensorMap (incl f).toHom (NonUnitalStarAlgHom.id ℂ _))) a=0
    rw [← tensorMap_comp]
    have h : (proj f).toHom.comp (incl f).toHom=0 :=
      NonUnitalStarAlgHom.ext (proj_incl f)
    rw [h]
    exact DFunLike.congr_fun (tensorMap_zero_left (D:=D.alg.carrier)) a
  · intro t
    rw [tensorConeHom_eval,eval_incl,tensorSuspHom_eval]
    exact congrArg (fun h => h.toHom a) (tensorSuspEval_comp f D t)

theorem tensorConeHom_surjective : Function.Surjective (tensorConeHom f D).toHom := by
  intro x
  obtain ⟨a,ha⟩ := tensorConeLift_mem_range f D ((proj F).toHom x)
  have hp : (proj F).toHom (x-(tensorConeHom f D).toHom a)=0 := by
    rw [map_sub,ha,coneLift_proj,sub_self]
  obtain ⟨b,hb⟩ := Bost.MeyerNest.Cone.exists_incl (hom F) (x-(tensorConeHom f D).toHom a) hp
  obtain ⟨c,hc⟩ := tensorSuspHom_surjective f D b
  refine ⟨(Obj.tensorRightHom D (incl f)).toHom c + a,?_⟩
  rw [map_add,tensorConeHom_incl,hc]
  exact (congrArg (· + (tensorConeHom f D).toHom a) hb).trans (sub_add_cancel _ _)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def tensorSuspIso : Y.susp.tensor D ≅ (Y.tensor D).susp :=
  isoOfBijective (tensorSuspHom f D)
    ⟨tensorSuspHom_injective f D,tensorSuspHom_surjective f D⟩

def tensorConeIso : (obj f).tensor D ≅ obj F :=
  isoOfBijective (tensorConeHom f D)
    ⟨tensorConeHom_injective f D,tensorConeHom_surjective f D⟩

end Bost.KK.Proper
