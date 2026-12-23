module

public import Bost.KK.Category
public import Bost.KK.Descent.Factorization.Quasihom
public import Bost.LocallyCompact.HaarMappingCylinderAction

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement TopologicalSpace ContinuousLinearMap

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (p : EquivHom X Y)

namespace Kernel

set_option backward.isDefEq.respectTransparency false

def sub : NonUnitalStarSubalgebra 𝕜 X.alg.carrier where
  carrier := {a | p.toHom a = 0}
  add_mem' {a b} ha hb := by
    change p.toHom a = 0 at ha
    change p.toHom b = 0 at hb
    change p.toHom (a+b) = 0
    rw [map_add,ha,hb,add_zero]
  zero_mem' := map_zero _
  smul_mem' r a ha := by
    change p.toHom a = 0 at ha
    change p.toHom (r • a) = 0
    rw [map_smul,ha,smul_zero]
  mul_mem' {a b} ha hb := by
    change p.toHom a = 0 at ha
    change p.toHom b = 0 at hb
    change p.toHom (a*b) = 0
    rw [map_mul,ha,hb,mul_zero]
  star_mem' {a} ha := by
    change p.toHom a = 0 at ha
    change p.toHom (star a) = 0
    rw [map_star,ha,star_zero]

abbrev linearSub : Submodule 𝕜 X.alg.carrier := (sub p).toNonUnitalSubalgebra.toSubmodule

theorem mem_sub (a : X.alg.carrier) : a ∈ sub p ↔ p.toHom a = 0 := Iff.rfl

theorem isClosed_sub : IsClosed (sub p : Set X.alg.carrier) :=
  isClosed_eq (AddMonoidHomClass.continuous_of_bound p.toHom 1 fun a => by rw [one_mul]; exact p.norm_le a)
    continuous_const

instance kernelComplete : CompleteSpace (sub p) := (isClosed_sub p).completeSpace_coe

instance kernelCStarRing : CStarRing (sub p) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

theorem mul_mem_left (b : X.alg.carrier) {a : X.alg.carrier} (ha : a ∈ sub p) :
    b*a ∈ sub p := by rw [mem_sub,map_mul,(mem_sub p a).mp ha,mul_zero]

theorem mul_mem_right (b : X.alg.carrier) {a : X.alg.carrier} (ha : a ∈ sub p) :
    a*b ∈ sub p := by rw [mem_sub,map_mul,(mem_sub p a).mp ha,zero_mul]

def action : IsometricAction 𝕜 G (sub p) :=
  X.alg.action.restrictSubalgebra (sub p).toNonUnitalSubalgebra (fun g a ha => by
    change p.toHom (X.alg.action g a) = 0
    rw [p.equivariant, (mem_sub p a).mp ha, map_zero])

instance kernelPreservesStar : (action p).PreservesStar where
  map_star g a := Subtype.ext (IsometricAction.PreservesStar.map_star g a.val)

instance kernelStronglyContinuous : (action p).StronglyContinuous :=
  ⟨fun a => (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) a.val).subtype_mk _⟩

instance kernelSeparability : SeparableSpace (sub p) := by
  have : SecondCountableTopology X.alg.carrier := UniformSpace.secondCountable_of_separable X.alg.carrier
  infer_instance

instance kernelRealScalarTower : IsScalarTower ℝ (sub p) (sub p) :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r x.val y.val)⟩

instance kernelRealSMulComm : SMulCommClass ℝ (sub p) (sub p) :=
  ⟨fun r x y => Subtype.ext (smul_comm r x.val y.val)⟩

theorem kernelIsCStar : IsCStar 𝕜 (sub p) := by
  rw [RealCStar.isCStar_iff_quasi]
  intro a
  obtain ⟨d, h₁, h₂⟩ := (RealCStar.isCStar_iff_quasi.mp X.admissible.2.1) a.val
  have hd : d ∈ sub p := by
    have h := congrArg p.toHom h₁
    have ha : p.toHom a.val = 0 := a.property
    simp only [map_add,map_mul,map_star,map_zero,ha,star_zero,zero_mul,add_zero] at h
    exact h
  exact ⟨⟨d,hd⟩,Subtype.ext h₁,Subtype.ext h₂⟩

abbrev obj : Obj.{u} 𝕜 G where
  alg :=
    { carrier := sub p
      action := action p }
  admissible := ⟨kernelPreservesStar p,kernelIsCStar p,kernelSeparability p⟩
  continuous := kernelStronglyContinuous p

def incl : EquivHom (obj p) X :=
  ⟨NonUnitalStarSubalgebraClass.subtype (sub p),fun _ _ => rfl⟩

def rightOp (b : X.alg.carrier) : sub p →L[𝕜] sub p :=
  (((ContinuousLinearMap.mul 𝕜 X.alg.carrier).flip b).comp (linearSub p).subtypeL).codRestrict
    (linearSub p) fun x => mul_mem_right p b x.property

def rightCLM : X.alg.carrier →L[𝕜] (sub p →L[𝕜] sub p) := by
  let L : X.alg.carrier →ₗ[𝕜] (sub p →L[𝕜] sub p) :=
    { toFun := rightOp p
      map_add' b c := ContinuousLinearMap.ext fun x => Subtype.ext (mul_add x.val b c)
      map_smul' r b := ContinuousLinearMap.ext fun x => Subtype.ext (mul_smul_comm r x.val b) }
  refine L.mkContinuous 1 ?_
  intro b
  change ‖rightOp p b‖ ≤ 1 * ‖b‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound (rightOp p b) (norm_nonneg b) fun x =>
    (norm_mul_le x.val b).trans_eq (mul_comm _ _)

abbrev ambientModule : HilbertModule 𝕜 X.alg.carrier where
  V := sub p
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := rightCLM p
  right_mul b c x := Subtype.ext ((mul_assoc x.val b c).symm)
  right_bound b x := by
    change ‖x.val * b‖ ≤ ‖b‖ * ‖x.val‖
    exact (norm_mul_le _ _).trans_eq (mul_comm _ _)
  inner x y := star x.val * y.val
  inner_add _ _ _ := mul_add _ _ _
  inner_smul r x y := mul_smul_comm _ _ _
  inner_right _ _ _ := (mul_assoc _ _ _).symm
  inner_star _ _ := by rw [star_mul,star_star]
  inner_positive x := ⟨x.val,rfl⟩
  inner_norm x := by
    change ‖star x.val*x.val‖ = ‖x.val‖ ^ 2
    rw [CStarRing.norm_star_mul_self,pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y.val‖) (norm_star x.val))

def leftOp (b : X.alg.carrier) : sub p →L[𝕜] sub p :=
  ((ContinuousLinearMap.mul 𝕜 X.alg.carrier b).comp (linearSub p).subtypeL).codRestrict
    (linearSub p) fun x => mul_mem_left p b x.property

def leftCLM : X.alg.carrier →L[𝕜] (sub p →L[𝕜] sub p) := by
  let L : X.alg.carrier →ₗ[𝕜] (sub p →L[𝕜] sub p) :=
    { toFun := leftOp p
      map_add' b c := ContinuousLinearMap.ext fun x => Subtype.ext (add_mul b c x.val)
      map_smul' r b := ContinuousLinearMap.ext fun x => Subtype.ext (smul_mul_assoc r b x.val) }
  refine L.mkContinuous 1 ?_
  intro b
  change ‖leftOp p b‖ ≤ 1 * ‖b‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound (leftOp p b) (norm_nonneg b) fun x => norm_mul_le b x.val

theorem module_countablyGenerated : (ambientModule p).CountablyGenerated := by
  obtain ⟨x,hx⟩ := self_countablyGenerated (𝕜 := 𝕜) (B := sub p)
    (RealCStar.mem_closure_span_mul_star_rclike (kernelIsCStar p))
  refine ⟨x,hx.mono ?_⟩
  apply SetLike.coe_subset_coe.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨n,b,rfl⟩
  exact Submodule.subset_span ⟨n,b.val,rfl⟩

abbrev equivariantModule : EquivariantHilbertModule X.alg.action where
  hilbert := ambientModule p
  act := (selfEquivariantModule (action p)).act
  act_one := (selfEquivariantModule (action p)).act_one
  act_mul := (selfEquivariantModule (action p)).act_mul
  act_right g x b := Subtype.ext (map_mul (X.alg.action g) x.val b)
  act_inner g x y := by
    change star (X.alg.action g x.val) * X.alg.action g y.val = X.alg.action g (star x.val*y.val)
    rw [map_mul,IsometricAction.PreservesStar.map_star]

instance moduleStronglyContinuous : (equivariantModule p).StronglyContinuous :=
  ⟨fun x => (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x.val).subtype_mk _⟩

instance ambientStarRing : StarRing ↥((ambientModule p).adjointable) :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (ambientModule p)

def leftAdj (b : X.alg.carrier) : (ambientModule p).adjointable :=
  ⟨leftOp p b,leftOp p (star b),fun x y => by
    change star (b*x.val)*y.val=star x.val*(star b*y.val)
    rw [star_mul,mul_assoc]⟩

def leftHom : X.alg.carrier →⋆ₙₐ[𝕜] ↥((ambientModule p).adjointable) where
  toFun := leftAdj p
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (zero_mul x.val))
  map_add' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (add_mul b c x.val))
  map_smul' r b := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (smul_mul_assoc r b x.val))
  map_mul' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (mul_assoc b c x.val))
  map_star' b := Subtype.ext (((ambientModule p).isAdjoint_star (leftAdj p b)).unique (by
    intro x y
    change star (b*x.val)*y.val=star x.val*(star b*y.val)
    rw [star_mul,mul_assoc])).symm

theorem leftHom_norm_le (b : X.alg.carrier) : ‖leftHom p b‖ ≤ ‖b‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg b) fun x => norm_mul_le b x.val

theorem leftHom_equivariant (g : G) (b : X.alg.carrier) :
    (equivariantModule p).translate g (leftHom p b) = leftHom p (X.alg.action g b) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change X.alg.action g (b*X.alg.action g⁻¹ x.val) = X.alg.action g b*x.val
  rw [map_mul,← X.alg.action.mul_apply, mul_inv_cancel,X.alg.action.one_apply]

theorem leftHom_compact (b : X.alg.carrier) (hb : b ∈ sub p) :
    (leftHom p b).val ∈ (ambientModule p).compactOperators := by
  let L : sub p →L[𝕜] ((sub p) →L[𝕜] sub p) := (leftCLM p).comp (linearSub p).subtypeL
  let K := (ambientModule p).compactOperators
  have hspan : Submodule.span 𝕜 (Set.range fun q : sub p × sub p => q.1*star q.2) ≤
      K.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change leftOp p (x.val*star y.val) ∈ K
    have e : leftOp p (x.val*star y.val) = (ambientModule p).rankOne x y :=
      ContinuousLinearMap.ext fun z => Subtype.ext (mul_assoc x.val (star y.val) z.val)
    rw [e]
    exact (ambientModule p).rankOne_mem_compact _ _
  have hcl := (ambientModule p).isClosed_compactOperators.preimage L.continuous
  exact closure_minimal (fun z hz => hspan hz) hcl
    (RealCStar.mem_closure_span_mul_star_rclike (kernelIsCStar p) ⟨b,hb⟩)

abbrev selfModule := selfHilbertModule (𝕜 := 𝕜) (B := sub p)

theorem selfModule_compact_eq : (selfModule p).compactOperators = (ambientModule p).compactOperators := by
  have he : (fun q : sub p × sub p => (selfModule p).rankOne q.1 q.2) =
      fun q => (ambientModule p).rankOne q.1 q.2 := by
    funext q
    exact ContinuousLinearMap.ext fun x => Subtype.ext rfl
  simp only [HilbertModule.compactOperators,he]

instance selfStarRing : StarRing ↥((selfModule p).adjointable) :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (selfModule p)

def leftSelfAdj (b : X.alg.carrier) : (selfModule p).adjointable :=
  ⟨leftOp p b,leftOp p (star b),fun x y => Subtype.ext (by
    change star (b*x.val)*y.val=star x.val*(star b*y.val)
    rw [star_mul,mul_assoc])⟩

def leftSelfHom : X.alg.carrier →⋆ₙₐ[𝕜] ↥((selfModule p).adjointable) where
  toFun := leftSelfAdj p
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (zero_mul x.val))
  map_add' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (add_mul b c x.val))
  map_smul' r b := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (smul_mul_assoc r b x.val))
  map_mul' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (mul_assoc b c x.val))
  map_star' b := Subtype.ext (((selfModule p).isAdjoint_star (leftSelfAdj p b)).unique (by
    intro x y
    apply Subtype.ext
    change star (b*x.val)*y.val=star x.val*(star b*y.val)
    rw [star_mul,mul_assoc])).symm

theorem leftSelfHom_norm_le (b : X.alg.carrier) : ‖leftSelfHom p b‖ ≤ ‖b‖ :=
  leftHom_norm_le p b

theorem leftSelfHom_equivariant (g : G) (b : X.alg.carrier) :
    (selfEquivariantModule (action p)).translate g (leftSelfHom p b) = leftSelfHom p (X.alg.action g b) :=
  by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change X.alg.action g (b*X.alg.action g⁻¹ x.val) = X.alg.action g b*x.val
    rw [map_mul,← X.alg.action.mul_apply, mul_inv_cancel,X.alg.action.one_apply]

theorem leftSelfHom_compact (b : X.alg.carrier) (hb : b ∈ sub p) :
    (leftSelfHom p b).val ∈ (selfModule p).compactOperators := by
  change leftOp p b ∈ (selfModule p).compactOperators
  rw [selfModule_compact_eq p]
  exact leftHom_compact p b hb

end Kernel

end Bost.KK.Factorization
