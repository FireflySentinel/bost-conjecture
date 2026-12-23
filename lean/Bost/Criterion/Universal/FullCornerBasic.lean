module

public import Bost.Criterion.Universal.CornerData
public import Bost.KK.RealCStar.IsometricHom
public import Bost.LocallyCompact.HaarMappingCylinderAction

@[expose] public noncomputable section

open TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Universal

open KK Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)

structure CornerMultiplier where
  left : X.alg.carrier →L[𝕜] X.alg.carrier
  right : X.alg.carrier →L[𝕜] X.alg.carrier
  left_idem : ∀ x, left (left x) = left x
  right_idem : ∀ x, right (right x) = right x
  left_right : ∀ x, left (right x) = right (left x)
  left_mul : ∀ x y, left (x*y) = left x*y
  right_mul : ∀ x y, right (x*y) = x*right y
  balanced : ∀ x y, right x*y = x*left y
  star_left : ∀ x, star (left x) = right (star x)
  star_right : ∀ x, star (right x) = left (star x)
  left_norm_le : ∀ x, ‖left x‖ ≤ ‖x‖
  right_norm_le : ∀ x, ‖right x‖ ≤ ‖x‖
  left_equivariant : ∀ g x, left (X.alg.action g x) = X.alg.action g (left x)
  right_equivariant : ∀ g x, right (X.alg.action g x) = X.alg.action g (right x)

namespace CornerMultiplier

variable {X} (P : CornerMultiplier X)

local notation "B" => X.alg.carrier

set_option backward.isDefEq.respectTransparency false

def cornerAlgebra : NonUnitalStarSubalgebra 𝕜 B where
  carrier := {x | P.left x = x ∧ P.right x = x}
  add_mem' {x y} hx hy := ⟨by rw [map_add,hx.1,hy.1],by rw [map_add,hx.2,hy.2]⟩
  zero_mem' := ⟨map_zero _,map_zero _⟩
  mul_mem' {x y} hx hy := ⟨by rw [P.left_mul,hx.1],by rw [P.right_mul,hy.2]⟩
  smul_mem' r x hx := ⟨by rw [map_smul,hx.1],by rw [map_smul,hx.2]⟩
  star_mem' {x} hx := ⟨by rw [← P.star_right,hx.2],by rw [← P.star_left,hx.1]⟩

theorem cornerAlgebra_closed : IsClosed (P.cornerAlgebra : Set B) :=
  (isClosed_eq P.left.continuous continuous_id).inter (isClosed_eq P.right.continuous continuous_id)

instance : CompleteSpace P.cornerAlgebra := P.cornerAlgebra_closed.completeSpace_coe

instance : CStarRing P.cornerAlgebra where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

instance : IsScalarTower ℝ P.cornerAlgebra P.cornerAlgebra :=
  ⟨fun r x y => Subtype.ext (smul_mul_assoc r x.val y.val)⟩

instance : SMulCommClass ℝ P.cornerAlgebra P.cornerAlgebra :=
  ⟨fun r x y => Subtype.ext (smul_comm r x.val y.val)⟩

theorem cornerAlgebra_isCStar : IsCStar 𝕜 P.cornerAlgebra := by
  rw [isCStar_iff_quasi]
  intro a
  obtain ⟨y,h₁,h₂⟩ := (isCStar_iff_quasi.mp X.admissible.2.1) a.val
  have hA : P.left (star a.val*a.val) = star a.val*a.val := by
    rw [P.left_mul,← P.star_right,a.property.2]
  have hB : P.right (star a.val*a.val) = star a.val*a.val := by rw [P.right_mul,a.property.2]
  have hyL : y = -(star a.val*a.val+star a.val*a.val*y) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_assoc] using h₁
  have hyR : y = -(star a.val*a.val+y*(star a.val*a.val)) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa only [add_assoc,add_left_comm,add_comm] using h₂
  have hy : y ∈ P.cornerAlgebra := by
    change P.left y = y ∧ P.right y = y
    constructor
    · calc P.left y = P.left (-(star a.val*a.val+star a.val*a.val*y)) := congrArg P.left hyL
        _ = -(star a.val*a.val+star a.val*a.val*y) := by rw [map_neg,map_add,P.left_mul (star a.val*a.val),hA]
        _ = y := hyL.symm
    · calc P.right y = P.right (-(star a.val*a.val+y*(star a.val*a.val))) := congrArg P.right hyR
        _ = -(star a.val*a.val+y*(star a.val*a.val)) := by rw [map_neg,map_add,P.right_mul y,hB]
        _ = y := hyR.symm
  exact ⟨⟨y,hy⟩,Subtype.ext h₁,Subtype.ext h₂⟩

def cornerAction : IsometricAction 𝕜 G P.cornerAlgebra :=
  X.alg.action.restrictSubalgebra P.cornerAlgebra.toNonUnitalSubalgebra (fun g a ha => by
    change P.left a = a ∧ P.right a = a at ha
    change P.left (X.alg.action g a) = _ ∧ P.right (X.alg.action g a) = _
    rw [P.left_equivariant,P.right_equivariant,ha.1,ha.2]
    exact ⟨rfl,rfl⟩)

instance : P.cornerAction.PreservesStar where
  map_star g a := Subtype.ext (IsometricAction.PreservesStar.map_star g a.val)

instance : P.cornerAction.StronglyContinuous :=
  ⟨fun a => (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) a.val).subtype_mk _⟩

instance : SeparableSpace P.cornerAlgebra := by
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  infer_instance

abbrev cornerObject : Obj.{u} 𝕜 G where
  alg := {carrier := P.cornerAlgebra,action := P.cornerAction}
  admissible := ⟨inferInstance,P.cornerAlgebra_isCStar,inferInstance⟩
  continuous := inferInstance

def cornerInclusion : EquivHom P.cornerObject X :=
  ⟨NonUnitalStarSubalgebraClass.subtype P.cornerAlgebra,fun _ _=>rfl⟩

def moduleSub : Submodule 𝕜 B := (P.right-1).ker

theorem mem_moduleSub (x : B) : x ∈ P.moduleSub ↔ P.right x = x := sub_eq_zero

theorem moduleSub_closed : IsClosed (P.moduleSub : Set B) := (P.right-1).isClosed_ker

instance : CompleteSpace P.moduleSub := P.moduleSub_closed.completeSpace_coe

theorem module_inner_mem (x y : P.moduleSub) : star x.val*y.val ∈ P.cornerAlgebra := by
  change P.left (star x.val*y.val) = _ ∧ P.right (star x.val*y.val) = _
  rw [P.left_mul,← P.star_right,(P.mem_moduleSub _).mp x.property,
    P.right_mul,(P.mem_moduleSub _).mp y.property]
  exact ⟨rfl,rfl⟩

theorem module_right_mem (b : P.cornerAlgebra) (x : P.moduleSub) : x.val*b.val ∈ P.moduleSub := by
  rw [P.mem_moduleSub,P.right_mul,b.property.2]

def moduleRightLin : P.cornerAlgebra →ₗ[𝕜] P.moduleSub →ₗ[𝕜] P.moduleSub :=
  LinearMap.mk₂ 𝕜 (fun b x => ⟨x.val*b.val,P.module_right_mem b x⟩)
    (fun b c x => Subtype.ext (mul_add x.val b.val c.val))
    (fun r b x => Subtype.ext (mul_smul_comm r x.val b.val))
    (fun b x y => Subtype.ext (add_mul x.val y.val b.val))
    (fun r b x => Subtype.ext (smul_mul_assoc r x.val b.val))

theorem pos_square_root {a : B} (ha : IsPos a) : ∃ s : B, IsSelfAdjoint s ∧ s*s=a := by
  have : StarModule ℝ B := X.alg.starModule_real
  have hR := isCStar_real X.admissible.2.1
  obtain ⟨s,hs,hss,-⟩ := ((isPos_iff_pos hR).mp ha).sqrt (specReal_unitization hR)
  have hfst : s.fst = 0 := by
    have h := congrArg (fun z : Unitization ℝ B => z.fst) hss
    simpa using h
  have hsa : star s.snd=s.snd := by
    have h := congrArg (fun z : Unitization ℝ B => z.snd) hs.1.star_eq
    simpa using h
  refine ⟨s.snd,hsa,?_⟩
  have h := congrArg (fun z : Unitization ℝ B => z.snd) hss
  simpa only [Unitization.snd_mul,hfst,zero_smul,zero_add,Unitization.snd_inr] using h

theorem corner_square_root (x : P.moduleSub) : ∃ s : P.cornerAlgebra, star s*s = ⟨star x.val*x.val,P.module_inner_mem x x⟩ := by
  obtain ⟨s,hs,hss⟩ := pos_square_root (X := X) (isPos_star_mul_self x.val)
  have hc := P.module_inner_mem x x
  have hl : P.left (s*s) = s*s := by rw [hss]; exact hc.1
  have hr : P.right (s*s) = s*s := by rw [hss]; exact hc.2
  have hz : star (s-P.right s)*(s-P.right s)=0 := by
    rw [star_sub,P.star_right,hs.star_eq,sub_mul,mul_sub,mul_sub,
      ← P.right_mul,← P.left_mul,← P.left_mul,← P.right_mul,hl,hr,hl]
    abel
  have hn : ‖s-P.right s‖*‖s-P.right s‖=0 := by rw [← CStarRing.norm_star_mul_self,hz,norm_zero]
  have hsR := sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))
  have hsL : P.left s=s := by rw [← hs.star_eq,← P.star_right,← hsR,hs.star_eq]
  refine ⟨⟨s,hsL,hsR.symm⟩,Subtype.ext ?_⟩
  change star s*s=star x.val*x.val
  rw [hs.star_eq,hss]

abbrev cornerModule : HilbertModule 𝕜 P.cornerAlgebra where
  V := P.moduleSub
  complete := inferInstance
  right := (P.moduleRightLin).mkContinuous₂ 1 (fun b x => by rw [one_mul]; exact (norm_mul_le x.val b.val).trans_eq (mul_comm _ _))
  right_mul b c x := Subtype.ext (mul_assoc x.val b.val c.val).symm
  right_bound b x := (norm_mul_le x.val b.val).trans_eq (mul_comm _ _)
  inner x y := ⟨star x.val*y.val,P.module_inner_mem x y⟩
  inner_add x y z := Subtype.ext (mul_add _ _ _)
  inner_smul r x y := Subtype.ext (mul_smul_comm _ _ _)
  inner_right x y b := Subtype.ext (mul_assoc _ _ _).symm
  inner_star x y := Subtype.ext (by
    change star (star x.val*y.val)=star y.val*x.val
    rw [star_mul,star_star])
  inner_positive x := by obtain ⟨s,hs⟩ := P.corner_square_root x; exact ⟨s,hs.symm⟩
  inner_norm x := by change ‖star x.val*x.val‖=‖x.val‖^2; rw [CStarRing.norm_star_mul_self,pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y.val‖) (norm_star x.val))

end CornerMultiplier
end Bost.Criterion.Universal
