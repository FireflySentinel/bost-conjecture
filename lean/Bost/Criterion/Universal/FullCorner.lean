module

public import Bost.Criterion.Universal.FullCornerBasic
public import Bost.Criterion.Universal.Morita
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal.CornerMultiplier

open KK Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X : Obj.{u} 𝕜 G} (P : CornerMultiplier X)

local notation "B" => X.alg.carrier
local notation "A" => P.cornerAlgebra
local notation "V" => P.moduleSub
local notation "M" => P.cornerModule

set_option backward.isDefEq.respectTransparency false

def moduleAct (g : G) (x : V) : V :=
  ⟨X.alg.action g x.val,(P.mem_moduleSub _).mpr (by rw [P.right_equivariant,(P.mem_moduleSub _).mp x.property])⟩

abbrev equivModule : EquivariantHilbertModule P.cornerAction where
  hilbert := M
  act g :=
    { toLinearEquiv :=
      { toFun := P.moduleAct g
        invFun := P.moduleAct g⁻¹
        left_inv x := Subtype.ext (by change X.alg.action g⁻¹ (X.alg.action g x.val)=_; rw [← X.alg.action.mul_apply,inv_mul_cancel,X.alg.action.one_apply])
        right_inv x := Subtype.ext (by change X.alg.action g (X.alg.action g⁻¹ x.val)=_; rw [← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply])
        map_add' x y := Subtype.ext (map_add (X.alg.action g) x.val y.val)
        map_smul' r x := Subtype.ext (X.alg.action.map_smul g r x.val) }
      norm_map' x := X.alg.action.norm_apply g x.val }
  act_one x := Subtype.ext (X.alg.action.one_apply x.val)
  act_mul g h x := Subtype.ext (X.alg.action.mul_apply g h x.val)
  act_right g x b := Subtype.ext (map_mul (X.alg.action g) x.val b.val)
  act_inner g x y := Subtype.ext (by
    change star (X.alg.action g x.val)*X.alg.action g y.val = X.alg.action g (star x.val*y.val)
    rw [map_mul,IsometricAction.PreservesStar.map_star])

instance : P.equivModule.StronglyContinuous :=
  ⟨fun x => (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x.val).subtype_mk _⟩

instance : SeparableSpace V := by
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  infer_instance

def cornerCompression (x : B) : A := ⟨P.left (P.right x),by
  change P.left (P.left (P.right x)) = _ ∧ P.right (P.left (P.right x)) = _
  rw [P.left_idem,← P.left_right,P.right_idem]
  exact ⟨rfl,rfl⟩
⟩

theorem right_dense (x : V) : x ∈ closure (Set.range ((M).right.flip x)) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let : StarModule ℝ B := X.alg.starModule_real
  obtain ⟨y,hy⟩ := exists_near_mul_star (isCStar_real X.admissible.2.1) x.val (δ := ε^2) (by positivity)
  have hnorm : ‖x.val-x.val*star y‖ < ε := by
    have h1 : ‖x.val-x.val*star y‖ ^ 2 < ε ^ 2 := by nlinarith
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).mp h1
  let b := P.cornerCompression (star y)
  refine ⟨(M).right b x,⟨b,rfl⟩,?_⟩
  rw [dist_eq_norm]
  change ‖x.val-x.val*P.left (P.right (star y))‖ < ε
  rw [← P.balanced,(P.mem_moduleSub _).mp x.property,← P.right_mul,
    ← (P.mem_moduleSub _).mp x.property,← map_sub]
  rw [(P.mem_moduleSub _).mp x.property]
  exact (P.right_norm_le _).trans_lt hnorm

theorem module_countablyGenerated : (M).CountablyGenerated := by
  let x := denseSeq V
  let S := Submodule.span 𝕜 {z : V | ∃ n b, (M).right b (x n)=z}
  have hr (v : V) (b : A) : (M).right b v ∈ closure (S : Set V) :=
    map_mem_closure (f := (M).right b) ((M).right b).continuous (denseRange_denseSeq V v)
      (fun _ h => by rcases h with ⟨n,rfl⟩; exact Submodule.subset_span ⟨n,b,rfl⟩)
  refine ⟨x,fun v => ?_⟩
  exact closure_minimal (fun _ h => by rcases h with ⟨b,rfl⟩; exact hr v b)
    isClosed_closure (P.right_dense v)

def create : A →L[𝕜] V :=
  P.cornerAlgebra.toNonUnitalSubalgebra.toSubmodule.subtypeL.codRestrict P.moduleSub
    (fun a => (P.mem_moduleSub _).mpr a.property.2)

def annihilate : V →L[𝕜] A :=
  (P.left.comp P.moduleSub.subtypeL).codRestrict P.cornerAlgebra.toNonUnitalSubalgebra.toSubmodule (fun x => by
    change P.left (P.left x.val)=_ ∧ P.right (P.left x.val)=_
    rw [P.left_idem,← P.left_right,(P.mem_moduleSub _).mp x.property]
    exact ⟨rfl,rfl⟩)

def cornerData : CornerData P.cornerObject where
  E := P.equivModule
  countablyGenerated := P.module_countablyGenerated
  create := P.create
  annihilate := P.annihilate
  adjoint b x := Subtype.ext (by
    change star b.val*x.val = star b.val*P.left x.val
    rw [← P.balanced,← P.star_left,b.property.1])
  annihilate_create b := Subtype.ext b.property.1
  create_equivariant _ _ := rfl
  annihilate_equivariant g x := Subtype.ext (P.left_equivariant g x.val)

variable (hfull : Dense (Submodule.span 𝕜 (Set.range fun q : P.moduleSub × P.moduleSub => q.1.val * star q.2.val) : Set X.alg.carrier))

def leftOp (b : B) : V →L[𝕜] V :=
  ((ContinuousLinearMap.mul 𝕜 B b).comp P.moduleSub.subtypeL).codRestrict P.moduleSub
    (fun x => (P.mem_moduleSub _).mpr (by
      change P.right (b*x.val)=b*x.val
      rw [P.right_mul,(P.mem_moduleSub _).mp x.property]))

def leftCLM : B →L[𝕜] (V →L[𝕜] V) := by
  let L : B →ₗ[𝕜] (V →L[𝕜] V) :=
    { toFun := P.leftOp
      map_add' b c := ContinuousLinearMap.ext fun x => Subtype.ext (add_mul b c x.val)
      map_smul' r b := ContinuousLinearMap.ext fun x => Subtype.ext (smul_mul_assoc r b x.val) }
  refine L.mkContinuous 1 ?_
  intro b
  change ‖P.leftOp b‖ ≤ 1*‖b‖
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => norm_mul_le b x.val

def leftAdj (b : B) : (M).adjointable :=
  ⟨P.leftOp b,P.leftOp (star b),fun x y => Subtype.ext (by change star (b*x.val)*y.val = star x.val*(star b*y.val); rw [star_mul,mul_assoc])⟩

local instance : StarRing ↥((M).adjointable) := HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable (M)

def leftHom : B →⋆ₙₐ[𝕜] ↥((M).adjointable) where
  toFun := P.leftAdj
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (zero_mul _))
  map_add' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (add_mul b c x.val))
  map_smul' r b := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (smul_mul_assoc r b x.val))
  map_mul' b c := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (mul_assoc b c x.val))
  map_star' b := Subtype.ext (((M).isAdjoint_star (P.leftAdj b)).unique (by
    intro x y; apply Subtype.ext
    change star (b*x.val)*y.val = star x.val*(star b*y.val)
    rw [star_mul,mul_assoc])).symm

theorem rankOne_leftOp (x y : V) : (M).rankOne x y = P.leftOp (x.val*star y.val) :=
  ContinuousLinearMap.ext fun z => Subtype.ext (mul_assoc x.val (star y.val) z.val).symm

include hfull in
theorem left_compact (b : B) : (P.leftHom b).val ∈ (M).compactOperators := by
  let K := (M).compactOperators
  have hspan : Submodule.span 𝕜 (Set.range fun q : V × V => q.1.val*star q.2.val) ≤ K.comap P.leftCLM.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change P.leftOp (x.val*star y.val) ∈ K
    rw [← P.rankOne_leftOp]
    exact (M).rankOne_mem_compact _ _
  change P.leftCLM b ∈ K
  exact closure_minimal (fun z hz => hspan hz) ((M).isClosed_compactOperators.preimage P.leftCLM.continuous) (hfull b)

def toCompact : EquivHom X (compactObj (X:=P.cornerObject) P.equivModule) where
  toHom :=
    { toFun := fun b => ⟨P.leftHom b,P.left_compact hfull b⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' b c := Subtype.ext (map_add _ _ _)
      map_smul' r b := Subtype.ext (map_smul _ _ _)
      map_mul' b c := Subtype.ext (map_mul _ _ _)
      map_star' b := Subtype.ext (map_star _ _) }
  equivariant g b := by
    apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change X.alg.action g b*x.val = X.alg.action g (b*X.alg.action g⁻¹ x.val)
    rw [map_mul,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

include hfull in
theorem toCompact_injective : Function.Injective (P.toCompact hfull).toHom := by
  intro b c e
  have h : ∀ x : V, (b-c)*x.val = 0 := by
    intro x
    have hx := congrArg (fun T : compact (X:=P.cornerObject) P.equivModule => (T.val.val x).val) e
    change b*x.val=c*x.val at hx
    rw [sub_mul,hx,sub_self]
  let L := ContinuousLinearMap.mul 𝕜 B (b-c)
  have hspan : Submodule.span 𝕜 (Set.range fun q : V × V => q.1.val*star q.2.val) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change (b-c)*(x.val*star y.val)=0
    rw [← mul_assoc,h,zero_mul]
  have h0 : (b-c)*star (b-c)=0 := closure_minimal (fun z hz => hspan hz) L.isClosed_ker (hfull (star (b-c)))
  have hn : ‖b-c‖*‖b-c‖=0 := by rw [← CStarRing.norm_self_mul_star,h0,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn))

private theorem closed_range_of_injective_hom {Y Z : Obj.{u} 𝕜 G} (f : EquivHom Y Z)
    (hf : Function.Injective f.toHom) : IsClosed (Set.range f.toHom) :=
  (AddMonoidHomClass.isometry_of_norm f.toHom
    (norm_map_eq_of_injective Y.admissible.2.1 Z.admissible.2.1 f.toHom hf)).isClosedEmbedding.isClosed_range

set_option backward.isDefEq.respectTransparency true in
include hfull in
theorem toCompact_surjective : Function.Surjective (P.toCompact hfull).toHom := by
  let f : B →⋆ₙₐ[𝕜] compact (X:=P.cornerObject) P.equivModule := (P.toCompact hfull).toHom
  have hclosed : IsClosed (Set.range f) :=
    closed_range_of_injective_hom (P.toCompact hfull) (P.toCompact_injective hfull)
  have hspan : Submodule.span 𝕜 (Set.range fun q : V × V =>
      (⟨(M).adjointableRankOne q.1 q.2,(M).rankOne_mem_compact q.1 q.2⟩ : compact (X:=P.cornerObject) P.equivModule)) ≤ (f : B →ₗ[𝕜] compact (X:=P.cornerObject) P.equivModule).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨x.val*star y.val,Subtype.ext (Subtype.ext (P.rankOne_leftOp x y).symm)⟩
  intro T
  exact closure_minimal (fun z hz => hspan hz) hclosed (P.cornerData.compactRankOne_dense T)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

set_option backward.isDefEq.respectTransparency true in
include hfull in
theorem cornerInclusion_isIso : IsIso (ofHom P.cornerInclusion) := by
  let K := compactObj (X:=P.cornerObject) P.equivModule
  let f : EquivHom X K := P.toCompact hfull
  have hf : Function.Bijective f.toHom :=
    ⟨P.toCompact_injective hfull,P.toCompact_surjective hfull⟩
  let e := MeyerNest.KKCone.isoOfBijective f hf
  have hcomp : P.cornerInclusion.comp f = P.cornerData.corner := by
    apply EquivHom.ext
    intro a
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change a.val*x.val = a.val*P.left x.val
    rw [← P.balanced,a.property.2]
  have he : ofHom P.cornerInclusion ≫ e.hom = ofHom P.cornerData.corner :=
    (ofHom_comp P.cornerInclusion f).symm.trans (congrArg (fun g : EquivHom P.cornerObject K => ofHom g) hcomp)
  have hc : IsIso (ofHom P.cornerData.corner) := P.cornerData.corner_isIso
  have h : ofHom P.cornerInclusion = ofHom P.cornerData.corner ≫ e.inv := by
    calc
      _ = ofHom P.cornerInclusion ≫ 𝟙 X := (Category.comp_id _).symm
      _ = ofHom P.cornerInclusion ≫ (e.hom ≫ e.inv) :=
        congrArg (fun g : X ⟶ X => ofHom P.cornerInclusion ≫ g) e.hom_inv_id.symm
      _ = (ofHom P.cornerInclusion ≫ e.hom) ≫ e.inv :=
        (Category.assoc (ofHom P.cornerInclusion) e.hom e.inv).symm
      _ = _ := congrArg (fun g : P.cornerObject ⟶ K => g ≫ e.inv) he
  have hcompIso : IsIso (ofHom P.cornerData.corner ≫ e.inv) :=
    IsIso.comp_isIso' (f:=ofHom P.cornerData.corner) (h:=e.inv) hc e.isIso_inv
  exact h.symm ▸ hcompIso

end Bost.Criterion.Universal.CornerMultiplier
