module

public import Bost.Amenable.HigsonKasparovStageEquivariance

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation TensorHilbert FockSpace ContinuousField

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] {G : Type*} [Group G] {h : CompactWeight H}
  {A : AffineData H G}

def normalUnitary (A : AffineData H G) (g : G) (P : FiniteAffineStage H) (a : Ioi (0:ℝ)) :
    Fock (RealVec (finiteAffineDim H P)) ≃ₗᵢ[ℂ]
      Fock (RealVec (finiteAffineDim H (finiteAffineMove A g P))) :=
  (secondQuantizationEquiv (chartIsometry A g P)).trans
    (translation ((Real.sqrt a.val)⁻¹ • chartShift A g P))

def stageMoveUnitary (A : AffineData H G) (g : G) (P : FiniteAffineStage H) (a : Ioi (0:ℝ)) :
    TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) ≃ₗᵢ[ℂ]
      TensorFock (finiteAffineMove A g P).val.directionᗮ
        (RealVec (finiteAffineDim H (finiteAffineMove A g P))) :=
  tensorCongr (secondQuantizationEquiv (normalIsometry A g P)) (normalUnitary A g P a)

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem normalUnitary_parity (g : G) (P : FiniteAffineStage H) (a : Ioi (0:ℝ))
    (ξ : Fock (RealVec (finiteAffineDim H P))) :
    normalUnitary A g P a (parity _ ξ)=parity _ (normalUnitary A g P a ξ) := by
  change translation _ (secondQuantizationEquiv (chartIsometry A g P) (parity _ ξ))=
    parity _ (translation _ (secondQuantizationEquiv (chartIsometry A g P) ξ))
  rw [parity_secondQuantization,translation_parity]

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem affineAction_stageUnitary (g : G) (P : FiniteAffineStage H) (a : Ioi (0:ℝ))
    (z : TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P))) :
    affineAction (A.linear g) ((Real.sqrt a.val)⁻¹ • A.cocycle g) (stageUnitary P a z)=
      stageUnitary (finiteAffineMove A g P) a (stageMoveUnitary A g P a z) := by
  let Q := finiteAffineMove A g P
  let c : ℝ := (Real.sqrt a.val)⁻¹
  let S := (stageSplitting P).symm
  let S' := (stageSplitting Q).symm
  let V := sumEquiv (normalIsometry A g P) (chartIsometry A g P)
  let w := split.symm (twist P.val.directionᗮ (RealVec (finiteAffineDim H P)) z)
  have hsum (q : WithLp 2 (P.val.directionᗮ × RealVec (finiteAffineDim H P))) :
      A.linear g (S q)=S' (V q) := by
    have hq : q=WithLp.toLp 2 (q.fst,q.snd) := rfl
    have hV : V q=WithLp.toLp 2 (normalIsometry A g P q.fst,chartIsometry A g P q.snd) := rfl
    rw [hV]
    change A.linear g ((stageSplitting P).symm q)=
      (stageSplitting Q).symm (WithLp.toLp 2 (normalIsometry A g P q.fst,
        chartIsometry A g P q.snd))
    conv_lhs => rw [hq]
    rw [stageSplitting_symm,stageSplitting_symm,map_add,chartIsometry_coe]
    rfl
  have hΓ (ξ : Fock (WithLp 2 (P.val.directionᗮ × RealVec (finiteAffineDim H P)))) :
      secondQuantizationEquiv (A.linear g) (secondQuantizationEquiv S ξ)=
        secondQuantizationEquiv S' (secondQuantizationEquiv V ξ) := by
    change secondQuantization (A.linear g).toLinearIsometry
        (secondQuantization S.toLinearIsometry ξ)=
      secondQuantization S'.toLinearIsometry (secondQuantization V.toLinearIsometry ξ)
    rw [secondQuantization_comp,secondQuantization_comp]
    exact congrArg (fun U => secondQuantization U ξ) (LinearIsometry.ext hsum)
  have hshift : c • A.linear g (finiteAffineOrigin H P : H)+c • A.cocycle g=
      c • (finiteAffineOrigin H Q : H)+S' (WithLp.toLp 2 (0,c • chartShift A g P)) := by
    change _=c • (finiteAffineOrigin H Q : H)+(stageSplitting Q).symm
      (WithLp.toLp 2 (0,c • chartShift A g P))
    rw [stageSplitting_symm,ZeroMemClass.coe_zero,zero_add,map_smul,Submodule.coe_smul,← smul_add,
      ← smul_add,add_comm (finiteAffineOrigin H Q : H),chartShift_origin]
  have hw : translation (WithLp.toLp 2 (0,c • chartShift A g P)) (secondQuantizationEquiv V w)=
      split.symm (twist Q.val.directionᗮ (RealVec (finiteAffineDim H Q))
        (stageMoveUnitary A g P a z)) := by
    refine split.injective ?_
    rw [split.apply_symm_apply,split_translation,split_secondQuantizationEquiv,
      split.apply_symm_apply,stageMoveUnitary,
      twist_tensorCongr (normalIsometry A g P) (normalUnitary A g P a)
        (normalUnitary_parity g P a)]
    have h₁ (y : TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P))) :
        tensorOp (translation (0 : Q.val.directionᗮ)).toLinearIsometry.toContinuousLinearMap
          (translation (c • chartShift A g P)).toLinearIsometry.toContinuousLinearMap
          (tensorCongr (secondQuantizationEquiv (normalIsometry A g P))
            (secondQuantizationEquiv (chartIsometry A g P)) y)=
        tensorCongr (secondQuantizationEquiv (normalIsometry A g P)) (normalUnitary A g P a) y := by
      have h₂ : (tensorOp (translation (0 : Q.val.directionᗮ)).toLinearIsometry.toContinuousLinearMap
            (translation (c • chartShift A g P)).toLinearIsometry.toContinuousLinearMap).comp
            (tensorCongr (secondQuantizationEquiv (normalIsometry A g P))
              (secondQuantizationEquiv (chartIsometry A g P))
              ).toLinearIsometry.toContinuousLinearMap=
          (tensorCongr (secondQuantizationEquiv (normalIsometry A g P))
            (normalUnitary A g P a)).toLinearIsometry.toContinuousLinearMap := by
        refine ext_pure fun x y => ?_
        change tensorOp (translation (0 : Q.val.directionᗮ)).toLinearIsometry.toContinuousLinearMap
          (translation (c • chartShift A g P)).toLinearIsometry.toContinuousLinearMap
          (tensorCongr _ _ (TensorHilbert.pure x y))=tensorCongr _ _ (TensorHilbert.pure x y)
        rw [tensorCongr_pure,tensorOp_pure,tensorCongr_pure]
        change TensorHilbert.pure (translationIsometry (0 : Q.val.directionᗮ)
          (secondQuantizationEquiv (normalIsometry A g P) x)) _=_
        rw [translationIsometry_zero]
        rfl
      exact congrArg (fun T : TensorFock P.val.directionᗮ (RealVec (finiteAffineDim H P)) →L[ℂ]
        TensorFock Q.val.directionᗮ (RealVec (finiteAffineDim H Q)) => T y) h₂
    exact h₁ _
  change translation (c • A.cocycle g) (secondQuantizationEquiv (A.linear g)
      (translation (c • (finiteAffineOrigin H P : H)) (secondQuantizationEquiv S w)))=
    translation (c • (finiteAffineOrigin H Q : H)) (secondQuantizationEquiv S'
      (split.symm (twist Q.val.directionᗮ (RealVec (finiteAffineDim H Q))
        (stageMoveUnitary A g P a z))))
  rw [← hw,secondQuantizationEquiv_translation,hΓ,map_smul,secondQuantizationEquiv_translation]
  change translationIsometry (c • A.cocycle g) (translationIsometry
      (c • A.linear g (finiteAffineOrigin H P : H)) _)=
    translationIsometry (c • (finiteAffineOrigin H Q : H)) (translationIsometry
      (S' (WithLp.toLp 2 (0,c • chartShift A g P))) _)
  rw [translationIsometry_comp,translationIsometry_comp,hshift,add_comm]

variable (h) in
def movedNormalDomain (A : AffineData H G) (g : G) (P : FiniteAffineStage H) :
    Submodule ℝ (finiteAffineMove A g P).val.directionᗮ :=
  (h.compress (finiteAffineMove A g P).val.direction).domain

omit [TopologicalSpace.SeparableSpace H] in
theorem normalIsometry_symm_mem (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (x : (finiteAffineMove A g P).val.directionᗮ) (hx : x ∈ movedNormalDomain h A g P) :
    (normalIsometry A g P).symm x ∈ (h.compress P.val.direction).domain := by
  rw [h.mem_compress_domain]
  exact hA.symm_mem g ((h.mem_compress_domain _ x).mp hx)

omit [TopologicalSpace.SeparableSpace H] in
theorem normalIsometry_mem (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (x : P.val.directionᗮ) (hx : x ∈ (h.compress P.val.direction).domain) :
    normalIsometry A g P x ∈ movedNormalDomain h A g P := by
  rw [movedNormalDomain,h.mem_compress_domain]
  exact hA.linear_mem g _ ((h.mem_compress_domain _ x).mp hx)

def movedOperator (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) :
    movedNormalDomain h A g P →ₗ[ℝ] (finiteAffineMove A g P).val.directionᗮ :=
  ((normalIsometry A g P).toLinearEquiv : P.val.directionᗮ →ₗ[ℝ]
      (finiteAffineMove A g P).val.directionᗮ) ∘ₗ (h.compress P.val.direction).weight ∘ₗ
    ((normalIsometry A g P).symm.toLinearEquiv : (finiteAffineMove A g P).val.directionᗮ →ₗ[ℝ]
      P.val.directionᗮ).restrict (normalIsometry_symm_mem hA g P)

def movedWeight (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) :
    Diagonalization (movedNormalDomain h A g P) (movedOperator hA g P)
      (h.compress P.val.direction).Index where
  basis := ⟨(normalIsometry A g P).symm.trans (normalWeight h P).basis.repr⟩
  weight := (normalWeight h P).weight
  mem i := by
    classical
    rw [← HilbertBasis.repr_symm_single]
    change normalIsometry A g P ((normalWeight h P).basis.repr.symm (lp.single 2 i 1)) ∈ _
    rw [HilbertBasis.repr_symm_single]
    exact normalIsometry_mem hA g P _ ((normalWeight h P).mem i)
  eigen i := by
    classical
    have hb : (⟨(normalIsometry A g P).symm.trans (normalWeight h P).basis.repr⟩ :
        HilbertBasis (h.compress P.val.direction).Index ℝ
          (finiteAffineMove A g P).val.directionᗮ) i=
        normalIsometry A g P ((normalWeight h P).basis i) := by
      rw [← HilbertBasis.repr_symm_single]
      change normalIsometry A g P ((normalWeight h P).basis.repr.symm (lp.single 2 i 1))=_
      rw [HilbertBasis.repr_symm_single]
    have hx : ∀ hm,((normalIsometry A g P).symm.toLinearEquiv :
          (finiteAffineMove A g P).val.directionᗮ →ₗ[ℝ] P.val.directionᗮ).restrict
          (normalIsometry_symm_mem hA g P) ⟨(⟨(normalIsometry A g P).symm.trans
            (normalWeight h P).basis.repr⟩ : HilbertBasis (h.compress P.val.direction).Index ℝ
              (finiteAffineMove A g P).val.directionᗮ) i,hm⟩=
        ⟨(normalWeight h P).basis i,(normalWeight h P).mem i⟩ := by
      intro hm
      refine Subtype.ext ?_
      change (normalIsometry A g P).symm ((⟨(normalIsometry A g P).symm.trans
        (normalWeight h P).basis.repr⟩ : HilbertBasis (h.compress P.val.direction).Index ℝ
          (finiteAffineMove A g P).val.directionᗮ) i)=(normalWeight h P).basis i
      exact (congrArg (normalIsometry A g P).symm hb).trans
        ((normalIsometry A g P).symm_apply_apply _)
    change normalIsometry A g P ((h.compress P.val.direction).weight
      (((normalIsometry A g P).symm.toLinearEquiv : (finiteAffineMove A g P).val.directionᗮ →ₗ[ℝ]
        P.val.directionᗮ).restrict (normalIsometry_symm_mem hA g P) ⟨_,_⟩))=_
    rw [hx]
    have he : (h.compress P.val.direction).weight
        ⟨(normalWeight h P).basis i,(normalWeight h P).mem i⟩=
        (normalWeight h P).weight i • (normalWeight h P).basis i := (normalWeight h P).eigen i
    rw [he,map_smul,hb]
  symmetric x y := by
    change ⟪normalIsometry A g P ((h.compress P.val.direction).weight
        ⟨(normalIsometry A g P).symm x.val,normalIsometry_symm_mem hA g P _ x.property⟩),
        y.val⟫_ℝ=
      ⟪x.val,normalIsometry A g P ((h.compress P.val.direction).weight
        ⟨(normalIsometry A g P).symm y.val,normalIsometry_symm_mem hA g P _ y.property⟩)⟫_ℝ
    have h₁ (a : P.val.directionᗮ) (b : (finiteAffineMove A g P).val.directionᗮ) :
        ⟪normalIsometry A g P a,b⟫_ℝ=⟪a,(normalIsometry A g P).symm b⟫_ℝ := by
      conv_lhs => rw [← (normalIsometry A g P).apply_symm_apply b]
      exact (normalIsometry A g P).inner_map_map _ _
    rw [h₁,← real_inner_comm x.val,h₁]
    exact ((h.compress P.val.direction).weight_symmetric
      ⟨_,normalIsometry_symm_mem hA g P _ x.property⟩
      ⟨_,normalIsometry_symm_mem hA g P _ y.property⟩).trans (real_inner_comm _ _)

omit [TopologicalSpace.SeparableSpace H] in
theorem movedWeight_basis (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H)
    (i : (h.compress P.val.direction).Index) :
    (movedWeight hA g P).basis i=normalIsometry A g P ((normalWeight h P).basis i) := by
  classical
  rw [← HilbertBasis.repr_symm_single]
  change normalIsometry A g P ((normalWeight h P).basis.repr.symm (lp.single 2 i 1))=_
  rw [HilbertBasis.repr_symm_single]

omit [TopologicalSpace.SeparableSpace H] in
theorem movedWeight_perturbation (hA : h.Adapted A) (g : G) (P : FiniteAffineStage H) :
    ∃ t : (finiteAffineMove A g P).val.directionᗮ →L[ℝ] (finiteAffineMove A g P).val.directionᗮ,
      IsSelfAdjoint t ∧ ∀ x : movedNormalDomain h A g P,
        (h.compress (finiteAffineMove A g P).val.direction).weight x=movedOperator hA g P x+t x := by
  let Q := finiteAffineMove A g P
  obtain ⟨T,hT,hb⟩ := hA.bounded g
  let p := Q.val.directionᗮ.orthogonalProjectionOnto
  let t : Q.val.directionᗮ →L[ℝ] Q.val.directionᗮ :=
    -(p.comp (T.comp Q.val.directionᗮ.subtypeL))
  have ht (u v : Q.val.directionᗮ) : ⟪t u,v⟫_ℝ=⟪u,t v⟫_ℝ := by
    change ⟪-(p (T u)),v⟫_ℝ=⟪u,-(p (T v))⟫_ℝ
    rw [inner_neg_left,inner_neg_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    exact congrArg Neg.neg (hT.isSymmetric (u:H) (v:H))
  refine ⟨t,(isSelfAdjoint_iff' (A:=t)).mpr (ContinuousLinearMap.ext fun u => ?_),fun x => ?_⟩
  · refine ext_inner_right ℝ fun v => ?_
    rw [adjoint_inner_left,ht]
  have hx : (x.val:H) ∈ h.domain := (h.mem_compress_domain _ x.val).mp x.property
  have hx' := hA.symm_mem g hx
  let y : P.val.directionᗮ := (normalIsometry A g P).symm x.val
  have hy : y ∈ (h.compress P.val.direction).domain :=
    normalIsometry_symm_mem hA g P x.val x.property
  refine Subtype.ext ?_
  change ((h.compress Q.val.direction).weight ⟨x.val,x.property⟩ : H)=
    A.linear g ((h.compress P.val.direction).weight ⟨y,hy⟩ : H)+-(p (T x.val) : H)
  rw [h.compress_weight Q.val.direction ⟨x.val,x.property⟩ hx,
    h.compress_weight P.val.direction ⟨y,hy⟩ hx']
  have hp (v : H) : (p v : H)=v-Q.val.direction.starProjection v := by
    change Q.val.directionᗮ.starProjection v=_
    exact eq_sub_of_add_eq' (Q.val.direction.starProjection_add_starProjection_orthogonal v)
  have hm (v : H) : A.linear g (P.val.direction.starProjection v)=
      Q.val.direction.starProjection (A.linear g v) := by
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · rw [finiteAffineMove_direction]
      exact Submodule.mem_map_of_mem (P.val.direction.starProjection_apply_mem v)
    · rw [← map_sub]
      exact (mem_orthogonal_move g P _).mp (P.val.direction.sub_starProjection_mem_orthogonal v)
  have h₁ := hb x.val hx hx'
  change A.linear g (h.weight ⟨(y:H),hx'⟩)=h.weight ⟨x.val,hx⟩+T x.val at h₁
  change h.weight ⟨x.val,hx⟩-Q.val.direction.starProjection (h.weight ⟨x.val,hx⟩)=
    A.linear g (h.weight ⟨(y:H),hx'⟩-P.val.direction.starProjection (h.weight ⟨(y:H),hx'⟩))+
      -(p (T x.val) : H)
  rw [map_sub,hm,h₁,hp,map_add]
  abel

end Bost.Amenable.HigsonKasparov
