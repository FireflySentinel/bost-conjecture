module

public import Bost.Almost.ScalarHilbertFredholm
public import Bost.KK.BottFixedOperator
public import Bost.Criterion.Universal.Morita
public import Bost.KK.ScalarIndex.Object

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Lafforgue

open Analytic KK KK.Group KK.ScalarIndex Criterion.Universal

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SeparableSpace H] [Group G] [TopologicalSpace G]

local instance scalarPhaseCStar : Fact (Bost.Statement.IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩

local notation "X" => trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ

namespace ScalarPhaseClass

variable (U : G → H ≃ₗᵢ[ℂ] H) (hU₁ : ∀ x, U 1 x = x) (hU₂ : ∀ g h x, U (g*h) x = U g (U h x))
  (hStrong : ∀ x : H, Continuous fun g => U g x)
  (hCount : (scalarFredholmModule (H:=H)).CountablyGenerated)
  (v : H) (hv : ‖v‖ = 1) (hvG : ∀ g, U g v = v)

abbrev kernelCorner : CornerData (X : Obj.{0} ℂ G) where
  E := scalarFredholmEquivariantModule U hU₁ hU₂
  strong := ⟨hStrong⟩
  separable := inferInstance
  countablyGenerated := hCount
  create := ContinuousLinearMap.toSpanSingleton ℂ v
  annihilate := innerSL ℂ v
  adjoint b x := inner_smul_left v x b
  annihilate_create b := by
    change ⟪v,b • v⟫_ℂ = b
    simp [inner_self_eq_norm_sq_to_K,hv]
  create_equivariant g b := by
    change U g (b • v) = b • v
    rw [map_smul,hvG]
  annihilate_equivariant g x := by
    change ⟪v,U g x⟫_ℂ = ⟪v,x⟫_ℂ
    simpa only [hvG g] using (U g).inner_map_map v x

local notation "D" => kernelCorner U hU₁ hU₂ hStrong hCount v hv hvG
local notation "M" => Analytic.EquivariantHilbertModule.hilbert (Criterion.Universal.CornerData.E D)
local notation "Eᶜ" => CornerData.complementModule D
local notation "N" => Analytic.EquivariantHilbertModule.hilbert Eᶜ
local notation "P" => CornerData.complementProjection D

variable (Γ F : H →L[ℂ] H)
  (hΓ : IsSelfAdjoint Γ) (hF : IsSelfAdjoint F) (hΓsq : Γ*Γ=1) (hodd : F*Γ= -(Γ*F))
  (hΓG : ∀ g, scalarFredholmTranslate U g Γ = Γ)
  (hFG : ∀ g, scalarFredholmTranslate U g F = F)
  (hΓv : Γ v = v) (hFv : F v = 0)
  (hFsq : F*F = 1-InnerProductSpace.rankOne ℂ v v)

private theorem commute_complement (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (h : T v = v ∨ T v = 0) : Commute (P).val T := by
  let V₀ := InnerProductSpace.rankOne ℂ v v
  have he : T * V₀ = V₀ ∨ T * V₀ = 0 := by
    rcases h with h | h
    · left
      apply ContinuousLinearMap.ext
      intro x
      change T (⟪v,x⟫_ℂ • v) = ⟪v,x⟫_ℂ • v
      rw [map_smul,h]
    · right
      apply ContinuousLinearMap.ext
      intro x
      change T (⟪v,x⟫_ℂ • v) = 0
      rw [map_smul,h,smul_zero]
  have hs : star V₀ = V₀ := by
    change (ContinuousLinearMap.adjoint _) = _
    rw [InnerProductSpace.adjoint_rankOne]
  have hC : Commute V₀ T := by
    rcases he with h | h
    · have ho := congrArg star h
      rw [star_mul,hs,hT.star_eq] at ho
      exact ho.trans h.symm
    · have ho := congrArg star h
      rw [star_mul,hs,hT.star_eq,star_zero] at ho
      exact ho.trans h.symm
  have hp : (P).val = 1-V₀ := ContinuousLinearMap.ext fun x => rfl
  rw [hp]
  exact (Commute.one_left T).sub_left hC

private def restrictOperator (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (h : Commute (P).val T) : (N).adjointable :=
  (M).restrictFixedAdj P (scalarAdjointableOperator T) h (by
    change Commute (P).val ((M).adjointVal (scalarAdjointableOperator T))
    rw [scalarAdjointableOperator_star, hT.star_eq]
    exact h)

private theorem restrictOperator_star (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (h : Commute (P).val T) : star (restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG T hT h) =
      restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG T hT h := by
  apply Subtype.ext
  apply ((N).isAdjoint_star _).unique
  intro x y
  change ⟪T x.val,y.val⟫_ℂ = ⟪x.val,T y.val⟫_ℂ
  exact hT.isSymmetric x.val y.val

local notation "Γ₁" => restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG Γ hΓ
  (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG Γ hΓ (Or.inl hΓv))
local notation "F₁" => restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG F hF
  (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG F hF (Or.inr hFv))

private def complementRepresentation : ℂ →ₙₐ[ℂ] ((N).V →L[ℂ] (N).V) :=
  (Algebra.ofId ℂ ((N).V →L[ℂ] (N).V)).toNonUnitalAlgHom

private theorem complementRepresentation_apply (a : ℂ) (x : (N).V) :
    (complementRepresentation U hU₁ hU₂ hStrong hCount v hv hvG a x).val = a • x.val := rfl

local notation "ρ" => complementRepresentation U hU₁ hU₂ hStrong hCount v hv hvG

private theorem complement_translate (T : H →L[ℂ] H) (hT : IsSelfAdjoint T)
    (h : Commute (P).val T) (hg : ∀ g, scalarFredholmTranslate U g T = T) (g : G) :
    (Eᶜ).translate g (restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG T hT h) =
      restrictOperator U hU₁ hU₂ hStrong hCount v hv hvG T hT h := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (hg g) x.val

include hFsq in
private theorem complement_square : F₁*F₁ = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  change F (F x.val) = x.val
  exact (DFunLike.congr_fun hFsq x.val).trans (((M).mem_fixedSubmodule P _).mp x.property)

private def phaseComplementCycle : (X : Obj.{0} ℂ G).Cycle X where
  E := Eᶜ
  countablyGenerated := (M).fixedModule_countablyGenerated P ((D).complementProjection_square) hCount
  grading := Γ₁
  grading_star := restrictOperator_star ..
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun hΓsq x.val))
  grading_equivariant := complement_translate U hU₁ hU₂ hStrong hCount v hv hvG Γ hΓ (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG Γ hΓ (Or.inl hΓv)) hΓG
  representation := ρ
  representation_star a x y := by
    change ⟪a • x.val,y.val⟫_ℂ = ⟪x.val,star a • y.val⟫_ℂ
    rw [inner_smul_left,inner_smul_right]
    rfl
  representation_bound a := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
    intro x
    change ‖a • x.val‖ ≤ ‖a‖*‖x.val‖
    exact norm_smul_le a x.val
  representation_even a := ContinuousLinearMap.ext fun x => Subtype.ext (Γ.map_smul a x.val)
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change U g (a • U g⁻¹ x.val) = a • x.val
    rw [map_smul,← hU₂,mul_inv_cancel,hU₁]
  operator := F₁
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun x => Subtype.ext (by
    have h := congrArg Neg.neg hodd
    rw [neg_neg] at h
    exact (DFunLike.congr_fun h x.val).symm))
  compact_commutator a := by
    have h : (F₁).val*ρ a = ρ a*(F₁).val := ContinuousLinearMap.ext fun x => Subtype.ext (F.map_smul a x.val)
    rw [h,sub_self]
    exact Submodule.zero_mem _
  compact_square a := by
    rw [show (F₁).val*(F₁).val = 1 from congrArg Subtype.val (complement_square U hU₁ hU₂ hStrong hCount v hv hvG F hF hFv hFsq),sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_adjoint a := by
    rw [restrictOperator_star,sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by
    have h : (Eᶜ).translateMap g (F₁).val = (F₁).val := congrArg Subtype.val
      (complement_translate U hU₁ hU₂ hStrong hCount v hv hvG F hF (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG F hF (Or.inr hFv)) hFG g)
    rw [h,sub_self,zero_mul]
    exact Submodule.zero_mem _
  continuous_domain := ⟨fun _ => continuous_const⟩
  continuous_codomain := ⟨fun _ => continuous_const⟩
  continuous_module := by
    let := (D).strong
    change (Eᶜ).StronglyContinuous
    infer_instance
  continuous_equivariance_defect a := by
    convert (continuous_const : Continuous fun _ : G => (0 : (N).V →L[ℂ] (N).V)) using 1
    ext g
    have h : (Eᶜ).translateMap g (F₁).val = (F₁).val := congrArg Subtype.val
      (complement_translate U hU₁ hU₂ hStrong hCount v hv hvG F hF (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG F hF (Or.inr hFv)) hFG g)
    rw [h,sub_self,zero_mul]

local notation "c₁" => phaseComplementCycle U hU₁ hU₂ hStrong hCount v hv hvG Γ F hΓ hF hΓsq hodd hΓG hFG hΓv hFv hFsq

private theorem phaseComplement_degenerate : (c₁).toKasparovCycle.Degenerate := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (F.map_smul a x.val)
  · intro a
    change ((F₁).val*(F₁).val-1)*ρ a = 0
    rw [show (F₁).val*(F₁).val = 1 from congrArg Subtype.val (complement_square U hU₁ hU₂ hStrong hCount v hv hvG F hF hFv hFsq),sub_self,zero_mul]
  · intro a
    change ((F₁).val-(star F₁).val)*ρ a = 0
    rw [restrictOperator_star,sub_self,zero_mul]
  · intro g a
    change ((Eᶜ).translateMap g (F₁).val-(F₁).val)*ρ a = 0
    have h : (Eᶜ).translateMap g (F₁).val = (F₁).val := congrArg Subtype.val
      (complement_translate U hU₁ hU₂ hStrong hCount v hv hvG F hF (commute_complement U hU₁ hU₂ hStrong hCount v hv hvG F hF (Or.inr hFv)) hFG g)
    rw [h,sub_self,zero_mul]

include hFsq in
omit [CompleteSpace H] [SeparableSpace H] in
theorem compactDefect : IsCompactOperator (F*F-1 : H →L[ℂ] H) := by
  rw [hFsq,show (1-InnerProductSpace.rankOne ℂ v v)-1 = -InnerProductSpace.rankOne ℂ v v by abel,
    InnerProductSpace.rankOne_def']
  exact ((isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ v)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ v)).neg

def kernelPhaseCycle : (X : Obj.{0} ℂ G).Cycle X :=
  continuousScalarFredholmCycle U hU₁ hU₂ Γ F hΓ hF hΓsq hodd hΓG (compactDefect v F hFsq)
    (fun g => by rw [hFG,sub_self]; exact isCompactOperator_zero)
    (by simpa only [hFG] using (continuous_const : Continuous fun _ : G => F)) hStrong hCount

local notation "c" => kernelPhaseCycle U hU₁ hU₂ hStrong hCount v Γ F hΓ hF hΓsq hodd hΓG hFG hFsq
local notation "W" => sumModule (selfHilbertModule (𝕜:=ℂ) (B:=ℂ)) N

private def phaseDecomposition :
    CycleEquiv (sumCycleC (selfCycle (EquivHom.id X)) c₁).toKasparovCycle (c).toKasparovCycle where
  map := (D).decompositionEquiv
  inner := (D).decomposition_inner
  right x b := by
    change (W).V at x
    change ((x.1*b) • v) + b • x.2.val = b • (x.1 • v + x.2.val)
    rw [smul_add,smul_smul,mul_comm b x.1]
  action g x := by
    change (W).V at x
    change x.1 • v + U g x.2.val = U g (x.1 • v + x.2.val)
    rw [map_add,map_smul,hvG]
  grading x := by
    change (W).V at x
    change x.1 • v + Γ x.2.val = Γ (x.1 • v + x.2.val)
    rw [map_add,map_smul,hΓv]
  representation a x := by
    change (W).V at x
    change (a*x.1) • v + a • x.2.val = a • (x.1 • v + x.2.val)
    rw [smul_add,smul_smul]
  operator x := by
    change (W).V at x
    change (0:ℂ) • v + F x.2.val = F (x.1 • v + x.2.val)
    rw [map_add,map_smul,hFv,smul_zero,zero_smul]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

include hv hvG hΓv hFv in
theorem kernelPhaseCycle_class : cls c = 𝟙 X := by
  have hz : cls c₁ = 0 := Quotient.sound (Relation.EqvGen.rel _ _
    ⟨degenerateHomotopy _ (phaseComplement_degenerate U hU₁ hU₂ hStrong hCount v hv hvG Γ F hΓ hF hΓsq hodd hΓG hFG hΓv hFv hFsq)⟩)
  have he : cls (sumCycleC (selfCycle (EquivHom.id X)) c₁) = cls c :=
    (phaseDecomposition U hU₁ hU₂ hStrong hCount v hv hvG Γ F hΓ hF hΓsq hodd hΓG hFG hΓv hFv hFsq).mk_eq
  rw [← he,← cls_add_cls,hz,add_zero,← ofHom_eq_cls_selfCycle,ofHom_id]

end ScalarPhaseClass

end Bost.Lafforgue
