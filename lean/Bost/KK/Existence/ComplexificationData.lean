module

public import Bost.KK.Existence.RealProductAssembly

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Statement RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {G C C' : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ : IsometricAction 𝕜 G C} {γ' : IsometricAction ℂ G C'}
  (E : EquivariantHilbertModule γ) (E' : EquivariantHilbertModule γ')

local notation "M" => E.hilbert
local notation "M'" => E'.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "D'" => HilbertModule.adjointable (M')
local instance cfDataReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cfDataRing : Ring D := HilbertModule.adjointableRing (M)
local instance cfDataStarSymbol : Star D := (inferInstance : StarRing D).toStarMul.toInvolutiveStar.toStar
local instance cfDataTopology : TopologicalSpace D := instTopologicalSpaceSubtype
local instance cfDataAlgebra : Algebra ℝ D := (cfDataReal E).toAlgebra
local instance cfDataDStar : CStarAlgebra D' := HilbertModule.complexAdjointable (M')
local instance cfDataComplexReal : NormedAlgebra ℝ D' :=
  @NormedAlgebra.restrictScalars ℝ ℂ D' _ _ _ _ (HilbertModule.complexAdjointable (M')).toNormedAlgebra
local instance cfDataComplexRing : Ring D' := (cfDataDStar E').toNormedRing.toRing
local instance cfDataComplexNonUnitalRing : NonUnitalRing D' := @Ring.toNonUnitalRing _ (cfDataComplexRing E')
local instance cfDataComplexStarRing : StarRing D' := (cfDataDStar E').toStarRing
local instance cfDataComplexStarSymbol : Star D' := (cfDataComplexStarRing E').toStarMul.toInvolutiveStar.toStar
local instance cfDataComplexTopology : TopologicalSpace D' := instTopologicalSpaceSubtype
local instance cfDataComplexAlgebra : Algebra ℝ D' := (cfDataComplexReal E').toAlgebra
local instance cfDataComplexModule : Module ℝ D' := Algebra.toModule
local instance cfDataComplexSMulComm : SMulCommClass ℝ D' D' := Algebra.to_smulCommClass
local instance cfDataComplexTower : IsScalarTower ℝ D' D' := IsScalarTower.right
local instance cfDataComplexTopologicalRing : IsTopologicalRing D' := inferInstance
local instance cfDataComplexContinuousStar : ContinuousStar D' := inferInstance
local instance cfDataOrder : PartialOrder D' := CStarAlgebra.spectralOrder _
local instance cfDataStarOrder : StarOrderedRing D' := CStarAlgebra.spectralOrderedRing _

local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (HilbertModule.compactClosedStarIdeal (M'))


structure ComplexificationData where
  toComplex : D →⋆ₐ[ℝ] D'
  toReal : D' → D
  continuous_complex : Continuous toComplex
  continuous_real : Continuous toReal
  complex_translate (g : G) (x : D) : toComplex (E.translate g x)=E'.translate g (toComplex x)
  real_translate (g : G) (x : D') : toReal (E'.translate g x)=E.translate g (toReal x)
  complex_compact (x : D) : x.val ∈ (M).compactOperators → (toComplex x).val ∈ (M').compactOperators
  real_compact (x : D') : x.val ∈ (M').compactOperators → (toReal x).val ∈ (M).compactOperators
  real_complex (x : D) : toReal (toComplex x)=x
  real_one : toReal 1=1
  real_add (x y : D') : toReal (x+y)=toReal x+toReal y
  real_sub (x y : D') : toReal (x-y)=toReal x-toReal y
  real_mul_right (x : D') (y : D) : toReal (x*toComplex y)=toReal x*y
  real_mul_left (x : D) (y : D') : toReal (toComplex x*y)=x*toReal y
  real_pos (x : D') : 0 ≤ x → IsPos (toReal x)
  complex_pos (x : D) : IsPos x → 0 ≤ toComplex x
  real_sqrt (x : D) : IsPos x → IsPos (1-x) → ∃ y : D, IsPos y ∧ y*y=x

namespace ComplexificationData

variable {E E'} (H : ComplexificationData E E')

omit [PartialOrder C'] [StarOrderedRing C'] in
theorem complex_injective : Function.Injective H.toComplex := fun a b h => by
  have he := congrArg H.toReal h
  rwa [H.real_complex,H.real_complex] at he

omit [PartialOrder C'] [StarOrderedRing C'] in
theorem quotient_eq_zero (x : D) : q (H.toComplex x)=0 ↔ x.val ∈ (M).compactOperators := by
  rw [(HilbertModule.compactClosedStarIdeal (M')).quotientStarHom_eq_zero]
  change H.toComplex x ∈ (M').compactIdeal ↔ x.val ∈ (M).compactOperators
  rw [(M').mem_compactIdeal]
  refine ⟨fun h => ?_,H.complex_compact x⟩
  have hh := H.real_compact _ h
  rwa [H.real_complex] at hh

omit [PartialOrder C'] [StarOrderedRing C'] in
theorem complex_evenPart (Γ x : D) :
    H.toComplex (realEvenPart M Γ x)=gradingEvenPart (H.toComplex Γ) (H.toComplex x) := by
  unfold realEvenPart gradingEvenPart
  rw [map_smul,map_add,map_mul,map_mul]

omit [PartialOrder C'] [StarOrderedRing C'] in
theorem exists_product {τ : G → D' → D'} {Γ P Q : D} {A : Type*} {π : A → D} {K : Set D'}
    (w : GradedCalkinProductPartition τ q (H.toComplex Γ) (H.toComplex P) (H.toComplex Q)
      (fun a => H.toComplex (π a)) K)
    (m n : D) (hm : IsPos m) (hn : IsPos n) (hmn : m+n=1)
    (hmC : H.toComplex m=w.m) (hnC : H.toComplex n=w.n) :
    ∃ F : D, H.toComplex F=w.operator := by
  have hm₁ : IsPos (1-m) := by rw [← hmn,add_comm,add_sub_cancel_right]; exact hn
  have hn₁ : IsPos (1-n) := by rw [← hmn,add_sub_cancel_right]; exact hm
  obtain ⟨u,hu,huu⟩ := H.real_sqrt m hm hm₁
  have huC : H.toComplex u=CFC.sqrt (H.toComplex m) := by
    symm
    apply CFC.sqrt_unique _ (H.complex_pos u hu)
    rw [← map_mul,huu]
  obtain ⟨v,hv,hvv⟩ := H.real_sqrt n hn hn₁
  have hvC : H.toComplex v=CFC.sqrt (H.toComplex n) := by
    symm
    apply CFC.sqrt_unique _ (H.complex_pos v hv)
    rw [← map_mul,hvv]
  let F : D := (1/2 : ℝ) • (u*P+v*Q+star (u*P+v*Q))
  refine ⟨F,?_⟩
  have hRaw : H.toComplex (u*P+v*Q)=w.rawOperator := by
    rw [map_add,map_mul,map_mul,huC,hvC,hmC,hnC]
    rfl
  change H.toComplex ((1/2 : ℝ) • (u*P+v*Q+star (u*P+v*Q))) = _
  rw [map_smul,map_add,map_star,hRaw]
  rfl

end ComplexificationData

end Bost.KK.Existence
