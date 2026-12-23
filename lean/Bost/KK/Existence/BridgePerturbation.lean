module

public import Bost.KK.Existence.RealProductAssembly
public import Bost.KK.Existence.BridgeAlgebra
public import Bost.KK.Uniqueness.SelfAdjoint

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G A C : Type*} [Group G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {γ : IsometricAction 𝕜 G C}


local instance bridgeRealC : NormedSpace ℝ C := NormedSpace.restrictScalars ℝ 𝕜 _
local instance bridgeRealCTower : IsScalarTower ℝ 𝕜 C := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance bridgeRealCStar : StarModule ℝ C := starModule_real (𝕜 := 𝕜)
local instance bridgeRealCScalarTower : IsScalarTower ℝ C C := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance bridgeRealCComm : SMulCommClass ℝ C C := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance bridgeRealCIsCStar : Fact (IsCStar ℝ C) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 C)⟩
local instance bridgeComplexCOrder : PartialOrder (Cx C) := CStarAlgebra.spectralOrder _
local instance bridgeComplexCStarOrder : StarOrderedRing (Cx C) := CStarAlgebra.spectralOrderedRing _

section HilbertModule

variable (H : HilbertModule 𝕜 C)

local notation "M₀" => H
local notation "D" => H.adjointable
local notation "K" => H.compactOperators
local notation "MC" => complexHilbert (M₀)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom (M₀)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

local instance bridgeAdjointableCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance bridgeAdjointableCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _


local instance bridgeQReal : NormedAlgebra ℝ (J).Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance bridgeQTower : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance bridgeDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance bridgeDStar : StarModule ℝ D where
  star_smul r S := by
    change star ((r:𝕜) • S)=(r:𝕜) • star S
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

theorem complexQuotient_positive_of_lift {T : D} (hT : star T=T)
    (h : ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := (M₀)) (T.val+k)) : 0 ≤ (q) ((Cplx) T) := by
  obtain ⟨k,hk,hp⟩ := h
  let kA : D := ⟨k,(M₀).compactOperators_le_adjointable hk⟩
  have hP : IsPos ((1/2 : ℝ) • (T+kA+star (T+kA))) := bridgeSymmPositiveOfInner (M₀) (T+kA) hp
  have hC := (J).quotientStarHom_nonneg (complexifyAdjointableHom_pos (M₀) _ hP)
  have hk₀ : (q) ((Cplx) kA)=0 := (complexQuotient_eq_zero (M₀) kA).2 hk
  let R : D →⋆ₐ[ℝ] (J).Quotient := ((q).restrictScalars ℝ).comp (Cplx)
  have hkR : R kA=0 := hk₀
  have he := map_half_symm R T kA hT hkR
  change 0≤R _ at hC
  exact he ▸ hC

end HilbertModule

variable (e : KasparovCycle α γ)

local notation "M₀" => e.E.hilbert
local notation "D" => e.E.hilbert.adjointable
local notation "K" => e.E.hilbert.compactOperators
def PositiveModuloCompact (T : D) : Prop :=
  ∃ k ∈ K, KasparovCycle.IsPositiveOperator (M := (M₀)) (T.val+k)

omit [CStarRing A] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem positiveModuloCompact_perturb {S T : D} (h : PositiveModuloCompact e S)
    (hK : (S-T).val ∈ K) : PositiveModuloCompact e T := by
  obtain ⟨k,hk,hp⟩ := h
  refine ⟨k+(S-T).val,(K).add_mem hk hK,?_⟩
  change KasparovCycle.IsPositiveOperator (M := (M₀)) (T.val+(k+(S.val-T.val)))
  have hEq : T.val+(k+(S.val-T.val))=S.val+k := by abel
  exact hEq.symm ▸ hp

omit [CStarRing A] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem localizedAnticommutator_perturb {P F F' : D} (a : A)
    (h : PositiveModuloCompact e (repAdj e a*(P*F+F*P)*repAdj e (star a)))
    (hR : (repAdj e a*(F-F')).val ∈ K) (hL : ((F-F')*repAdj e (star a)).val ∈ K) :
    PositiveModuloCompact e (repAdj e a*(P*F'+F'*P)*repAdj e (star a)) := by
  apply positiveModuloCompact_perturb e h
  have he : (repAdj e a*(P*F+F*P)*repAdj e (star a) - repAdj e a*(P*F'+F'*P)*repAdj e (star a)).val =
      (repAdj e a*P*((F-F')*repAdj e (star a))+(repAdj e a*(F-F'))*(P*repAdj e (star a))).val := by
    apply congrArg Subtype.val
    simp only [mul_sub,sub_mul,mul_add,add_mul,mul_assoc]
    abel
  rw [he]
  exact (K).add_mem ((M₀).adjointable_mul_mem_compact _ hL) ((M₀).mul_adjointable_mem_compact _ hR)

end Bost.KK.Existence
