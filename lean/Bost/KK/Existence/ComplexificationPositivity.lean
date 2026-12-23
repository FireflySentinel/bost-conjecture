module

public import Bost.KK.Existence.ComplexificationData
public import Bost.KK.Existence.BridgePerturbation

@[expose] public noncomputable section

namespace Bost.KK.Existence.ComplexificationData

open Bost.Analytic RealCStar Bost.Statement

variable {𝕜 : Type} [RCLike 𝕜] {G C C' : Type*} [Group G]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ : IsometricAction 𝕜 G C} {γ' : IsometricAction ℂ G C'}
  {E : EquivariantHilbertModule γ} {E' : EquivariantHilbertModule γ'} (H : ComplexificationData E E')

local notation "M₀" => E.hilbert
local notation "M'" => E'.hilbert
local notation "D" => HilbertModule.adjointable (M₀)
local notation "D'" => HilbertModule.adjointable (M')
local notation "J" => HilbertModule.compactClosedStarIdeal (M')
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local instance cfPosReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cfPosRealStar : StarModule ℝ D where
  star_smul r S := by
    change star ((r:𝕜) • S)=(r:𝕜) • star S
    rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]
local instance cfPosComplexReal : NormedAlgebra ℝ D' := NormedAlgebra.restrictScalars ℝ ℂ _
local instance cfPosOrder : PartialOrder D' := CStarAlgebra.spectralOrder _
local instance cfPosStarOrder : StarOrderedRing D' := CStarAlgebra.spectralOrderedRing _
local instance cfPosQuotReal : NormedAlgebra ℝ (J).Quotient := NormedAlgebra.restrictScalars ℝ ℂ _
local instance cfPosQuotTower : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)


omit [PartialOrder C'] [StarOrderedRing C'] in
theorem positive_lift (S : D) (hS : 0 ≤ (q) (H.toComplex S)) :
    ∃ k ∈ (M₀).compactOperators, KasparovCycle.IsPositiveOperator (M := (M₀)) (S.val+k) := by
  obtain ⟨b,hb⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS
  obtain ⟨u,hu⟩ := (J).quotientMap_surjective b
  let P := star u*u
  have hP : 0 ≤ P := star_mul_self_nonneg _
  have hP' : (q) P=(q) (H.toComplex S) := by
    change (q) (star u*u)=_
    rw [map_mul,map_star,show (q) u=b from hu,← hb]
  have hK : (P-H.toComplex S).val ∈ (M').compactOperators := by
    apply ((M').mem_compactIdeal _).mp
    apply (J).quotientStarHom_eq_zero.mp
    rw [map_sub,hP',sub_self]
  have hK' := H.real_compact _ hK
  rw [H.real_sub,H.real_complex] at hK'
  let k := (H.toReal P-S).val
  refine ⟨k,hK',?_⟩
  have hp : IsPos (H.toReal P) := H.real_pos P hP
  have he : S.val+k=(H.toReal P).val := by change S.val+((H.toReal P).val-S.val)=_; abel
  change ∀ x, IsPos ((M₀).inner x ((S.val+k) x))
  rw [he]
  exact (adjointable_isPos_iff_inner (M₀) _ hp.star_eq).mp hp

omit [PartialOrder C'] [StarOrderedRing C'] in
theorem positive_of_lift (T : D) (hT : star T=T)
    (h : ∃ k ∈ (M₀).compactOperators, KasparovCycle.IsPositiveOperator (M := (M₀)) (T.val+k)) :
    0 ≤ (q) (H.toComplex T) := by
  obtain ⟨k,hk,hp⟩ := h
  let kA : D := ⟨k,(M₀).compactOperators_le_adjointable hk⟩
  have hP : IsPos ((1/2 : ℝ) • (T+kA+star (T+kA))) := bridgeSymmPositiveOfInner (M₀) (T+kA) hp
  have hC := (J).quotientStarHom_nonneg (H.complex_pos _ hP)
  have hk₀ : (q) (H.toComplex kA)=0 := (H.quotient_eq_zero kA).2 hk
  let R : D →⋆ₐ[ℝ] (J).Quotient := ((q).restrictScalars ℝ).comp H.toComplex
  have hkR : R kA=0 := hk₀
  have he := map_half_symm R T kA hT hkR
  change 0≤R _ at hC
  exact he ▸ hC

end Bost.KK.Existence.ComplexificationData
