module
public import Bost.KK.BottProductLift
public import Bost.KK.BottProductCreation
public import Bost.KK.BottDirac.Coefficient
public import Bost.KK.BottOscillatorProductPositive
public import Bost.KK.BottScalarPositive
public import Bost.KK.BottNaturality
public import Bost.KK.BottProductWeightedConnection
@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction
namespace Bost.KK.BottProduct
open BottDirac BottOscillator BottConnection BottClifford
open Analytic Statement Criterion.Universal Suspension BottTensor
universe u v
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G)
local notation "A" => X.alg.carrier
local notation "H" => EuclideanSpace 𝕜 Spin
local notation "D" => HS 𝕜
local notation "K" => ActualSpace 𝕜
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=A)
local notation "L" => HilbertTensor.hilb M H
local notation "N" => HilbertTensor.hilb M D
local notation "P" => HilbertTensor.hilb M K
local notation "β" => BottCycle.bottCycle X
local notation "α" => alphaCycle X
local notation "z" => BottScalarCycle.oscillatorCycle X
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

theorem connection_weighted (f : C₀(openCube 8,𝕜)) (w : H) (a : A) :
    KasparovCycle.connectionMap (β).toKasparovCycle (α).toKasparovCycle (z).toKasparovCycle
      (creation X) (weighted f (HilbertTensor.tmul M H w a)) ∈ (N).mixedCompactOperators (P) := by
  rw [KasparovCycle.connectionMap_apply]
  exact connection_weighted_raw X f w a

theorem connection_all (e : (β).E.hilbert.V) :
    KasparovCycle.connectionMap (β).toKasparovCycle (α).toKasparovCycle (z).toKasparovCycle
      (creation X) e ∈ (N).mixedCompactOperators (P) := by
  apply KasparovCycle.connection_dense (β).toKasparovCycle (α).toKasparovCycle (z).toKasparovCycle (creation X)
    (Set.range fun p : C₀(openCube 8,𝕜) × H × A => weighted p.1 (HilbertTensor.tmul M H p.2.1 p.2.2))
    (BottCycle.dense_weighted_tmul X)
  rintro _ ⟨⟨f,w,a⟩,rfl⟩
  exact connection_weighted X f w a

private theorem amp_positive_actual (T S C : K →L[𝕜] K) (hC : IsCompactOperator C)
    (hpos : (T*S+S*T+C).IsPositive) (a : A) :
    ∃ k ∈ (HilbertTensor.hilb M K).compactOperators,
      KasparovCycle.IsPositiveOperator («M» := (HilbertTensor.hilb M K))
        (BottScalarCycle.representation X K a *
          ((BottScalarCycle.matrixAmp X K T).val * (BottScalarCycle.matrixAmp X K S).val +
          (BottScalarCycle.matrixAmp X K S).val * (BottScalarCycle.matrixAmp X K T).val) *
          BottScalarCycle.representation X K (star a)+k) :=
  BottScalarCycle.amp_positive_mod_compact X K T S C hC hpos a

theorem product : KasparovCycle.IsKasparovProduct (β).toKasparovCycle (α).toKasparovCycle (z).toKasparovCycle := by
  refine ⟨BottCycle.operator_star X,diracOperator_star X,?_,creation X,?_,creation_dense X,
    ?_,?_,?_,connection_all X,liftOperator X,lift_all X,?_⟩
  · exact BottScalarCycle.operator_star_amp X K (BottScalarCycle.actualTransformData 𝕜)
  · intro e e' η η'
    exact creation_inner X e e' η η'
  · intro a e η
    exact DFunLike.congr_fun (creation_rep X e a) η
  · intro e η
    exact DFunLike.congr_fun (creation_grade X e) η
  · intro g e η
    exact DFunLike.congr_fun
      (creation_act X (unitVector (𝕜:=𝕜)) unitVector_norm (actualVacuum 𝕜) (actualVacuum_norm 𝕜) g e) η
  · intro a
    exact amp_positive_actual X (radialActual 𝕜) (actualTransform 𝕜)
      (radialCorrection 𝕜) (radialCorrection_compact 𝕜) (actual_transform_positive 𝕜) a

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem beta_alpha : BottCycle.beta.app X ≫ BottDirac.alphaClass X = 𝟙 X := by
  change cls β ≫ cls α = _
  rw [comp_eq_of_isKasparovProduct β α z (product X),BottScalarCycle.actualTransform_class]

end Bost.KK.BottProduct
