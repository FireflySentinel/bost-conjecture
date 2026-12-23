module

public import Bost.Almost.GradedCliffordExteriorCycles
public import Bost.Almost.CliffordSections
public import Definitions.KK.Relations

@[expose] public noncomputable section

open Bost.Analytic Bost.KK.External OAI.WeakPureInfiniteness
open Bost.KK.External.TensorModel
open MeasureTheory ContinuousLinearMap TopologicalSpace
open scoped ENNReal InnerProductSpace

attribute [local irreducible] OAI.WeakPureInfiniteness.spatialAmbientCStar

namespace Bost.KK.External.GradedExterior

theorem starHom_positive_sandwich {S T : Type*} [Ring S] [StarRing S] [Algebra ℂ S] [Ring T] [StarRing T] [Algebra ℂ T]
    (g : S →⋆ₐ[ℂ] T) (p f k q : S) (h : p*f+f*p+k = star q*q) (r : T) :
    r*(g p*g f+g f*g p)*star r + r*g k*star r = star (g q*star r)*(g q*star r) := by
  have hz : g p*g f+g f*g p+g k = star (g q)*g q := by
    rw [← map_mul,← map_mul,← map_add,← map_add,h,map_mul,map_star]
  rw [star_mul,star_star,← add_mul,← mul_add,hz]
  simp only [mul_assoc]

theorem adjointable_star_mul_self_positive {B : Type*} [NonUnitalCStarAlgebra B] (M : HilbertModule ℂ B)
    [PartialOrder B] [StarOrderedRing B] (X : M.adjointable) :
    KasparovCycle.IsPositiveOperator (M := M) (star X*X).val := by
  intro x
  change ∃ b : B, M.inner x ((star X).val (X.val x)) = star b*b
  rw [← M.isAdjoint_star X]
  exact M.inner_positive (X.val x)

theorem starHom_anticommutator_positive {M₀ B : Type*} [NonUnitalCStarAlgebra M₀] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] {M : HilbertModule ℂ M₀} {W : HilbertModule ℂ B}
    (g : M.adjointable →⋆ₐ[ℂ] W.adjointable) (P F K Q : M.adjointable)
    (hsq : (P*F+F*P+K).val = M.adjointVal Q * Q.val)
    (R : W.adjointable) (hK : (g K).val*(star R).val ∈ W.compactOperators) :
    ∃ k ∈ W.compactOperators, KasparovCycle.IsPositiveOperator (M := W)
      (R.val*((g P).val*(g F).val+(g F).val*(g P).val)*(star R).val + k) := by
  refine ⟨R.val*((g K).val*(star R).val),W.adjointable_mul_mem_compact R hK,?_⟩
  have h : P*F+F*P+K = star Q*Q := Subtype.ext hsq
  have hs := starHom_positive_sandwich g P F K Q h R
  have hp := adjointable_star_mul_self_positive W (g Q*star R)
  exact (congrArg (KasparovCycle.IsPositiveOperator (M := W)) (congrArg Subtype.val hs)).mpr hp

theorem exists_scalar_anticommutator_square {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (P F : H →L[ℂ] H) (h : Bost.Lafforgue.Dirac.PositiveAnticommutator P F) :
    ∃ K Q : (Bost.Lafforgue.scalarFredholmModule (H := H)).adjointable,
      K.val ∈ (Bost.Lafforgue.scalarFredholmModule (H := H)).compactOperators ∧
      (Bost.Lafforgue.scalarAdjointableOperator P * Bost.Lafforgue.scalarAdjointableOperator F +
        Bost.Lafforgue.scalarAdjointableOperator F * Bost.Lafforgue.scalarAdjointableOperator P + K).val =
        (Bost.Lafforgue.scalarFredholmModule (H := H)).adjointVal Q * Q.val := by
  obtain ⟨K₀,hK₀,hPos⟩ := h
  have hZ : 0 ≤ P*F+F*P+K₀ := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hZ
  refine ⟨Bost.Lafforgue.scalarAdjointableOperator K₀,Bost.Lafforgue.scalarAdjointableOperator Q,
    Bost.Lafforgue.scalarHilbert_memCompact K₀ hK₀,?_⟩
  rw [Bost.Lafforgue.scalarAdjointableOperator_star]
  exact hQ

section Exterior

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]
  {A : Type} [NonUnitalCStarAlgebra A] [SeparableSpace A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] (Γ : ContinuousKasparovCycle.{_, 0, 0, 0, 0} α α)

  {L₀ : Type} [NonUnitalCStarAlgebra L₀] {e : ModuleEmbedding (N := N) (L₀ := L₀) Γ.E.hilbert}
  (o : OperatorEmbedding e)

local instance scalarPositiveOrder : PartialOrder (MinimalTensor A N) := CStarAlgebra.spectralOrder _
local instance scalarPositiveStarOrder : StarOrderedRing (MinimalTensor A N) :=
  CStarAlgebra.spectralOrderedRing _

def exteriorScalarRepAdjointable (a : MinimalTensor A N) : (hilb e).adjointable :=
  ⟨TensorModel.exteriorRep Γ o a,TensorModel.exteriorRep Γ o (star a),TensorModel.exteriorRep_star Γ o a⟩

omit [SeparableSpace N] [SeparableSpace A] [α.PreservesStar] in
theorem star_exteriorScalarRepAdjointable (a : MinimalTensor A N) :
    (star (exteriorScalarRepAdjointable Γ o a)).val = TensorModel.exteriorRep Γ o (star a) :=
  congrArg Subtype.val
    (show star (exteriorScalarRepAdjointable Γ o a) = exteriorScalarRepAdjointable Γ o (star a) from
      Subtype.ext (((hilb e).isAdjoint_adjointVal (exteriorScalarRepAdjointable Γ o a)).unique
        (TensorModel.exteriorRep_star Γ o a)))

variable (N) in
def ExteriorPositive (P : Γ.E.hilbert.adjointable) : Prop :=
  ∀ a : MinimalTensor A N, ∃ k ∈ (hilb e).compactOperators,
    KasparovCycle.IsPositiveOperator (M := hilb e)
      (TensorModel.exteriorRep Γ o a *
        ((amp o P).val*(amp o Γ.operator).val+(amp o Γ.operator).val*(amp o P).val) *
        TensorModel.exteriorRep Γ o (star a) + k)

omit [SeparableSpace N] [SeparableSpace A] [α.PreservesStar] in
theorem amp_compact_mul_scalarExteriorRep (K₀ : Γ.E.hilbert.adjointable)
    (hK₀ : K₀.val ∈ Γ.E.hilbert.compactOperators) (a : MinimalTensor A N) :
    (amp o K₀).val*TensorModel.exteriorRep Γ o a ∈ (hilb e).compactOperators := by
  let T := (ContinuousLinearMap.mul ℂ _ (amp o K₀).val).comp (TensorModel.exteriorRepCLM Γ o)
  apply ContinuousKasparovCycle.tensorLinear_mem_of_elementary T _
    (hilb e).isClosed_compactOperators _ a
  intro r n
  change (amp o K₀).val*TensorModel.exteriorRep Γ o (minimalElementary r n) ∈ _
  rw [TensorModel.exteriorRep_elementary]
  let R := Γ.toKasparovCycle.adjointableRepresentation r
  have hC : (K₀*R).val ∈ Γ.E.hilbert.compactOperators :=
    Γ.E.hilbert.mul_adjointable_mem_compact R hK₀
  have hh := amp_mul_lmul_mem_compact o hC n
  rw [map_mul] at hh
  simpa only [Subalgebra.coe_mul,mul_assoc] using hh

omit [SeparableSpace N] [SeparableSpace A] [α.PreservesStar] in
theorem exteriorPositive_of_square (P K Q : Γ.E.hilbert.adjointable)
    (hK : K.val ∈ Γ.E.hilbert.compactOperators)
    (hsq : (P*Γ.operator+Γ.operator*P+K).val = Γ.E.hilbert.adjointVal Q * Q.val) :
    ExteriorPositive N Γ o P := fun a =>
  have hc : (amp o K).val*(star (exteriorScalarRepAdjointable Γ o a)).val ∈ (hilb e).compactOperators :=
    (congrArg (fun x => (amp o K).val*x ∈ (hilb e).compactOperators)
      (star_exteriorScalarRepAdjointable Γ o a)).mpr
      (amp_compact_mul_scalarExteriorRep Γ o K hK (star a))
  (congrArg (fun x => ∃ k ∈ (hilb e).compactOperators, KasparovCycle.IsPositiveOperator (M := hilb e)
      (TensorModel.exteriorRep Γ o a *
        ((amp o P).val*(amp o Γ.operator).val+(amp o Γ.operator).val*(amp o P).val) * x + k))
    (star_exteriorScalarRepAdjointable Γ o a)).mp
    (starHom_anticommutator_positive (amp o) P Γ.operator K Q hsq (exteriorScalarRepAdjointable Γ o a) hc)

end Exterior

end Bost.KK.External.GradedExterior

namespace Bost.Lafforgue.Chart

open Dirac Bost.KK.External.GradedExterior

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q]
    [MulAction Q V] [IsTopologicalGroup Q] [LocallyCompactSpace Q] (C : Chart V Q)
    {s : ℝ} (hs : C.region s 2)
    {G : Type*} [Group G] [TopologicalSpace G] (φ : G →* Q) (hφ : Continuous φ)
    {N : Type} [NonUnitalCStarAlgebra N] [SeparableSpace N]

local notation "L2" => Lp (Lam V) 2 C.vol
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace
local notation "αH" => (IsometricAction.trivial : IsometricAction ℂ G ℂ)
local instance : (αH).PreservesStar := ⟨fun _ _ => rfl⟩

omit [SeparableSpace N] in
theorem deRhamExterior_positive
    (h : PositiveAnticommutator (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs)) :
    ExteriorPositive N (C.deRhamPhasePullback hs φ hφ)
      (Linking.operatorEmbedding (N := N) (C.deRhamPhasePullback hs φ hφ).E.hilbert)
      (C.cliffSecRadial hs) := by
  obtain ⟨K,Q,hK,hsq⟩ := exists_scalar_anticommutator_square
    (C.radialCliffordMultiplier) (C.deRhamHilbertPhase hs) h
  exact exteriorPositive_of_square (C.deRhamPhasePullback hs φ hφ)
    (Linking.operatorEmbedding (N := N) (C.deRhamPhasePullback hs φ hφ).E.hilbert)
    (C.cliffSecRadial hs) K Q hK hsq

end Bost.Lafforgue.Chart
