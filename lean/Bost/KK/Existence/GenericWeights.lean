module

public import Bost.KK.Existence.GenericWeightLemmas
public import Bost.KK.Existence.GenericWeightRestriction
public import Bost.KK.Existence.Separable

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G A B C C' I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ' : IsometricAction ℂ G C'}
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) (EC₀ : EquivariantHilbertModule γ') [E₀.StronglyContinuous] [d.E.StronglyContinuous]


local notation "M" => d.E.hilbert
local notation "T" => E₀.hilbert
local notation "E" => E₀
local notation "D" => HilbertModule.adjointable (T)
local notation "EC" => EC₀
local notation "DC" => HilbertModule.adjointable (EquivariantHilbertModule.hilbert (EC))
local notation "J" => HilbertModule.compactClosedStarIdeal (EquivariantHilbertModule.hilbert (EC))
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
variable (amp₀ : d.E.hilbert.adjointable →⋆ₐ[𝕜] E₀.hilbert.adjointable)
local notation "amp" => amp₀
local notation "P" => (amp) d.operator
local notation "π" => fun a => (amp) (repAdj d a)
variable (H : ComplexificationData E₀ EC₀)
local notation "Cplx" => H.toComplex
local notation "Re" => H.toReal

attribute [local instance] cfDataReal cfDataRing cfDataStarSymbol cfDataTopology cfDataAlgebra cfDataDStar
  cfDataComplexReal cfDataComplexRing cfDataComplexNonUnitalRing cfDataComplexStarRing cfDataComplexStarSymbol
  cfDataComplexTopology cfDataComplexAlgebra cfDataComplexModule cfDataComplexSMulComm cfDataComplexTower
  cfDataComplexTopologicalRing cfDataComplexContinuousStar cfDataOrder cfDataStarOrder
local instance genericWeights_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


local notation "φ" => genericComplexAmp d E₀ EC₀ amp₀ H
local notation "σ" => d.E.realConjugation
local notation "τ" => EquivariantHilbertModule.conjugationStarAlgHom (EC)
variable (Q : I → E₀.hilbert.adjointable)
local notation "QC" => fun i => (Cplx) (Q i)
local notation "ψ" => familyConnectionMap (G := G) (C := C') («D» := HilbertModule.adjointable (M)) (EC) (φ)
local notation "Jc" => familyCalkinIdeal (G := G) (C := C') («D» := HilbertModule.adjointable (M)) (I := I) (EC) (φ) d.grading (QC)

variable [Finite I] [Nonempty I] [SeparableSpace A] [SeparableSpace d.E.hilbert.V] [sepEC : SeparableSpace EC₀.hilbert.V] [scEC : EC₀.StronglyContinuous]
  (μ : Measure G) [IsHaarMeasure μ]

include EC₀ H sepEC scEC μ in
omit [T2Space G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [E₀.StronglyContinuous] in
theorem exists_genericFamilyWeights (haC : Continuous (amp))
    (hAmpEq : ∀ (g : G) S, (E).translate g ((amp) S)=(amp) (d.E.translate g S))
    (hSquare : ∀ (g : G) (i : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)*(E).translate g (Q i)-1)*(amp) U).val ∈ (T).compactOperators)
    (hDiff : ∀ (g h : G) (i j : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)-(E).translate h (Q j))*(amp) U).val ∈ (T).compactOperators)
    (hComm : ∀ (g : G) (i : I) (R : (M).adjointable) (s : Bool), d.grading*R=Bost.KK.Existence.gradedSign s (R*d.grading) →
      ∀ U : (M).adjointable, U.val ∈ (M).compactOperators →
        (Bost.KK.Existence.gradedConnectionCommutator s ((E).translate g (Q i)) ((amp) R)*(amp) U).val ∈ (T).compactOperators) 
    (hP : star d.operator=d.operator) (hPC : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, star (Q i)=Q i) (hQC : ∀ i, Continuous fun g : G => (E).translate g (Q i)) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => (E).translate g m) ∧ Continuous (fun g : G => (E).translate g n) ∧
      (∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators) ∧
      (∀ S : (M).adjointable, S.val ∈ (M).compactOperators → (m*(amp) S).val ∈ (T).compactOperators) ∧
      (∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators) ∧
      (n*P-P*n).val ∈ (T).compactOperators ∧
      (∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators) ∧
      (∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) := by
  let F := {S : (M).adjointable | S.val ∈ (M).compactOperators}
  let V := ({d.operator} : Set (M).adjointable) ∪ Set.range (repAdj d)
  let S := (Cplx) '' genericConnectionDefectSet d E₀ amp₀ Q
  have hF : IsSeparable F := (M).compacts_isSeparable
  have hV : IsSeparable V := (Set.finite_singleton d.operator).isSeparable.union (isSeparable_range (genericRepresentationAdj_continuous d))
  have hS : IsSeparable S := (genericConnectionDefectSet_separable d E₀ amp₀ Q haC hQC).image H.continuous_complex
  have hFn : F.Nonempty := ⟨0,(M).compactOperators.zero_mem⟩
  let i₀ : I := Classical.choice inferInstance
  have hSn : S.Nonempty := ⟨(Cplx) (Q i₀-Q i₀),Q i₀-Q i₀,Or.inr (Set.mem_range_self (i₀,i₀)),rfl⟩
  have hFC (a : (M).adjointable) (ha : a ∈ F) : (φ) a ∈ (EC).normContinuousEndomorphisms :=
    genericComplexAmp_orbit d E₀ EC₀ amp₀ H haC hAmpEq a ((d.E.continuous_translate_compact ha).subtype_mk _)
  have hVC (a : (M).adjointable) (ha : a ∈ V) : (φ) a ∈ (EC).normContinuousEndomorphisms := by
    rcases ha with ha|ha
    · obtain rfl := Set.mem_singleton_iff.mp ha
      exact genericComplexAmp_orbit d E₀ EC₀ amp₀ H haC hAmpEq _ hPC
    · obtain ⟨a,rfl⟩ := ha
      apply genericComplexAmp_orbit d E₀ EC₀ amp₀ H haC hAmpEq _
      exact ((genericRepresentationAdj_continuous d).comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)).congr
        (fun g => (show d.E.translate g (repAdj d a)=repAdj d (α g a) from Subtype.ext (d.representation_equivariant g a)).symm)
  have hFI (a : (M).adjointable) (ha : a ∈ F) : (ψ) a ∈ (Jc).submodule ∧ (ψ) (star a) ∈ (Jc).submodule :=
    ⟨genericComplexAmp_compact_annihilator d E₀ EC₀ amp₀ H Q hSquare hDiff hComm a ha,
      genericComplexAmp_compact_annihilator d E₀ EC₀ amp₀ H Q hSquare hDiff hComm _ (star_val_mem_compact (M) ha)⟩
  have hSI (z : DC) (hz : z ∈ S) (x : (J).Quotient) (hx : x ∈ (Jc).submodule) : (q) (star z)*x=0 := by
    obtain ⟨y,hy,rfl⟩ := hz
    rw [← map_star]
    exact genericConnectionDefect_annihilator d E₀ EC₀ amp₀ H Q hQ hP x hx y hy
  have hSC (z : DC) (hz : z ∈ S) : z ∈ (EC).normContinuousEndomorphisms := by
    obtain ⟨y,hy,rfl⟩ := hz
    exact genericConnectionDefectSet_normContinuous d E₀ EC₀ amp₀ H Q haC hAmpEq hPC hQC y hy
  have hqS (i : I) : IsSelfAdjoint ((QC) i) := by change star ((Cplx) (Q i)) = _; rw [← map_star,hQ]
  have hqC (i : I) : (QC) i ∈ (EC).normContinuousEndomorphisms :=
    (H.continuous_complex.comp (hQC i)).congr (fun g => H.complex_translate g (Q i))
  obtain ⟨mC,nC,hm,hn,hSum,hmC,hnC,hEq,hA,hB,hV',hQ'⟩ := exists_haarFamilyWeights (G := G) (C := C') («D» := HilbertModule.adjointable (M)) (I := I) (EC) μ (φ) d.grading (QC)
    ⟨(σ),d.E.realConjugation_inv,d.grading_equivariant,genericComplexAmp_translate d E₀ EC₀ amp₀ H hAmpEq⟩
    d.grading_square hqS hqC (genericComplexAmp_continuous d E₀ EC₀ amp₀ H haC) F V S hF hV hS hFn hSn hFC hVC hFI hSI hSC
  exact restrict_genericFamilyWeights d E₀ EC₀ amp₀ H Q mC nC hm hn hSum hmC hnC hEq hA hB hV' hQ'



end Bost.Analytic.KasparovCycle
