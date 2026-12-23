module

public import Bost.KK.Existence.GenericAssembly
public import Bost.KK.Existence.GenericContinuity

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G A B C C' I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A] [StarModule 𝕜 A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  [NonUnitalCStarAlgebra C'] [PartialOrder C'] [StarOrderedRing C']
  {γ' : IsometricAction ℂ G C'}
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous]
  (d : KasparovCycle α β) (E₀ : EquivariantHilbertModule γ) (EC₀ : EquivariantHilbertModule γ')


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
variable (Γ₀ : E₀.hilbert.adjointable)
local notation "Γ" => Γ₀
local notation "Cplx" => H.toComplex
local notation "Re" => H.toReal
local notation "τ" => EquivariantHilbertModule.conjugationStarAlgHom (EC)
local notation "ΓC" => (Cplx) (Γ)
local notation "PC" => (Cplx) (P)
local notation "πC" => fun a => (Cplx) ((π) a)
local notation "ampC" => fun S => (Cplx) ((amp) S)

attribute [local instance] cfDataReal cfDataRing cfDataStarSymbol cfDataTopology cfDataAlgebra cfDataDStar
  cfDataComplexReal cfDataComplexRing cfDataComplexNonUnitalRing cfDataComplexStarRing cfDataComplexStarSymbol
  cfDataComplexTopology cfDataComplexAlgebra cfDataComplexModule cfDataComplexSMulComm cfDataComplexTower
  cfDataComplexTopologicalRing cfDataComplexContinuousStar cfDataOrder cfDataStarOrder
local instance genericConstructionCore_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


open Bost.Analytic

variable (Q : I → E₀.hilbert.adjointable)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem genericNormContinuousProductData (ha : ∀ (g : G) S, (E).translate g ((amp) S)=(amp) (d.E.translate g S))
    (hΓ : star (Γ)=(Γ)) (hΓ₂ : (Γ)*(Γ)=1) (hΓEq : ∀ g, (E).translate g (Γ)=(Γ))
    (hShift : ∀ K : (M).adjointable, (Γ)*(amp) K=(amp) (d.grading*K*d.grading)*(Γ))
    (hPo : (Γ)*(P)=-((P)*(Γ))) (hπo : ∀ a : A, (Γ)*((π) a)=((π) a)*(Γ))
    (i₀ : I) (hP : star d.operator=d.operator) (hPC : Continuous fun g : G => (E).translate g (P))
    (hQs : ∀ i, star (Q i)=Q i) (hQO : ∀ i, Continuous fun g : G => (E).translate g (Q i))
    (hQo : ∀ i, (Γ)*Q i=-(Q i*(Γ)))
    (m n : D) (hm : IsPos m) (hn : IsPos n) (hOne : m+n=1)
    (hmC : Continuous fun g : G => (E).translate g m) (hnC : Continuous fun g : G => (E).translate g n)
    (hEq : ∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators)
    (hA : ∀ S : (M).adjointable, S.val ∈ (M).compactOperators → (m*(amp) S).val ∈ (T).compactOperators)
    (hB : ∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators)
    (hP' : (n*P-P*n).val ∈ (T).compactOperators) (hQ' : ∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators)
    (hπ : ∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) :
    ∃ v : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i₀),
      v.n=gradingEvenPart ((Cplx) (Γ)) ((Cplx) n) ∧
      ∃ F : D, (Cplx) F=v.operator ∧ star F=F ∧ Continuous (fun g : G => (E).translate g F) ∧ (Γ)*F=-(F*(Γ)) ∧
      (∀ K : (M).adjointable, K.val ∈ (M).compactOperators → ((F-Q i₀)*(amp) K).val ∈ (T).compactOperators) ∧
      (∀ a, (F.val*((π) a).val-((π) a).val*F.val) ∈ (T).compactOperators) ∧
      (∀ a, ((F.val*F.val-1)*((π) a).val) ∈ (T).compactOperators) ∧
      (∀ g a, (((E).translateMap g F.val-F.val)*((π) a).val) ∈ (T).compactOperators) ∧
      (∀ a, ∃ k ∈ (T).compactOperators, IsPositiveOperator («M» := (T))
        (((π) a).val*((P).val*F.val+F.val*(P).val)*((π) (star a)).val+k)) := by
  obtain ⟨v,hvm,hvn⟩ := genericComplexPartitionOfWeights d E₀ EC₀ amp₀ H Γ₀ Q ha hΓ hΓ₂ hΓEq hShift hPo hπo
    i₀ hQo m n hm hn hOne hEq hA hB hP' hQ' hπ
  let m' := realEvenPart (T) (Γ) m
  let n' := realEvenPart (T) (Γ) n
  obtain ⟨F,hF⟩ := H.exists_product v m' n' (realEvenPart_pos (T) _ _ hΓ hm)
    (realEvenPart_pos (T) _ _ hΓ hn) (realEvenPart_sum (T) _ _ _ hΓ₂ hOne)
    ((H.complex_evenPart (Γ) m).trans hvm.symm) ((H.complex_evenPart (Γ) n).trans hvn.symm)
  have hdata := genericProductOperator_of_partition d E₀ EC₀ amp₀ H Γ₀ Q i₀ hΓ hPo hP (hQs i₀) (hQo i₀) v F hF
  have hFO := continuous_genericProduct_of_partition d E₀ EC₀ amp₀ H Γ₀ Q i₀ hΓEq hPC hQO
    m n hmC hnC v hvm hvn F hF
  exact ⟨v,hvn,F,hF,hdata.1,hFO,hdata.2.1,hdata.2.2.1,hdata.2.2.2.1,hdata.2.2.2.2.1,hdata.2.2.2.2.2.1,hdata.2.2.2.2.2.2⟩

end Bost.Analytic.KasparovCycle
