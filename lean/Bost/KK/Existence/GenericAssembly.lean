module

public import Bost.KK.Existence.GenericPartition
public import Bost.KK.Existence.ComplexificationPositivity
public import Bost.KK.Existence.ProductConnectionAlgebra
public import Bost.KK.Relations

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace
open Bost.Analytic

section

variable {G A S D R : Type*} [Ring S] [Algebra ℝ S] [StarRing S]
  [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [Algebra ℝ D]
  [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
  (f : S →⋆ₐ[ℝ] D) {τ : G → D → D} {q : D →⋆ₐ[ℂ] R} {Γ P Q : S} {π : A → S} {K : Set D}
  (w : GradedCalkinProductPartition τ q (f Γ) (f P) (f Q) (fun a => f (π a)) K)
  (hP : star P=P) (hQ : star Q=Q) {F : S} (hF : f F=w.operator)

omit [PartialOrder D] [StarOrderedRing D] in
theorem mapped_isSelfAdjoint {x : S} (hx : star x=x) : IsSelfAdjoint (f x) := by
  change star (f x)=f x
  rw [← map_star,hx]

include hP hQ hF

theorem mappedPartition_connection {k : S} (hk : f k ∈ K) : q (f ((F-Q)*k))=0 := by
  have hsum : q w.m+q w.n=1 := by rw [← map_add,w.sum_eq_one,map_one]
  have h := kasparovProductOperator_connection (starAlgHom_preserves_nonneg q w.m_nonneg)
    (starAlgHom_preserves_nonneg q w.n_nonneg) hsum w.m_first w.n_second (w.m_amplifiedCompact _ hk)
  rw [map_mul,map_mul,map_sub,map_sub,hF,w.operator_quotient (mapped_isSelfAdjoint f hP) (mapped_isSelfAdjoint f hQ)]
  exact h

theorem mappedPartition_commutator (a : A) : q (f (F*π a-π a*F))=0 := by
  rw [map_sub,map_mul,map_mul,hF]
  exact w.operator_quotient_commutator (mapped_isSelfAdjoint f hP) (mapped_isSelfAdjoint f hQ) a

theorem mappedPartition_square (a : A) : q (f ((F*F-1)*π a))=0 := by
  rw [map_mul f,map_sub f,map_mul f,map_one f,hF]
  exact w.operator_quotient_square (mapped_isSelfAdjoint f hP) (mapped_isSelfAdjoint f hQ) a

theorem mappedPartition_equivariance (g : G) (σ : S → S) (hσ : f (σ F)=τ g (f F))
    (τ' : R →⋆ₐ[ℂ] R) (hτ' : ∀ z, τ' (q z)=q (τ g z)) (a : A) : q (f ((σ F-F)*π a))=0 := by
  rw [map_mul,map_sub,hσ,hF]
  exact w.operator_quotient_equivariance (mapped_isSelfAdjoint f hP) (mapped_isSelfAdjoint f hQ) g τ' hτ' a

theorem mappedPartition_positive (a b : A) (hab : star (π b)=π a) :
    0 ≤ q (f (π a*(P*F+F*P)*π b)) := by
  have h := w.operator_quotient_positive (mapped_isSelfAdjoint f hP) (mapped_isSelfAdjoint f hQ) b
  rw [← map_star f,hab] at h
  rw [map_mul f,map_mul f,map_add f,map_mul f,map_mul f,hF]
  exact h

end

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
local instance genericAssembly_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


variable (Q : I → E₀.hilbert.adjointable) (i : I)

omit [TopologicalSpace G] [PartialOrder C'] [StarOrderedRing C'] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem genericProductConnection_of_partition (hP : star d.operator=d.operator) (hQs : star (Q i)=Q i)
    (w : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i)) (F : D) (hF : (Cplx) F=w.operator) :
    ∀ K : (M).adjointable, K.val ∈ (M).compactOperators → ((F-Q i)*(amp) K).val ∈ (T).compactOperators :=
  fun K hK => (H.quotient_eq_zero _).mp
    (mappedPartition_connection (Cplx) w ((map_star (amp) _).symm.trans (congrArg (amp) hP)) hQs hF ⟨K,hK,rfl⟩)

omit [TopologicalSpace G] [PartialOrder C'] [StarOrderedRing C'] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem genericProductOperator_of_partition (hΓs : star (Γ)=(Γ)) (hPo : (Γ)*(P)=-((P)*(Γ))) (hP : star d.operator=d.operator) (hQs : star (Q i)=Q i)
    (hOdd : (Γ)*Q i=-(Q i*(Γ)))
    (w : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i)) (F : D) (hF : (Cplx) F=w.operator) :
    star F=F ∧ (Γ)*F=-(F*(Γ)) ∧ (∀ K : (M).adjointable, K.val ∈ (M).compactOperators → ((F-Q i)*(amp) K).val ∈ (T).compactOperators) ∧
      (∀ a, (F.val*((π) a).val-((π) a).val*F.val) ∈ (T).compactOperators) ∧
      (∀ a, ((F.val*F.val-1)*((π) a).val) ∈ (T).compactOperators) ∧
      (∀ g a, (((E).translateMap g F.val-F.val)*((π) a).val) ∈ (T).compactOperators) ∧
      (∀ a, ∃ k ∈ (T).compactOperators, IsPositiveOperator («M» := (T))
        (((π) a).val*((P).val*F.val+F.val*(P).val)*((π) (star a)).val+k)) := by
  have hP' : star (P)=P := (map_star (amp) _).symm.trans (congrArg (amp) hP)
  refine ⟨?_,?_,genericProductConnection_of_partition d E₀ EC₀ amp₀ H Γ₀ Q i hP hQs w F hF,?_,?_,?_,?_⟩
  · apply H.complex_injective
    rw [map_star,hF,w.operator_selfAdjoint.star_eq]
  · apply H.complex_injective
    rw [map_mul,map_neg,map_mul,hF]
    apply w.operator_odd (mapped_isSelfAdjoint (Cplx) hΓs)
    · rw [← map_mul,hPo,map_neg,map_mul]
    · rw [← map_mul,hOdd,map_neg,map_mul]
  · exact fun a => (H.quotient_eq_zero (F*(π) a-(π) a*F)).mp (mappedPartition_commutator (Cplx) w hP' hQs hF a)
  · exact fun a => (H.quotient_eq_zero ((F*F-1)*(π) a)).mp (mappedPartition_square (Cplx) w hP' hQs hF a)
  · exact fun g a => (H.quotient_eq_zero (((E).translate g F-F)*(π) a)).mp
      (mappedPartition_equivariance (Cplx) w hP' hQs hF g (fun x => (E).translate g x) (H.complex_translate g F)
        (familyCalkinTranslate (EC) g) (fun _ => rfl) a)
  · exact fun a => H.positive_lift ((π) a*(P*F+F*P)*(π) (star a))
      (mappedPartition_positive (Cplx) w hP' hQs hF a (star a) (by
        change star ((amp) (repAdj d (star a)))=(amp) (repAdj d a)
        rw [← map_star,repAdj_star,star_star]))

end Bost.Analytic.KasparovCycle
