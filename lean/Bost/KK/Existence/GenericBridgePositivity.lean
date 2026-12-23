module

public import Bost.KK.Existence.GenericPartition
public import Bost.KK.Existence.ComplexificationPositivity
public import Bost.KK.Existence.BridgeAlgebra

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace
open Bost.Analytic

theorem mappedPartition_bridge_positive {G A S D' R : Type*} [Ring S] [Algebra ℝ S] [StarRing S]
    [CStarAlgebra D'] [PartialOrder D'] [StarOrderedRing D'] [Algebra ℝ D']
    [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]
    (f : S →⋆ₐ[ℝ] D') {τ : G → D' → D'} {q : D' →⋆ₐ[ℂ] R} {Γ P Q₀ : S} {π : A → S} {K : Set D'}
    (v : GradedCalkinProductPartition τ q (f Γ) (f P) (f Q₀) (fun a => f (π a)) K)
    (hP : star P=P) (hQ₀ : star Q₀=Q₀) {Q F n : S} (hQ : star Q=Q) (hF : f F=v.operator)
    (hvn : v.n=gradingEvenPart (f Γ) (f n)) (hΓQ : Γ*Q=-(Q*Γ)) (hΓQ₀ : Γ*Q₀=-(Q₀*Γ))
    (hComm : q (f (n*Q-Q*n))=0) (hDiff : q (f (n*(Q-Q₀)))=0) (a b : A) (hab : star (π b)=π a)
    (hPos : 0 ≤ q (f (π a*(P*Q+Q*P)*π b))) : 0 ≤ q (f (π a*(F*Q+Q*F)*π b)) := by
  have hs {x : S} (hx : star x=x) : IsSelfAdjoint (f x) := by
    change star (f x)=f x
    rw [← map_star,hx]
  have hO {x : S} (hx : Γ*x=-(x*Γ)) : q (f Γ)*q (f x)=-(q (f x)*q (f Γ)) := by
    rw [← map_mul q,← map_mul f,hx,map_neg,map_neg,map_mul f,map_mul q]
  have hNQ : Commute (q v.n) (q (f Q)) := by
    have h : q (f n)*q (f Q)-q (f Q)*q (f n)=0 := by
      rwa [map_sub f,map_mul f,map_mul f,map_sub q,map_mul q,map_mul q] at hComm
    rw [hvn,map_gradingEvenPart]
    exact gradingEvenPart_commutesWith true (hO hΓQ) (sub_eq_zero.mp h)
  have hMQ : Commute (q v.m) (q (f Q)) := by
    have he : q v.m=1-q v.n := eq_sub_of_add_eq (by rw [← map_add,v.sum_eq_one,map_one])
    rw [he]
    exact (Commute.one_left _).sub_left hNQ
  have hND : q v.n*(q (f Q)-q (f Q₀))=0 := by
    have h : q (f n)*(q (f Q)-q (f Q₀))=0 := by
      rwa [map_mul f,map_sub f,map_mul q,map_sub q] at hDiff
    have hΓD : q (f Γ)*(q (f Q)-q (f Q₀))=-((q (f Q)-q (f Q₀))*q (f Γ)) := by
      rw [mul_sub,sub_mul,hO hΓQ,hO hΓQ₀]
      abel
    rw [hvn,map_gradingEvenPart]
    exact gradingEvenPart_mul_eq_zero true hΓD h
  have hb : q (f (π b))=star (q (f (π a))) := by
    rw [← hab,map_star f,map_star q,star_star]
  have hPA : 0 ≤ q (f (π a))*(q (f P)*q (f Q)+q (f Q)*q (f P))*star (q (f (π a))) := by
    rwa [map_mul f,map_mul f,map_add f,map_mul f,map_mul f,map_mul q,map_mul q,map_add q,map_mul q,map_mul q,hb] at hPos
  have h := bridgeProduct_positive (starAlgHom_preserves_nonneg q v.m_nonneg)
    (starAlgHom_preserves_nonneg q v.n_nonneg) ((hs hQ).map q) hMQ hNQ v.m_first v.n_second (v.m_left a) hND hPA
  rw [map_mul f,map_mul f,map_add f,map_mul f,map_mul f,hF,map_mul q,map_mul q,map_add q,map_mul q,map_mul q,hb,
    v.operator_quotient (hs hP) (hs hQ₀)]
  exact h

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
local instance genericBridgePositivity_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


variable (Q : I → E₀.hilbert.adjointable)

omit [TopologicalSpace G] [CStarRing A] [PartialOrder C'] [StarOrderedRing C'] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem genericBridgePositive_of_partition (i₀ : I)
    (hP : star d.operator=d.operator) (hQs : ∀ i, star (Q i)=Q i)
    (hQo : ∀ i, (Γ)*Q i=-(Q i*(Γ))) (n : D)
    (v : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i₀))
    (hvn : v.n=gradingEvenPart ((Cplx) (Γ)) ((Cplx) n))
    (hB : ∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators)
    (hQ' : ∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators)
    (F : D) (hF : (Cplx) F=v.operator)
    (i : I) (a : A)
    (hPos : ∃ k ∈ (T).compactOperators, IsPositiveOperator («M» := (T))
      (((π) a).val*((P).val*(Q i).val+(Q i).val*(P).val)*((π) (star a)).val+k)) :
    ∃ k ∈ (T).compactOperators, IsPositiveOperator («M» := (T))
      (((π) a).val*((Q i).val*F.val+F.val*(Q i).val)*((π) (star a)).val+k) := by
  let π' (a : A) : D := (amp) (repAdj d a)
  have hPosQ : 0 ≤ (q) ((Cplx) (π' a*(P*Q i+Q i*P)*π' (star a))) := by
    apply H.positive_of_lift _
    · have hStar (u : A) : star (π' u)=π' (star u) := by
        change star ((amp) (repAdj d u))=_
        rw [← map_star,repAdj_star]
      have hPStar : star (P)=(P) := by rw [← map_star,hP]
      simp only [star_mul,star_add,hStar,star_star,hPStar,hQs]
      rw [add_comm (Q i*P),mul_assoc (π' a)]
    · exact hPos
  have hStar : star (π' (star a))=π' a := by
    change star ((amp) (repAdj d (star a)))=(amp) (repAdj d a)
    rw [← map_star,repAdj_star,star_star]
  have hz := mappedPartition_bridge_positive (Cplx) v ((map_star (amp) _).symm.trans (congrArg (amp) hP)) (hQs i₀)
    (hQs i) hF hvn (hQo i) (hQo i₀) ((H.quotient_eq_zero _).mpr (hQ' i))
    ((H.quotient_eq_zero _).mpr (hB (Q i-Q i₀) (Or.inr (Set.mem_range_self (i,i₀))))) a (star a) hStar hPosQ
  obtain ⟨k,hk,h⟩ := H.positive_lift _ hz
  refine ⟨k,hk,?_⟩
  change IsPositiveOperator («M» := (T))
    ((π' a).val*(F.val*(Q i).val+(Q i).val*F.val)*(π' (star a)).val+k) at h
  rw [add_comm (F.val*(Q i).val)] at h
  exact h

end Bost.Analytic.KasparovCycle
