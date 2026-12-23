module

public import Bost.KK.Existence.GenericWeightData
public import Bost.KK.Existence.ConnectionNormalizer
public import Bost.KK.Existence.RealProductAssembly
public import Bost.KK.Existence.EvenPartition

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement TopologicalSpace

theorem evenPartitionOfMappedWeights {G A S ι D R : Type*} [Ring S] [Algebra ℝ S] [StarRing S]
    [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D] [CStarAlgebra R] [Algebra ℝ D]
    (f : S →⋆ₐ[ℝ] D) (σ : G → S → S) (τ : G → D →⋆ₐ[ℂ] D) (q : D →⋆ₐ[ℂ] R)
    (N : S → Prop) (hN : ∀ x, N x → q (f x)=0) (hTr : ∀ g x, f (σ g x)=τ g (f x))
    (c : ι → S) (K : ι → Prop) (Γ P Q m n : S) (π : A → S)
    (hm : 0≤f m) (hn : 0≤f n) (hOne : m+n=1)
    (hΓ : star Γ=Γ) (hΓ₂ : Γ*Γ=1) (hΓg : ∀ g, σ g Γ=Γ)
    (hmEq : ∀ g, N (σ g m-m)) (hnEq : ∀ g, N (σ g n-n))
    (hK : ∀ k, K k → N (m*c k)) (hShift : ∀ k, K k → ∃ k', K k' ∧ Γ*c k=c k'*Γ)
    (hP : Γ*P=-(P*Γ)) (hQ : Γ*Q=-(Q*Γ)) (hπ : ∀ a, Γ*π a=π a*Γ)
    (hCommP : N (n*P-P*n)) (hCommQ : N (n*Q-Q*n)) (hCommπ : ∀ a, N (n*π a-π a*n))
    (hPComm : ∀ a, ∃ k, K k ∧ c k=P*π a-π a*P) (hPSq : ∀ a, ∃ k, K k ∧ c k=(P*P-1)*π a)
    (hPEq : ∀ g a, ∃ k, K k ∧ c k=(σ g P-P)*π a)
    (hQComm : ∀ a, N (n*(Q*π a-π a*Q))) (hQSq : N (n*(Q*Q-1))) (hMixed : N (n*(P*Q+Q*P)))
    (hQEq : ∀ g, N (n*(σ g Q-Q))) :
    ∃ w : GradedCalkinProductPartition (fun g => (τ g : D → D)) q (f Γ) (f P) (f Q)
        (fun a => f (π a)) {x | ∃ k, K k ∧ f (c k)=x},
      w.m=gradingEvenPart (f Γ) (f m) ∧ w.n=gradingEvenPart (f Γ) (f n) := by
  have hComm (x : S) (hx : N (n*x-x*n)) : Commute (q (f n)) (q (f x)) := by
    have h := hN _ hx
    rw [map_sub,map_sub,map_mul,map_mul,map_mul,map_mul] at h
    exact sub_eq_zero.mp h
  have hEq (x : S) (g : G) (hx : N (σ g x-x)) : q (τ g (f x))=q (f x) := by
    have h := hN _ hx
    rw [map_sub,map_sub,hTr] at h
    exact sub_eq_zero.mp h
  refine evenPartitionOfWeights τ q (f Γ) (f P) (f Q) (fun a => f (π a)) {x | ∃ k, K k ∧ f (c k)=x}
    (f m) (f n) hm hn ?_ ?_ ?_ ?_ (fun g => hEq m g (hmEq g)) (fun g => hEq n g (hnEq g)) ?_ ?_ ?_ ?_ ?_
    (hComm P hCommP) (hComm Q hCommQ) (fun a => hComm (π a) (hCommπ a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← map_add,hOne,map_one]
  · change star (f Γ)=f Γ
    rw [← map_star,hΓ]
  · rw [← map_mul,hΓ₂,map_one]
  · intro g
    rw [← hTr,hΓg]
  · rintro _ ⟨k,hk,rfl⟩
    rw [← map_mul,← map_mul]
    exact hN _ (hK k hk)
  · rintro _ ⟨k,hk,rfl⟩
    obtain ⟨k',hk',h⟩ := hShift k hk
    exact ⟨f (c k'),⟨k',hk',rfl⟩,by rw [← map_mul,h,map_mul]⟩
  · rw [← map_mul,hP,map_neg,map_mul]
  · rw [← map_mul,hQ,map_neg,map_mul]
  · intro a
    rw [← map_mul,hπ,map_mul]
  · intro a
    obtain ⟨k,hk,h⟩ := hPComm a
    exact ⟨f (c k),⟨k,hk,rfl⟩,by rw [h,map_sub,map_mul,map_mul]⟩
  · intro a
    obtain ⟨k,hk,h⟩ := hPSq a
    exact ⟨f (c k),⟨k,hk,rfl⟩,by rw [h,map_mul,map_sub,map_mul,map_one]⟩
  · intro g a
    obtain ⟨k,hk,h⟩ := hPEq g a
    exact ⟨f (c k),⟨k,hk,rfl⟩,by rw [h,map_mul,map_sub,hTr]⟩
  · intro a
    have h := hN _ (hQComm a)
    rwa [map_mul,map_mul,map_sub,map_mul,map_mul] at h
  · have h := hN _ hQSq
    rwa [map_mul,map_mul,map_sub,map_mul,map_one] at h
  · have h := hN _ hMixed
    rwa [map_mul,map_mul,map_add,map_mul,map_mul] at h
  · intro g
    have h := hN _ (hQEq g)
    rwa [map_mul,map_mul,map_sub,hTr] at h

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
local instance genericPartition_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


open Bost.Analytic

def genericAmplifiedCompactsC : Set DC := {x | ∃ K : (M).adjointable, K.val ∈ (M).compactOperators ∧ (ampC) K=x}

abbrev genericComplexProductPartition (Q : D) := GradedCalkinProductPartition (fun g => (τ) g) (q) (ΓC) (PC) ((Cplx) Q) (πC) (genericAmplifiedCompactsC d E₀ EC₀ amp₀ H)

variable (Q : I → E₀.hilbert.adjointable)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [PartialOrder C'] [StarOrderedRing C'] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] in
theorem genericComplexPartitionOfWeights (ha : ∀ (g : G) S, (E).translate g ((amp) S)=(amp) (d.E.translate g S))
    (hΓS : star (Γ)=(Γ)) (hΓSq : (Γ)*(Γ)=1) (hΓEq : ∀ g, (E).translate g (Γ)=(Γ))
    (hShift₀ : ∀ K : (M).adjointable, (Γ)*(amp) K=(amp) (d.grading*K*d.grading)*(Γ))
    (hPo₀ : (Γ)*(P)=-((P)*(Γ))) (hπo₀ : ∀ a : A, (Γ)*((π) a)=((π) a)*(Γ))
    (i : I) (hOdd : ∀ i, (Γ)*Q i=-(Q i*(Γ)))
    (m n : D) (hm : IsPos m) (hn : IsPos n) (hOne : m+n=1)
    (hEq : ∀ g, ((E).translate g m-m).val ∈ (T).compactOperators ∧ ((E).translate g n-n).val ∈ (T).compactOperators)
    (hA : ∀ k : (M).adjointable, k.val ∈ (M).compactOperators → (m*(amp) k).val ∈ (T).compactOperators)
    (hB : ∀ z ∈ genericConnectionDefectSet d E₀ amp₀ Q, (n*z).val ∈ (T).compactOperators)
    (hP' : (n*P-P*n).val ∈ (T).compactOperators) (hQ' : ∀ i, (n*Q i-Q i*n).val ∈ (T).compactOperators)
    (hπ : ∀ a : A, (n*(π) a-(π) a*n).val ∈ (T).compactOperators) :
    ∃ w : genericComplexProductPartition d E₀ EC₀ amp₀ H Γ₀ (Q i),
      w.m=gradingEvenPart (ΓC) ((Cplx) m) ∧ w.n=gradingEvenPart (ΓC) ((Cplx) n) := by

  have hB' (x : D) (hx : x ∈ ({Q i*Q i-1,P*Q i+Q i*P}:Set D) ∪ Set.range (fun g : G => (E).translate g (Q i)-Q i) ∪ Set.range (fun a : A => Q i*(π) a-(π) a*Q i)) :
      (n*x).val ∈ (T).compactOperators := hB x (Or.inl (Set.mem_iUnion.mpr ⟨i,hx⟩))
  exact evenPartitionOfMappedWeights H.toComplex (fun g x => (E).translate g x) (fun g => (τ) g) (q)
    (fun x => x.val ∈ (T).compactOperators) (fun x hx => (H.quotient_eq_zero x).mpr hx) H.complex_translate
    (fun K => (amp) K) (fun K => K.val ∈ (M).compactOperators) Γ₀ (P) (Q i) m n (fun a => (π) a)
    (H.complex_pos m hm) (H.complex_pos n hn) hOne hΓS hΓSq hΓEq (fun g => (hEq g).1) (fun g => (hEq g).2)
    hA (fun k hk => ⟨d.grading*k*d.grading,
      (M).mul_adjointable_mem_compact _ ((M).adjointable_mul_mem_compact _ hk),hShift₀ k⟩)
    hPo₀ (hOdd i) hπo₀ hP' (hQ' i) hπ
    (fun a => ⟨d.operator*repAdj d a-repAdj d a*d.operator,d.compact_commutator a,by
      simp only [map_sub,map_mul]⟩)
    (fun a => ⟨(d.operator*d.operator-1)*repAdj d a,d.compact_square a,by
      simp only [map_sub,map_mul,map_one]⟩)
    (fun g a => ⟨(d.E.translate g d.operator-d.operator)*repAdj d a,d.compact_equivariance g a,by
      simp only [map_sub,map_mul,ha]⟩)
    (fun a => hB' _ (Or.inr (Set.mem_range_self a)))
    (hB' _ (Or.inl (Or.inl (Set.mem_insert _ _))))
    (hB' _ (Or.inl (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
    (fun g => hB' _ (Or.inl (Or.inr (Set.mem_range_self g))))

end Bost.Analytic.KasparovCycle
