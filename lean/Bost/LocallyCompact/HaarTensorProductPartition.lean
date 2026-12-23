module

public import Bost.LocallyCompact.HaarTensorProductWeights
public import Bost.LocallyCompact.InternalTensorProductOfPartition
public import Bost.Analytic.KasparovEvenPartition

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped CStarAlgebra

namespace Bost.Analytic.KasparovCycle

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
    [α.StronglyContinuous] (c : KasparovCycle β γ) (hunit : c.representation 1=1) (d : KasparovCycle α β)
    [c.E.StronglyContinuous] [d.E.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ]

local notation "M" => d.E.hilbert
local notation "T" => c.internalTensorHilbertModule hunit (M)
local notation "ET" => c.equivariantInternalTensor hunit d.E
local notation "D" => HilbertModule.adjointable (T)
local notation "J" => HilbertModule.compactClosedStarIdeal (T)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "amp" => c.completedAmplificationHom hunit (M)
local notation "P" => (amp) d.operator
local notation "π" => c.internalTensorRepresentation hunit d
local notation "Γ" => c.internalTensorGrading hunit (M) d.grading
local notation "τ" => c.tensorConjugation hunit d

local instance tensorPartitionAdjointableOrder : PartialOrder D := CStarAlgebra.spectralOrder _
local instance tensorPartitionAdjointableStarOrder : StarOrderedRing D := CStarAlgebra.spectralOrderedRing _


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous]
    [c.E.StronglyContinuous] [d.E.StronglyContinuous] in
private theorem internalGrading_amplification_shift (K : (M).adjointable) :
    (Γ)*(amp) K=(amp) (d.grading*K*d.grading)*(Γ) := by
  let S := c.secondTensorGrading hunit (M)
  have hK : S*(amp) K=(amp) K*S := (c.tensorGrading_factors_commute hunit (M) K).eq.symm
  have hΓK : (amp) (d.grading*K*d.grading)*(amp) d.grading=(amp) (d.grading*K) := by
    rw [← map_mul,mul_assoc (d.grading*K),d.grading_square,mul_one]
  change ((amp) d.grading*S)*(amp) K=(amp) (d.grading*K*d.grading)*((amp) d.grading*S)
  calc
    _ = ((amp) d.grading*(amp) K)*S := by rw [mul_assoc,hK,mul_assoc]
    _ = ((amp) (d.grading*K*d.grading)*(amp) d.grading)*S := by rw [hΓK,map_mul]
    _ = _ := mul_assoc _ _ _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [c.E.StronglyContinuous]
    [d.E.StronglyContinuous] in
private theorem defect_tensorGrading_graded (Q : D) (hQ : (Γ)*Q=-(Q*(Γ))) {x : D}
    (hx : x ∈ c.tensorConnectionDefects hunit d Q) : ∃ s : Bool, (Γ)*x=gradedSign s (x*(Γ)) := by
  have hP := c.internalTensorFirstOperator_odd hunit d
  have hProd {x y : D} (hx : (Γ)*x=-(x*(Γ))) (hy : (Γ)*y=-(y*(Γ))) :
      (Γ)*(x*y)=(x*y)*(Γ) := by
    rw [← mul_assoc,hx,neg_mul,mul_assoc,hy,mul_neg,neg_neg,← mul_assoc]
  change x ∈ (({Q*Q-1,P*Q+Q*P} : Set D) ∪ Set.range (fun g : G => (τ) g Q-Q)) ∪
    Set.range (fun a : A => Q*(π) a-(π) a*Q) at hx
  rcases hx with (hx|hx)|hx
  · rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact ⟨false,by simp only [gradedSign,ite_false,Bool.false_eq_true,mul_sub,sub_mul,hProd hQ hQ,mul_one,one_mul]⟩
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨false,by simp only [gradedSign,ite_false,Bool.false_eq_true,mul_add,add_mul,hProd hQ hP,hProd hP hQ]⟩
  · obtain ⟨g,rfl⟩ := hx
    have he : (τ) g (Γ)=(Γ) := c.internalTensorGrading_equivariant hunit d g
    have hg : (Γ)*((τ) g Q)=-(((τ) g Q)*(Γ)) := by
      simpa only [map_mul,map_neg,he] using congrArg ((τ) g) hQ
    exact ⟨true,by simp only [gradedSign,ite_true,mul_sub,sub_mul,hg,hQ,neg_sub]; abel⟩
  · obtain ⟨a,rfl⟩ := hx
    have ha := (c.internalTensorRepresentation_even hunit d a).eq
    refine ⟨true,?_⟩
    change (Γ)*(Q*(π) a-(π) a*Q) = -((Q*(π) a-(π) a*Q)*(Γ))
    have hL : (Γ)*(Q*(π) a)=-((Q*(π) a)*(Γ)) := calc
      _ = ((Γ)*Q)*(π) a := (mul_assoc _ _ _).symm
      _ = -(Q*((Γ)*(π) a)) := by rw [hQ,neg_mul,mul_assoc]
      _ = _ := by rw [ha,mul_assoc]
    have hR : (Γ)*((π) a*Q)=-(((π) a*Q)*(Γ)) := calc
      _ = ((Γ)*(π) a)*Q := (mul_assoc _ _ _).symm
      _ = ((π) a)*((Γ)*Q) := by rw [ha,mul_assoc]
      _ = _ := by rw [hQ,mul_neg,mul_assoc]
    rw [mul_sub,sub_mul,hL,hR,neg_sub]
    abel

theorem tensorProductPartitionOfWeights (Q : D) (hOdd : (Γ)*Q=-(Q*(Γ)))
    (m n : D) (hm : 0 ≤ m) (hn : 0 ≤ n) (hOne : m+n=1)
    (hMCont : Continuous fun g : G => (τ) g m) (hNCont : Continuous fun g : G => (τ) g n)
    (hEq : ∀ g, (τ) g m-m ∈ (T).compactIdeal ∧ (τ) g n-n ∈ (T).compactIdeal)
    (hA : ∀ k : (M).adjointable, k.val ∈ (M).compactOperators → m*(amp) k ∈ (T).compactIdeal)
    (hB : ∀ x ∈ c.tensorConnectionDefects hunit d Q, n*x ∈ (T).compactIdeal)
    (hP' : n*P-P*n ∈ (T).compactIdeal) (hQ' : n*Q-Q*n ∈ (T).compactIdeal)
    (hπ : ∀ a : A, n*(π) a-(π) a*n ∈ (T).compactIdeal) :
    ∃ w : InternalTensorProductPartition c hunit d Q,
      w.m=gradingEvenPart (Γ) m ∧ w.n=gradingEvenPart (Γ) n ∧
      Continuous (fun g : G => (τ) g w.m) ∧ Continuous (fun g : G => (τ) g w.n) := by
  let L := gradingEvenPart (Γ) m
  let N := gradingEvenPart (Γ) n
  have hΓ : IsSelfAdjoint (Γ) := c.internalTensorGrading_star hunit (M) d.grading d.grading_star
  have hΓ₂ : (Γ)*(Γ)=1 := c.internalTensorGrading_square hunit (M) d.grading d.grading_square
  have hSum : L+N=1 := by
    change gradingEvenPart (Γ) m+gradingEvenPart (Γ) n=1
    rw [← gradingEvenPart_add,hOne,gradingEvenPart_one _ hΓ₂]
  have heq (x : D) (g : G) (hx : (τ) g x-x ∈ (T).compactIdeal) :
      (q) ((τ) g (gradingEvenPart (Γ) x))=(q) (gradingEvenPart (Γ) x) := by
    have he : (τ) g (Γ)=(Γ) := c.internalTensorGrading_equivariant hunit d g
    have hx' := (J).quotientStarHom_eq_zero.mpr hx
    rw [map_sub] at hx'
    rw [map_gradingEvenPart ((τ) g),he,map_gradingEvenPart (q),map_gradingEvenPart (q),sub_eq_zero.mp hx']
  have hA' (K : (M).adjointable) (hK : K.val ∈ (M).compactOperators) : (q) L*(q) ((amp) K)=0 := by
    have hZ : (q) m*(q) ((amp) K)=0 := by
      simpa only [map_mul] using (J).quotientStarHom_eq_zero.mpr (hA K hK)
    let K' := d.grading*K*d.grading
    have hK' : K'.val ∈ (M).compactOperators := ((M).mem_compactIdeal _).mp
      ((M).compactIdeal.mul_mem_right _ _ ((M).compactIdeal.mul_mem_left _ _ (((M).mem_compactIdeal _).mpr hK)))
    have hZ' : (q) m*(q) ((amp) K')=0 := by
      simpa only [map_mul] using (J).quotientStarHom_eq_zero.mpr (hA K' hK')
    have hShift : (q) (Γ)*(q) ((amp) K)=(q) ((amp) K')*(q) (Γ) := by
      rw [← map_mul (q) (Γ) ((amp) K),← map_mul (q) ((amp) K') (Γ)]
      exact congrArg (q) (c.internalGrading_amplification_shift hunit d K)
    have hTerm : ((q) (Γ)*(q) m*(q) (Γ))*(q) ((amp) K)=0 := by
      calc
        _ = ((q) (Γ)*(q) m)*((q) (Γ)*(q) ((amp) K)) := mul_assoc _ _ _
        _ = ((q) (Γ)*((q) m*(q) ((amp) K')))*(q) (Γ) := by rw [hShift]; noncomm_ring
        _ = _ := by rw [hZ',mul_zero,zero_mul]
    change (q) (gradingEvenPart (Γ) m)*(q) ((amp) K)=0
    rw [map_gradingEvenPart,gradingEvenPart,smul_mul_assoc,add_mul,hZ,hTerm,add_zero]
    exact smul_zero (1/2 : ℝ)
  have hB' (x : D) (hx : x ∈ c.tensorConnectionDefects hunit d Q) : (q) N*(q) x=0 := by
    obtain ⟨s,hs⟩ := c.defect_tensorGrading_graded hunit d Q hOdd hx
    have hs' : (q) (Γ)*(q) x=gradedSign s ((q) x*(q) (Γ)) := by
      cases s <;> simpa only [gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg] using congrArg (q) hs
    have hZ : (q) n*(q) x=0 := by simpa only [map_mul] using (J).quotientStarHom_eq_zero.mpr (hB x hx)
    change (q) (gradingEvenPart (Γ) n)*(q) x=0
    rw [map_gradingEvenPart]
    exact gradingEvenPart_mul_eq_zero s hs' hZ
  have hComm (x : D) (s : Bool) (hx : (Γ)*x=gradedSign s (x*(Γ)))
      (h : n*x-x*n ∈ (T).compactIdeal) : Commute ((q) N) ((q) x) := by
    have hx' : (q) (Γ)*(q) x=gradedSign s ((q) x*(q) (Γ)) := by
      cases s <;> simpa only [gradedSign,ite_true,ite_false,Bool.false_eq_true,map_mul,map_neg] using congrArg (q) hx
    have h' := (J).quotientStarHom_eq_zero.mpr h
    rw [map_sub,map_mul,map_mul] at h'
    change Commute ((q) (gradingEvenPart (Γ) n)) ((q) x)
    rw [map_gradingEvenPart]
    exact gradingEvenPart_commutesWith s hx' (sub_eq_zero.mp h')
  have hLc (x : D) (h : Commute ((q) N) ((q) x)) : Commute ((q) L) ((q) x) := by
    have he : (q) L=1-(q) N := eq_sub_of_add_eq (by rw [← map_add,hSum,map_one])
    rw [he]
    exact (Commute.one_left _).sub_left h
  have hNP : Commute ((q) N) ((q) (P)) := hComm (P) true (c.internalTensorFirstOperator_odd hunit d) hP'
  have hNQ : Commute ((q) N) ((q) Q) := hComm Q true hOdd hQ'
  have hNπ (a : A) : Commute ((q) N) ((q) ((π) a)) :=
    hComm ((π) a) false (c.internalTensorRepresentation_even hunit d a).eq (hπ a)
  have hCont (x : D) (hx : Continuous fun g : G => (τ) g x) :
      Continuous (fun g : G => (τ) g (gradingEvenPart (Γ) x)) := by
    have hΓc : Continuous (fun _ : G => (Γ)) := continuous_const
    have hΓxΓ : Continuous (fun g : G => (Γ)*((τ) g x)*(Γ)) := (hΓc.mul hx).mul hΓc
    have h : Continuous (fun g : G => gradingEvenPart (Γ) ((τ) g x)) :=
      (hx.add hΓxΓ).const_smul (1/2 : ℝ)
    refine h.congr (fun g => ?_)
    change gradingEvenPart (Γ) ((τ) g x)=(τ) g (gradingEvenPart (Γ) x)
    rw [map_gradingEvenPart,show (τ) g (Γ)=(Γ) from c.internalTensorGrading_equivariant hunit d g]
  refine ⟨{
    m := L
    n := N
    m_nonneg := gradingEvenPart_nonneg hΓ hm
    n_nonneg := gradingEvenPart_nonneg hΓ hn
    sum_eq_one := hSum
    m_grade := gradingEvenPart_commute (Γ) m hΓ₂
    n_grade := gradingEvenPart_commute (Γ) n hΓ₂
    m_first := hLc _ hNP
    n_first := hNP
    m_second := hLc _ hNQ
    n_second := hNQ
    m_left := fun a => hLc _ (hNπ a)
    n_left := hNπ
    m_equivariant := fun g => heq m g (hEq g).1
    n_equivariant := fun g => heq n g (hEq g).2
    m_amplifiedCompact := fun x ⟨K,hK,hx⟩ => hx ▸ hA' K hK
    first_commutator := fun a => ?_
    second_commutator := fun a => ?_
    first_square := fun a => ?_
    second_square := fun a => ?_
    mixed_anticommutator := hB' _ (Or.inl (Or.inl (Or.inr rfl)))
    first_equivariance := fun g a => ?_
    second_equivariance := fun g a => ?_ },rfl,rfl,hCont m hMCont,hCont n hNCont⟩
  · let K := d.operator*d.adjointableRepresentation a-d.adjointableRepresentation a*d.operator
    have hK : K.val ∈ (M).compactOperators := d.compact_commutator a
    simpa only [K,map_mul,map_sub,c.internalTensorRepresentation_eq_amplification hunit d] using hA' K hK
  · simpa only [map_mul,map_sub] using hB' _ (Or.inr (Set.mem_range_self a))
  · let K := (d.operator*d.operator-1)*d.adjointableRepresentation a
    have hK : K.val ∈ (M).compactOperators := d.compact_square a
    simpa only [K,map_mul,map_sub,map_one,c.internalTensorRepresentation_eq_amplification hunit d] using hA' K hK
  · have hx : Q*Q-1 ∈ c.tensorConnectionDefects hunit d Q :=
      Or.inl (Or.inl (Set.mem_insert _ _))
    have hmap : (q) (Q*Q-1)=(q) Q*(q) Q-1 :=
      (map_sub (q) (Q*Q) 1).trans
        (congrArg₂ (fun x y : (J).Quotient => x-y) (map_mul (q) Q Q) (map_one (q)))
    have h : (q) N*((q) Q*(q) Q-1)=0 := by
      rw [← hmap]
      exact hB' _ hx
    exact (mul_assoc _ _ _).symm.trans ((congrArg (·*(q) ((π) a)) h).trans (zero_mul _))
  · let translatedFirst := d.E.translate g d.operator
    let representedCoefficient := d.adjointableRepresentation a
    let K := (translatedFirst-d.operator)*representedCoefficient
    have hK : K.val ∈ (M).compactOperators := d.compact_equivariance g a
    have he : (τ) g (P)=(amp) translatedFirst :=
      c.completedAmplification_translate_adjointable hunit d.E g d.operator
    have he' : (amp) K=((τ) g (P)-P)*(π) a := by
      calc
        _ = (amp) (translatedFirst-d.operator)*(amp) representedCoefficient :=
          map_mul (amp) (translatedFirst-d.operator) representedCoefficient
        _ = ((amp) translatedFirst-P)*(amp) representedCoefficient :=
          congrArg (fun x : D => x*(amp) representedCoefficient) (map_sub (amp) translatedFirst d.operator)
        _ = _ := congrArg₂ (fun x y : D => (x-P)*y) he.symm
          (c.internalTensorRepresentation_eq_amplification hunit d a).symm
    have hmap : (q) ((amp) K)=((q) ((τ) g (P))-(q) (P))*(q) ((π) a) := by
      calc
        _ = (q) (((τ) g (P)-P)*(π) a) := congrArg (q) he'
        _ = (q) ((τ) g (P)-P)*(q) ((π) a) :=
          map_mul (q) ((τ) g (P)-P) ((π) a)
        _ = _ := congrArg (fun x : (J).Quotient => x*(q) ((π) a)) (map_sub (q) ((τ) g (P)) (P))
    exact (congrArg ((q) L * ·) hmap).symm.trans (hA' K hK)
  · have hx : (τ) g Q-Q ∈ c.tensorConnectionDefects hunit d Q :=
      Or.inl (Or.inr (Set.mem_range_self (f := fun u : G => (τ) u Q-Q) g))
    have h : (q) N*((q) ((τ) g Q)-(q) Q)=0 := by
      exact (congrArg ((q) N * ·) (map_sub (q) ((τ) g Q) Q)).symm.trans (hB' _ hx)
    exact (mul_assoc _ _ _).symm.trans ((congrArg (·*(q) ((π) a)) h).trans (zero_mul _))

include μ in
theorem exists_haarTensorProductPartitionWithContinuity [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (Q : D) (hConn : c.IsTensorConnection hunit d Q) (hQ : IsSelfAdjoint Q) (hOdd : (Γ)*Q=-(Q*(Γ)))
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) (hP : IsSelfAdjoint d.operator)
    (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    ∃ w : InternalTensorProductPartition c hunit d Q,
      Continuous (fun g : G => (τ) g w.m) ∧ Continuous (fun g : G => (τ) g w.n) := by
  obtain ⟨m,n,hm,hn,hOne,hMCont,hNCont,hEq,hA,hB,hP',hQ',hπ⟩ :=
    c.exists_haarTensorProductWeights hunit d μ Q hConn hQ hQC hP hPC
  obtain ⟨w,_,_,hwM,hwN⟩ := c.tensorProductPartitionOfWeights hunit d Q hOdd m n hm hn hOne
    hMCont hNCont hEq hA hB hP' hQ' hπ
  exact ⟨w,hwM,hwN⟩

include μ in
theorem exists_haarTensorProductPartition [SeparableSpace A] [SeparableSpace (M).V] [SeparableSpace (T).V]
    (Q : D) (hConn : c.IsTensorConnection hunit d Q) (hQ : IsSelfAdjoint Q) (hOdd : (Γ)*Q=-(Q*(Γ)))
    (hQC : Q ∈ (ET).normContinuousEndomorphisms) (hP : IsSelfAdjoint d.operator)
    (hPC : d.operator ∈ d.E.normContinuousEndomorphisms) :
    Nonempty (InternalTensorProductPartition c hunit d Q) := by
  obtain ⟨w,_,_⟩ := c.exists_haarTensorProductPartitionWithContinuity hunit d μ Q hConn hQ hOdd hQC hP hPC
  exact ⟨w⟩

end Bost.Analytic.KasparovCycle
