module

public import Bost.KK.Existence.GenericWeightData
public import Bost.KK.Existence.ConnectionWeights
public import Bost.KK.Existence.ConnectionTransport

@[expose] public noncomputable section

namespace Bost.Analytic.KasparovCycle


open Bost.KK.Existence Bost.KK.Uniqueness Bost.KK.RealCStar Bost.Statement
open MeasureTheory MeasureTheory.Measure TopologicalSpace ContinuousLinearMap

theorem mapped_connection_defect {G I A X Y L : Type*} [Group G] [NormedRing X] [NormedAlgebra ℝ X] [StarRing X]
    [Ring Y] [Algebra ℝ Y] [StarRing Y] [CStarAlgebra L] [NormedAlgebra ℝ L]
    (f : Y →⋆ₐ[ℝ] L) (φ : X →⋆ₐ[ℝ] Y) (Γ P : X) (σ : G → Y → Y) (Q : I → Y) (π : A → X) (s : A → A) (x : L)
    (hx : x ∈ Bost.KK.Existence.connectionAnnihilator (f.comp φ) Γ (fun z : G × I => f (σ z.1 (Q z.2))))
    (hσ : ∀ i, σ 1 (Q i)=Q i) (hσs : ∀ g i, star (σ g (Q i))=σ g (Q i)) (hQ : ∀ i, star (Q i)=Q i)
    (hP : star P=P) (hodd : Γ*P=-(P*Γ)) (hπ : ∀ a, star (π a)=π (s a)) (heven : ∀ a, Γ*π a=π a*Γ)
    (z : Y) (hz : z ∈ (⋃ i, ({Q i*Q i-1,φ P*Q i+Q i*φ P} : Set Y) ∪ Set.range (fun g : G => σ g (Q i)-Q i) ∪
      Set.range (fun a : A => Q i*φ (π a)-φ (π a)*Q i)) ∪ Set.range (fun p : I × I => Q p.1-Q p.2)) :
    f (star z)*x=0 := by
  obtain ⟨hSq,hDiff,hComm⟩ := connectionAnn_defects (f.comp φ) Γ (fun z : G × I => f (σ z.1 (Q z.2))) x hx
  rcases hz with hz|hz
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    rcases hi with (hi|hi)|hi
    · rcases Set.mem_insert_iff.mp hi with hi|hi
      · have h := hSq (1,i)
        rw [hσ] at h
        rw [hi,star_sub,star_mul,hQ,star_one,map_sub,map_mul,map_one]
        exact h
      · rw [Set.mem_singleton_iff] at hi
        have h := hComm (1,i) true P (by simpa only [Bost.KK.Existence.gradedSign,ite_true] using hodd)
        simp only [Bost.KK.Existence.gradedConnectionCommutator,Bost.KK.Existence.gradedSign,ite_true,sub_neg_eq_add,
          StarAlgHom.comp_apply,hσ] at h
        rw [hi,star_add,star_mul,star_mul,hQ,← map_star φ,hP,map_add,map_mul,map_mul]
        exact h
    · obtain ⟨g,rfl⟩ := hi
      have h := hDiff (g,i) (1,i)
      rw [hσ] at h
      change f (star (σ g (Q i)-Q i))*x=0
      rw [star_sub,hσs,hQ,map_sub]
      exact h
    · obtain ⟨a,rfl⟩ := hi
      have h := hComm (1,i) false (π (s a)) (by
        simpa only [Bost.KK.Existence.gradedSign,Bool.false_eq_true,ite_false] using heven (s a))
      simp only [Bost.KK.Existence.gradedConnectionCommutator,Bost.KK.Existence.gradedSign,Bool.false_eq_true,ite_false,
        StarAlgHom.comp_apply,hσ] at h
      change f (star (Q i*φ (π a)-φ (π a)*Q i))*x=0
      rw [star_sub,star_mul,star_mul,hQ,← map_star φ,hπ,map_sub,map_mul,map_mul,← neg_sub,neg_mul,h,neg_zero]
  · obtain ⟨⟨i,j⟩,rfl⟩ := hz
    have h := hDiff (1,i) (1,j)
    simp only [hσ] at h
    change f (star (Q i-Q j))*x=0
    rw [star_sub,hQ,hQ,map_sub]
    exact h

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

local instance genericWeightLemmas_weightsSourceReal : NormedAlgebra ℝ (M).adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _
attribute [local instance] cfDataReal cfDataRing cfDataStarSymbol cfDataTopology cfDataAlgebra cfDataDStar
  cfDataComplexReal cfDataComplexRing cfDataComplexNonUnitalRing cfDataComplexStarRing cfDataComplexStarSymbol
  cfDataComplexTopology cfDataComplexAlgebra cfDataComplexModule cfDataComplexSMulComm cfDataComplexTower
  cfDataComplexTopologicalRing cfDataComplexContinuousStar cfDataOrder cfDataStarOrder
local instance genericWeightLemmas_quotientCStar : CStarAlgebra (J).Quotient := OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (J)


local notation "φ" => genericComplexAmp d E₀ EC₀ amp₀ H
local notation "σ" => d.E.realConjugation
local notation "τ" => EquivariantHilbertModule.conjugationStarAlgHom (EC)
variable (Q : I → E₀.hilbert.adjointable)
local notation "QC" => fun i => (Cplx) (Q i)
local notation "ψ" => familyConnectionMap (G := G) (C := C') («D» := HilbertModule.adjointable (M)) (EC) (φ)
local notation "Jc" => familyCalkinIdeal (G := G) (C := C') («D» := HilbertModule.adjointable (M)) (I := I) (EC) (φ) d.grading (QC)

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [E₀.StronglyContinuous] [d.E.StronglyContinuous] in
theorem genericComplexAmp_compact_annihilator (hSquare : ∀ (g : G) (i : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)*(E).translate g (Q i)-1)*(amp) U).val ∈ (T).compactOperators)
    (hDiff : ∀ (g h : G) (i j : I) (U : (M).adjointable), U.val ∈ (M).compactOperators →
      (((E).translate g (Q i)-(E).translate h (Q j))*(amp) U).val ∈ (T).compactOperators)
    (hComm : ∀ (g : G) (i : I) (R : (M).adjointable) (s : Bool), d.grading*R=Bost.KK.Existence.gradedSign s (R*d.grading) →
      ∀ U : (M).adjointable, U.val ∈ (M).compactOperators →
        (Bost.KK.Existence.gradedConnectionCommutator s ((E).translate g (Q i)) ((amp) R)*(amp) U).val ∈ (T).compactOperators) (S : (M).adjointable) (hS : S.val ∈ (M).compactOperators) :
    (q) ((Cplx) ((amp) S)) ∈ (Jc).submodule := by
  let : NormedAlgebra ℝ (J).Quotient := familyCalkinRealAlgebra (EC)
  let : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : D →⋆ₐ[ℝ] (J).Quotient := ((q).restrictScalars ℝ).comp (Cplx)
  let φ₀ : (M).adjointable →⋆ₐ[ℝ] D := genericRealAmp d E₀ amp₀
  let Q₀ (z : G × I) := (E).translate z.1 (Q z.2)
  have hMap : (ψ)=f.comp φ₀ := DFunLike.ext _ _ (fun _ => rfl)
  have hFun : familyConnection (G := G) (C := C') (I := I) (EC) (QC) = fun z => f (Q₀ z) := by
    funext z
    change (q) ((EC).translate z.1 ((Cplx) (Q z.2)))=(q) ((Cplx) ((E).translate z.1 (Q z.2)))
    exact congrArg (q) (H.complex_translate z.1 (Q z.2)).symm
  change f (φ₀ S) ∈ Bost.KK.Existence.connectionAnnihilator (ψ) d.grading (familyConnection (EC) (QC))
  rw [hMap,hFun]
  apply mapped_connection_annihilator f φ₀ d.grading Q₀ S
  · intro z U
    exact (H.quotient_eq_zero _).mpr (hSquare z.1 z.2 (U*S) ((M).adjointable_mul_mem_compact U hS))
  · intro z w U
    exact (H.quotient_eq_zero _).mpr (hDiff z.1 w.1 z.2 w.2 (U*S) ((M).adjointable_mul_mem_compact U hS))
  · intro z o R U hR
    exact (H.quotient_eq_zero _).mpr (hComm z.1 z.2 R o hR (U*S) ((M).adjointable_mul_mem_compact U hS))


omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [E₀.StronglyContinuous] [d.E.StronglyContinuous] in
theorem genericConnectionDefect_annihilator (hQ : ∀ i, star (Q i)=Q i) (hP : star d.operator=d.operator)
    (x : (J).Quotient) (hx : x ∈ (Jc).submodule) (z : D) (hz : z ∈ genericConnectionDefectSet d E₀ amp₀ Q) :
    (q) ((Cplx) (star z))*x=0 := by
  let : NormedAlgebra ℝ (J).Quotient := familyCalkinRealAlgebra (EC)
  let : IsScalarTower ℝ ℂ (J).Quotient := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let f : D →⋆ₐ[ℝ] (J).Quotient := ((q).restrictScalars ℝ).comp (Cplx)
  let φ₀ : (M).adjointable →⋆ₐ[ℝ] D := genericRealAmp d E₀ amp₀
  have hFun : familyConnection (G := G) (C := C') (I := I) (EC) (QC) = fun z => f ((E).translate z.1 (Q z.2)) := by
    funext z
    exact congrArg (q) (H.complex_translate z.1 (Q z.2)).symm
  have hx' : x ∈ Bost.KK.Existence.connectionAnnihilator (f.comp φ₀) d.grading
      (fun z : G × I => f ((E).translate z.1 (Q z.2))) := by
    rw [← hFun]
    exact hx
  exact mapped_connection_defect f φ₀ d.grading d.operator (fun g S => (E).translate g S) Q (repAdj d) star x hx'
    (fun i => (E).realConjugation_one _) (fun g i => by rw [← (E).translate_star_generic,hQ]) hQ hP d.operator_odd
    (repAdj_star d) (fun a => Subtype.ext (d.representation_even a)) z hz

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [α.StronglyContinuous] [E₀.StronglyContinuous] [d.E.StronglyContinuous] in
theorem genericConnectionDefectSet_separable [Finite I] [SeparableSpace A] (haC : Continuous (amp)) (hQ : ∀ i, Continuous fun g : G => (E).translate g (Q i)) :
    IsSeparable (genericConnectionDefectSet d E₀ amp₀ Q) := by
  have hπ : Continuous (π) := haC.comp (genericRepresentationAdj_continuous d)
  apply IsSeparable.union
  · apply IsSeparable.iUnion
    intro i
    exact (((Set.finite_singleton (P*Q i+Q i*P)).insert (Q i*Q i-1)).isSeparable.union
      (isSeparable_range ((hQ i).sub continuous_const))).union
      (isSeparable_range ((continuous_const.mul hπ).sub (hπ.mul continuous_const)))
  · exact (Set.finite_range _).isSeparable

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CStarRing A] [StarModule 𝕜 A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] [PartialOrder C'] [StarOrderedRing C'] [α.PreservesStar] [β.PreservesStar] [γ.PreservesStar] [E₀.StronglyContinuous] [d.E.StronglyContinuous] in
theorem genericConnectionDefectSet_normContinuous (haC : Continuous (amp)) (ha : ∀ (g : G) S, (E).translate g ((amp) S)=(amp) (d.E.translate g S)) (hP : Continuous fun g : G => d.E.translate g d.operator)
    (hQ : ∀ i, Continuous fun g : G => (E).translate g (Q i)) (z : D) (hz : z ∈ genericConnectionDefectSet d E₀ amp₀ Q) :
    (Cplx) z ∈ (EC).normContinuousEndomorphisms := by
  let L := (EC).normContinuousEndomorphisms
  have hPC : (Cplx) (P) ∈ L := genericComplexAmp_orbit d E₀ EC₀ amp₀ H haC ha d.operator hP
  have hQC (i : I) : (Cplx) (Q i) ∈ L :=
    (H.continuous_complex.comp (hQ i)).congr (fun g => H.complex_translate g (Q i))
  have hπC (a : A) : (Cplx) ((π) a) ∈ L := genericComplexAmp_orbit d E₀ EC₀ amp₀ H haC ha (repAdj d a)
    (((genericRepresentationAdj_continuous d).comp (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)).congr
      (fun g => (show d.E.translate g (repAdj d a)=repAdj d (α g a) from Subtype.ext (d.representation_equivariant g a)).symm))
  rcases hz with hz|hz
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    rcases hi with (hi|hi)|hi
    · rcases Set.mem_insert_iff.mp hi with rfl|hh
      · rw [map_sub,map_mul,map_one]
        exact L.sub_mem (L.mul_mem (hQC i) (hQC i)) L.one_mem
      · rw [Set.mem_singleton_iff] at hh
        rw [hh,map_add,map_mul,map_mul]
        exact L.add_mem (L.mul_mem hPC (hQC i)) (L.mul_mem (hQC i) hPC)
    · obtain ⟨g,rfl⟩ := hi
      have ht : (EC).translate g ((Cplx) (Q i)) ∈ L := by
        exact ((hQC i).comp (continuous_id.mul continuous_const)).congr (fun h => (EC).adjointableTranslate_assoc h g _)
      rw [map_sub,H.complex_translate]
      exact L.sub_mem ht (hQC i)
    · obtain ⟨a,rfl⟩ := hi
      rw [map_sub,map_mul,map_mul]
      exact L.sub_mem (L.mul_mem (hQC i) (hπC a)) (L.mul_mem (hπC a) (hQC i))
  · obtain ⟨⟨i,j⟩,rfl⟩ := hz
    rw [map_sub]
    exact L.sub_mem (hQC i) (hQC j)


end Bost.Analytic.KasparovCycle
