module

public import Bost.KK.Associativity.TwoIdealSelection
public import Bost.KK.Existence.ComplexifyHom
public import Bost.KK.Existence.CanonicalComplexificationSeparable

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Existence Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} [β.PreservesStar] (E : EquivariantHilbertModule β) [E.StronglyContinuous] [SeparableSpace E.hilbert.V]

local instance realSelectionRealSpace : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance realSelectionTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance realSelectionStar : StarModule ℝ B := starModule_real (𝕜 := 𝕜)
local instance realSelectionScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance realSelectionScalarComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance realSelectionCStar : Fact (IsCStar ℝ B) := ⟨isCStar_real (Fact.out : IsCStar 𝕜 B)⟩
local instance realSelectionOrder : PartialOrder (Cx B) := CStarAlgebra.spectralOrder _
local instance realSelectionStarOrder : StarOrderedRing (Cx B) := CStarAlgebra.spectralOrderedRing _


local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "EC" => complexEquivariant E
local notation "MC" => EquivariantHilbertModule.hilbert EC
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom (M)
local notation "Re" => reComplexAdjointable (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "N" => EquivariantHilbertModule.NormContinuousEndomorphismAlgebra (EC)
local notation "η" => EquivariantHilbertModule.normContinuousEndomorphismAction EC
local notation "ι" => EquivariantHilbertModule.normContinuousEndomorphismsInclusion EC


local instance realSelectionDCOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance realSelectionDCStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _

abbrev realSelectionQuotient (x : D) : (J).Quotient := (q) (canonicalToComplex E x)

abbrev realSelectionQuotientStar (x : D) : (J).Quotient := star (realSelectionQuotient E x)

abbrev realSelectionAnnihilates (x : D) (y : (J).Quotient) : Prop := realSelectionQuotientStar E x*y=0

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [E.StronglyContinuous] [SeparableSpace E.hilbert.V] in
theorem realTwoIdealWeights_of_complex (F V S : Set D) (mc nc : DC) (hm : 0 ≤ mc) (hn : 0 ≤ nc) (hsum : mc+nc=1)
    (hmC : Continuous fun g : G => (EC).translate g mc) (hnC : Continuous fun g : G => (EC).translate g nc)
    (hEq : ∀ g, (EC).translate g mc-mc ∈ (MC).compactIdeal ∧ (EC).translate g nc-nc ∈ (MC).compactIdeal)
    (hA : ∀ x ∈ F, mc*(Cplx) x ∈ (MC).compactIdeal) (hB : ∀ x ∈ S, nc*(Cplx) x ∈ (MC).compactIdeal)
    (hCom : ∀ x ∈ V, nc*(Cplx) x-(Cplx) x*nc ∈ (MC).compactIdeal) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, (E.translate g m-m).val ∈ (M).compactOperators ∧ (E.translate g n-n).val ∈ (M).compactOperators) ∧
      (∀ x ∈ F, (m*x).val ∈ (M).compactOperators) ∧ (∀ x ∈ S, (n*x).val ∈ (M).compactOperators) ∧
      (∀ x ∈ V, (n*x-x*n).val ∈ (M).compactOperators) := by
  let m := (Re) mc
  let n := (Re) nc
  have hS : m+n=1 := (reComplexAdjointable_add (M) mc nc).symm.trans
    ((congrArg (Re) hsum).trans (reComplexAdjointable_one (M)))
  have hm' : Continuous fun g : G => E.translate g m :=
    ((reComplexAdjointable_continuous (M)).comp hmC).congr fun g => reComplexAdjointable_translate E g mc
  have hn' : Continuous fun g : G => E.translate g n :=
    ((reComplexAdjointable_continuous (M)).comp hnC).congr fun g => reComplexAdjointable_translate E g nc
  have hReal (x : DC) (hx : x ∈ (MC).compactIdeal) : ((Re) x).val ∈ (M).compactOperators :=
    reComplexAdjointable_mem_compact (M) x (((MC).mem_compactIdeal _).mp hx)
  refine ⟨m,n,reComplexAdjointable_pos (M) mc hm,reComplexAdjointable_pos (M) nc hn,hS,hm',hn',?_,?_,?_,?_⟩
  · intro g
    have h (a : DC) (ha : (EC).translate g a-a ∈ (MC).compactIdeal) :
        (E.translate g ((Re) a)-(Re) a).val ∈ (M).compactOperators := by
      have hh := hReal _ ha
      rwa [reComplexAdjointable_sub,reComplexAdjointable_translate] at hh
    exact ⟨h mc (hEq g).1,h nc (hEq g).2⟩
  · intro x hx
    have hh := hReal _ (hA x hx)
    rwa [reComplexAdjointable_mul_right] at hh
  · intro x hx
    have hh := hReal _ (hB x hx)
    rwa [reComplexAdjointable_mul_right] at hh
  · intro x hx
    have hh := hReal _ (hCom x hx)
    rwa [reComplexAdjointable_sub,reComplexAdjointable_mul_right,reComplexAdjointable_mul_left] at hh

omit [T2Space G] in
theorem exists_realTwoIdealWeights (μ : Measure G) [IsHaarMeasure μ] (K L : ClosedRightIdeal (J).Quotient)
    (hK : ∀ g (x : N), (q) ((ι) x) ∈ K.submodule → (q) ((ι) ((η) g x)) ∈ K.submodule)
    (hL : ∀ g (x : N), (q) ((ι) x) ∈ L.submodule → (q) ((ι) ((η) g x)) ∈ L.submodule)
    (F V S : Set D) (hF : IsSeparable F) (hV : IsSeparable V) (hS : IsSeparable S)
    (hFn : F.Nonempty) (hVn : V.Nonempty) (hSn : S.Nonempty)
    (hFC : ∀ x ∈ F, Continuous fun g : G => E.translate g x)
    (hVC : ∀ x ∈ V, Continuous fun g : G => E.translate g x)
    (hSC : ∀ x ∈ S, Continuous fun g : G => E.translate g x)
    (hFJ : ∀ x ∈ F, realSelectionQuotient E x ∈ K.submodule ∧ realSelectionQuotientStar E x ∈ K.submodule)
    (hFNorm : ∀ x ∈ F, realSelectionQuotient E x ∈ L.normalizer)
    (hVNorm : ∀ x ∈ V, realSelectionQuotient E x ∈ K.normalizer ∧ realSelectionQuotient E x ∈ L.normalizer)
    (hSAnn : ∀ x ∈ S, ∀ y ∈ K.submodule, realSelectionAnnihilates E x y) :
    ∃ m n : D, IsPos m ∧ IsPos n ∧ m+n=1 ∧
      Continuous (fun g : G => E.translate g m) ∧ Continuous (fun g : G => E.translate g n) ∧
      (∀ g, (E.translate g m-m).val ∈ (M).compactOperators ∧ (E.translate g n-n).val ∈ (M).compactOperators) ∧
      (∀ x ∈ F, (m*x).val ∈ (M).compactOperators) ∧ (∀ x ∈ S, (n*x).val ∈ (M).compactOperators) ∧
      (∀ x ∈ V, (n*x-x*n).val ∈ (M).compactOperators) := by
  let : (EC).StronglyContinuous := complexEquivariant_stronglyContinuous E
  let : SeparableSpace (EC).hilbert.V := separableSpace_complexEquivariant E
  let FC := (Cplx) '' F
  let VC := (Cplx) '' V
  let SC := (Cplx) '' S
  have hContinuous (x : D) (hx : Continuous fun g : G => E.translate g x) :
      (Cplx) x ∈ (EC).normContinuousEndomorphisms :=
    ((complexifyAdjointableHom_continuous (M)).comp hx).congr fun g => complexifyAdjointableHom_translate E g x
  obtain ⟨mc,nc,hm,hn,hsum,hmC,hnC,hEq,hA,hB,hCom⟩ :=
    exists_twoIdealWeights (EC) μ K L hK hL FC VC SC
      (hF.image (complexifyAdjointableHom_continuous (M)))
      (hV.image (complexifyAdjointableHom_continuous (M)))
      (hS.image (complexifyAdjointableHom_continuous (M)))
      (hFn.image (Cplx)) (hVn.image (Cplx)) (hSn.image (Cplx))
      (by rintro _ ⟨x,hx,rfl⟩; exact hContinuous x (hFC x hx))
      (by rintro _ ⟨x,hx,rfl⟩; exact hContinuous x (hVC x hx))
      (by rintro _ ⟨x,hx,rfl⟩; exact hContinuous x (hSC x hx))
      (by rintro _ ⟨x,hx,rfl⟩; exact hFJ x hx)
      (by rintro _ ⟨x,hx,rfl⟩; exact hFNorm x hx)
      (by rintro _ ⟨x,hx,rfl⟩; exact hVNorm x hx)
      (by rintro _ ⟨x,hx,rfl⟩; exact hSAnn x hx)
  exact realTwoIdealWeights_of_complex E F V S mc nc hm hn hsum hmC hnC hEq
    (fun x hx => hA _ ⟨x,hx,rfl⟩) (fun x hx => hB _ ⟨x,hx,rfl⟩) (fun x hx => hCom _ ⟨x,hx,rfl⟩)

end Bost.KK.Associativity
