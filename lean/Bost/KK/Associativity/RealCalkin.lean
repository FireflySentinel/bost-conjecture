module

public import Bost.KK.Associativity.CalkinInstances
public import Bost.KK.Associativity.CalkinConjugation
public import Bost.KK.Existence.RealFunctionalCalculus
public import Bost.KK.Existence.RealProductAssembly

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Existence Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure
  TopologicalSpace
open scoped CStarAlgebra

section NegativePart

variable {P R : Type*} [CStarAlgebra P] [PartialOrder P] [StarOrderedRing P]
  [CStarAlgebra R] [PartialOrder R] [StarOrderedRing R]

omit [PartialOrder P] [StarOrderedRing P] [PartialOrder R] [StarOrderedRing R] in
theorem map_negPart_of_selfAdjoint (φ : P →⋆ₐ[ℂ] R) (x : P) (hx : IsSelfAdjoint x) :
    φ x⁻=(φ x)⁻ := by
  rw [CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp),CFC.negPart_def,cfcₙ_eq_cfc (hf0 := by simp)]
  exact φ.map_cfc _ _ (ha := hx) (hφa := hx.map φ)

theorem continuous_negPart_of_selfAdjoint {I : Type*} [TopologicalSpace I] (x : I → P)
    (hx : Continuous x) (hSA : ∀ i, IsSelfAdjoint (x i)) : Continuous fun i => (x i)⁻ := by
  apply (((CFC.continuous_abs.comp hx).sub hx).const_smul (1/2 : ℝ)).congr
  intro i
  change (1/2 : ℝ) • (CFC.abs (x i)-x i)=_
  rw [CFC.abs_sub_self _ (hSA i),two_nsmul,← two_smul ℝ,smul_smul]
  norm_num

omit [PartialOrder P] [StarOrderedRing P] in
theorem negPart_transport {D : Type*} (f : D → P) (r : P → D) (a : D → D)
    (b : P →⋆ₐ[ℂ] P) (x : D) (hx : IsSelfAdjoint (f x))
    (h₁ : r (b ((f x)⁻))=a (r ((f x)⁻))) (h₂ : f (a x)=b (f x)) :
    a (r ((f x)⁻))=r ((f (a x))⁻) := by
  rw [← h₁,map_negPart_of_selfAdjoint b _ hx,h₂]

end NegativePart

def realComplexCompose {U V W : Type*} [Ring U] [StarRing U] [Algebra ℝ U]
    [Ring V] [StarRing V] [Algebra ℝ V] [Algebra ℂ V] [IsScalarTower ℝ ℂ V]
    [Ring W] [StarRing W] [Algebra ℝ W] [Algebra ℂ W] [IsScalarTower ℝ ℂ W]
    (f : U →⋆ₐ[ℝ] V) (g : V →⋆ₐ[ℂ] W) : U →⋆ₐ[ℝ] W :=
  (g.restrictScalars ℝ).comp f

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β)

attribute [local instance] calkinRealSpace calkinTower calkinStar calkinScalarTower calkinScalarComm
  calkinCStar calkinOrder calkinStarOrder calkinDReal calkinDAlgebra calkinDStar calkinDCCStar calkinDCReal
  calkinDCAlgebra calkinDCSMul calkinDCTower calkinDCOrder calkinDCStarOrder calkinDCNeg calkinQCStar
  calkinQNeg calkinQReal calkinQAlgebra calkinQSMul calkinQTower calkinQOrder calkinQStarOrder

local notation "M" => E.hilbert
local notation "D" => HilbertModule.adjointable (M)
local notation "EC" => complexEquivariant E
local notation "MC" => complexHilbert (M)
local notation "DC" => HilbertModule.adjointable (MC)
local notation "Cplx" => complexifyAdjointableHom (M)
local notation "Re" => reComplexAdjointable (M)
local notation "J" => HilbertModule.compactClosedStarIdeal (MC)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)

def realCalkinHom : D →⋆ₐ[ℝ] (J).Quotient :=
  realComplexCompose (U := D) (V := DC) (W := (J).Quotient) (Cplx) (q)

local notation "Q" => realCalkinHom E

theorem realCalkinHom_apply (x : D) : (Q) x=(q) ((Cplx) x) := rfl

theorem realCalkin_nonneg (x : D) (hx : IsPos x) : 0 ≤ (Q) x := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

theorem realCalkin_eq_zero (x : D) : (Q) x=0 ↔ x.val ∈ (M).compactOperators :=
  complexQuotient_eq_zero (M) x

def realNegPart (x : D) : D := (Re) (((Cplx) x)⁻)

theorem realNegPart_continuous {I : Type*} [TopologicalSpace I] (x : I → D) (hC : Continuous x)
    (hSA : ∀ i, IsSelfAdjoint (x i)) : Continuous (fun i => realNegPart E (x i)) := by
  exact (reComplexAdjointable_continuous (M)).comp
    (continuous_negPart_of_selfAdjoint ((Cplx) ∘ x) ((complexifyAdjointableHom_continuous (M)).comp hC)
      (fun i => (hSA i).map (Cplx)))

theorem realCalkin_negPart (x : D) (hx : IsSelfAdjoint x) :
    (Q) (realNegPart E x)=((Q) x)⁻ := by
  have hmem : ((Cplx) x) ∈ complexifiedRealImage (M) := ⟨x,rfl⟩
  have hRe : (Cplx) ((Re) (((Cplx) x)⁻))=((Cplx) x)⁻ :=
    (mem_complexifiedRealImage_iff (M) _).mp (complexifiedRealImage_negPart (M) hmem)
  rw [realCalkinHom_apply,realCalkinHom_apply]
  exact (congrArg (q) hRe).trans (map_negPart_of_selfAdjoint (q) _ (hx.map (Cplx)))

variable [β.PreservesStar]

theorem realNegPart_translate (x : D) (hx : IsSelfAdjoint x) (g : G) :
    E.translate g (realNegPart E x)=realNegPart E (E.translate g x) := by
  exact negPart_transport (fun y : D => (Cplx) y) (Re) (E.translate g)
    ((EC).conjugationStarAlgHom g) x (hx.map (Cplx))
    (reComplexAdjointable_translate E g _) (complexifyAdjointableHom_translate E g x)

end Bost.KK.Associativity
