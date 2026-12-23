module

public import Bost.KK.Graded.ProductExistence
public import Bost.KK.Graded.ProductWeightsBase
public import Bost.KK.Existence.BridgeAlgebra

@[expose] public noncomputable section

namespace Bost.Analytic.GradedKasparovCycle

open Bost.KK.Graded Bost.KK.Existence Bost.KK.RealCStar Bost.Statement MeasureTheory MeasureTheory.Measure TopologicalSpace

variable {G A B C : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ C)]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  {κB : CoefficientGrading β} {κC : CoefficientGrading γ}
  (d : GradedKasparovCycle (CoefficientGrading.trivial α) κB)
  (c : GradedKasparovCycle κB κC)

local notation "Md" => d.E.hilbert
local notation "H" => c.correspondence.tensorHilbert d.E.hilbert
local notation "E" => c.correspondence.tensorEquivariant d.E
local notation "L" => HilbertModule.adjointable (H)
local notation "J" => HilbertModule.compactClosedStarIdeal (H)
local notation "q" => OAI.Pureness.ClosedStarIdeal.quotientStarHom (J)
local notation "Γ" => GradedModuleData.gradeConjHom (d.tensorModuleGrading c)
local notation "Γq" => GradedModuleData.calkinGrade (d.tensorModuleGrading c)
local notation "amp" => c.correspondence.tensorAmpHom (Md)
local notation "P" => amp d.operator
local notation "π" => fun a : A => amp (d.correspondence.repAdj a)

local instance bridgeOrder : PartialOrder L := CStarAlgebra.spectralOrder _
local instance bridgeStarOrder : StarOrderedRing L := CStarAlgebra.spectralOrderedRing _

local instance bridgeRealL : NormedAlgebra ℝ L := NormedAlgebra.restrictScalars ℝ ℂ _
local instance bridgeRealR : NormedAlgebra ℝ (J).Quotient :=
  NormedAlgebra.restrictScalars ℝ ℂ _
local instance bridgeTowerL : IsScalarTower ℝ ℂ L :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance bridgeTowerR : IsScalarTower ℝ ℂ (J).Quotient :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem bridgePositive_map {R S : Type*} [CStarAlgebra R] [PartialOrder R] [CStarAlgebra S]
    (f : S →⋆ₐ[ℂ] R) (a W Q b : S) (X : R) (hX : f W=X) (hb : f b=star (f a))
    (h : 0≤f a*(X*f Q+f Q*X)*star (f a)) : 0≤f (a*(W*Q+Q*W)*b) := by
  rw [map_mul,map_mul,map_add,map_mul,map_mul,hX,hb]
  exact h

theorem gradedProductPositiveToQuotient (X : L) (hX : IsSelfAdjoint X)
    (h : ∃ k ∈ (H).compactOperators, KasparovCycle.IsPositiveOperator (M := (H)) (X.val+k)) :
    0≤(q) X := by
  obtain ⟨k,hk,hPos⟩ := h
  let K : L := ⟨k,(H).compactOperators_le_adjointable hk⟩
  let Y : L := (1/2:ℝ) • (X+K+star (X+K))
  have hY : IsPos Y := bridgeSymmPositiveOfInner (H) (X+K) hPos
  have hK : (q) K=0 := (J).quotientStarHom_eq_zero.mpr (((H).mem_compactIdeal K).mpr hk)
  have hQ : (q) Y=(q) X := map_half_symm ((q).restrictScalars ℝ) X K hX.star_eq hK
  rw [← hQ]
  exact (J).quotientStarHom_nonneg (CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr hY)

theorem bridgeCommute_map {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (f : S →⋆ₐ[ℂ] R) (g : S →⋆ₐ[ℂ] S) (g' : R →⋆ₐ[ℂ] R) (hg : ∀ u, f (g u)=g' (f u))
    (n Q w : S) (hw : w=evenPart g n) (hQ : g Q=-Q) (hN : f (n*Q-Q*n)=0) :
    Commute (f w) (f Q) := by
  have hMap : f w=evenPart g' (f n) := by rw [hw,evenPart,evenPart,map_smul,map_add,hg]
  have hOdd : g' (f Q)= -(f Q) := by rw [← hg,hQ,map_neg]
  have hC : Commute (f n) (f Q) := by
    rw [map_sub,map_mul,map_mul] at hN
    exact sub_eq_zero.mp hN
  rw [hMap]
  exact evenPart_commute g' _ _ true hOdd hC

theorem bridgeAnnihilate_map {R S : Type*} [CStarAlgebra R] [CStarAlgebra S]
    (f : S →⋆ₐ[ℂ] R) (g : S →⋆ₐ[ℂ] S) (g' : R →⋆ₐ[ℂ] R) (hg : ∀ u, f (g u)=g' (f u))
    (n Q Q₀ w : S) (hw : w=evenPart g n) (hQ : g Q=-Q) (hQ₀ : g Q₀=-Q₀)
    (hD : f (n*(Q-Q₀))=0) : f w*(f Q-f Q₀)=0 := by
  have hMap : f w=evenPart g' (f n) := by rw [hw,evenPart,evenPart,map_smul,map_add,hg]
  have hOdd : g' (f Q-f Q₀)= -(f Q-f Q₀) := by
    rw [map_sub,← hg,← hg,hQ,hQ₀,map_neg,map_neg]
    abel
  have h₀ : f n*(f Q-f Q₀)=0 := by
    rw [map_mul,map_sub] at hD
    exact hD
  rw [hMap]
  exact evenPart_mul_zero g' _ _ true hOdd h₀

theorem bridgePartition_positive {Gr Ix Dm Rn : Type*} [CStarAlgebra Dm] [PartialOrder Dm]
    [StarOrderedRing Dm] [CStarAlgebra Rn] [PartialOrder Rn] [StarOrderedRing Rn]
    {τ : Gr → Dm → Dm} {f : Dm →⋆ₐ[ℂ] Rn} {g : Dm →⋆ₐ[ℂ] Dm} {P₀ Q₀ : Dm} {π₀ : Ix → Dm}
    {K : Set Dm} (w : AutomorphismProductPartition τ f g P₀ Q₀ π₀ K) (Q : Dm) (a : Ix) (b : Dm)
    (hP : IsSelfAdjoint P₀) (hQ₀ : IsSelfAdjoint Q₀) (hQ : IsSelfAdjoint Q)
    (hwQ : Commute (f w.n) (f Q)) (hwD : f w.n*(f Q-f Q₀)=0) (hb : f b=star (f (π₀ a)))
    (hPos : 0≤f (π₀ a*(P₀*Q+Q*P₀)*b)) : 0≤f (π₀ a*(w.operator*Q+Q*w.operator)*b) := by
  have hwM : Commute (f w.m) (f Q) := by
    have h : f w.m=1-f w.n := eq_sub_of_add_eq (by rw [← map_add,w.sum_eq_one,map_one])
    rw [h]
    exact (Commute.one_left _).sub_left hwQ
  have hPos' : 0≤f (π₀ a)*(f P₀*f Q+f Q*f P₀)*star (f (π₀ a)) := by
    simpa only [map_mul,map_add,hb] using hPos
  have h := bridgeProduct_positive (starAlgHom_preserves_nonneg f w.m_nonneg)
    (starAlgHom_preserves_nonneg f w.n_nonneg) (hQ.map f) hwM hwQ w.m_first w.n_second
    (w.m_left a) hwD hPos'
  exact bridgePositive_map f (π₀ a) w.operator Q b _ (w.operator_quotient hP hQ₀) hb h

variable [β.PreservesStar] [γ.PreservesStar]

variable {I : Type*} (Q : I → (HilbertModule.adjointable (c.correspondence.tensorHilbert d.E.hilbert)))

theorem gradedBridge_commute (i₀ i : I) (n : L)
    (w : gradedProductPartition d c (Q i₀)) (hwN : w.n=evenPart (Γ) n)
    (hOdd : ∀ i, (Γ) (Q i)=-Q i) (hN : n*Q i-Q i*n ∈ (H).compactIdeal) :
    Commute ((q) w.n) ((q) (Q i)) :=
  bridgeCommute_map (q) (Γ) (Γq) (fun _ => rfl) n (Q i) w.n hwN (hOdd i)
    ((J).quotientStarHom_eq_zero.mpr hN)

theorem gradedBridge_annihilate (i₀ i : I) (n : L)
    (w : gradedProductPartition d c (Q i₀)) (hwN : w.n=evenPart (Γ) n)
    (hOdd : ∀ i, (Γ) (Q i)=-Q i) (hD : n*(Q i-Q i₀) ∈ (H).compactIdeal) :
    (q) w.n*((q) (Q i)-(q) (Q i₀))=0 :=
  bridgeAnnihilate_map (q) (Γ) (Γq) (fun _ => rfl) n (Q i) (Q i₀) w.n hwN (hOdd i) (hOdd i₀)
    ((J).quotientStarHom_eq_zero.mpr hD)

end Bost.Analytic.GradedKasparovCycle
