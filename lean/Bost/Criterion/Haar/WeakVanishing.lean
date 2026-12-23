module

public import Bost.Criterion.Haar.WeakCondition
public import Bost.KK.Complexify.Object
public import Bost.LocallyCompact.HaarComplexification
public import Bost.LieQuotient.Restrict
public import Bost.Graph.General.Exhaustion
public import Bost.KTheory.Descent

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v


theorem canonical_real {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [h : NormedSpace ℝ A] [IsScalarTower ℝ ℂ A] : h = NormedSpace.complexToReal := by
  apply NormedSpace.ext
  funext r x
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r x

theorem canonical_real_self {A : Type*} [NormedAddCommGroup A] (s t : NormedSpace ℝ A)
    (h : @IsScalarTower ℝ ℝ A _ s.toSMul t.toSMul) : t = s := by
  apply NormedSpace.ext
  funext r x
  have hr := @IsScalarTower.smul_assoc ℝ ℝ A _ s.toSMul t.toSMul h r (1 : ℝ) x
  rw [smul_eq_mul, mul_one] at hr
  exact (congrArg (fun a => @SMul.smul ℝ A t.toSMul r a) (@one_smul ℝ A _ s.toMulAction x)).symm.trans hr.symm


section Normalized

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ]

def complexZero {A : Type u} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] : Prop :=
  vanishingK μ α

omit [T2Space G] in
theorem standard_complex (N : Obj.{u} ℂ G) :
    (vanishingK μ N.alg.action) ↔
      complexZero μ N.alg.action := by
  rcases N with @⟨@⟨A, nr, sr, cr, ns, sm, st, sc, cp, rs, rt, ts, tc, α⟩, adm, cont⟩
  have hr' : rs = @NormedSpace.complexToReal A _ ns := canonical_real (A := A)
  subst rs
  rfl

def realZero {A : Type u} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
    (α : IsometricAction ℝ G A) [α.StronglyContinuous] : Prop :=
  vanishingK μ α

def rawZero {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    (N : Obj.{u} 𝕜 G) : Prop := vanishingK μ N.alg.action

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

omit [T2Space G] in
theorem standard_real (N : Obj.{u} ℝ G) :
    rawZero μ N ↔ realZero μ N.alg.action := by
  rcases N with @⟨@⟨A, nr, sr, cr, ns, sm, st, sc, cp, rs, rt, ts, tc, α⟩, adm, cont⟩
  have hr' := canonical_real_self ns rs rt
  subst rs
  rfl

end Normalized

theorem complex_weak_vanishing (ho : OpenTheorem.{v,u}) (ha : AlmostVanishing.{u,v})
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : WeakVanishingAt.{u,v} ℂ μ := by
  intro N hN
  apply (standard_complex μ N).mpr
  have ht := ho μ N.alg.action
  have vh : ∀ H : OpenSubgroup G, CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) →
      complexZero (subgroupMeasure μ H) (subgroupAction N.alg.action H) := by
    intro H hH
    let : CompactSpace (H ⧸ Subgroup.connectedComponentOfOne H) := hH
    let : LocallyCompactSpace (H : Subgroup G) := H.isOpen.locallyCompactSpace
    let Y := (res (H : Subgroup G)).obj N
    have hz := (standard_complex (subgroupMeasure μ H) Y).mp
      (ha (subgroupMeasure μ H) Y (LieQuotient.weaklyContractible_res_openSubgroup hN H))
    exact hz
  exact ht vh


attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

theorem sub_of_equiv {U V : Type*} [Add U] [Add V] (e : U ≃+ V) (h : Subsingleton U) :
    Subsingleton V := e.surjective.subsingleton

theorem complexification_vanishing
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (hc : WeakVanishingAt.{u,v} ℂ μ)
    (N : Obj.{u} ℝ G) (hN : WeaklyContractible N)
    (j : ℤ) : Subsingleton (NonUnitalK ℂ (I := KTheory.Cplx (GAlgebra.Crossed μ N.alg)) j) := by
  obtain ⟨Y, R, hr⟩ := Complexify.exists_complexification N
  have hz := (standard_complex μ Y).mp (hc Y (Complexify.weaklyContractible hr hN)) j
  have hv := sub_of_equiv (HaarComplexification.equivK μ hr j)
  exact hv hz

theorem real_weak_vanishing
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] (hc : WeakVanishingAt.{u,v} ℂ μ) :
    WeakVanishingAt.{u,v} ℝ μ := by
  intro N hN
  apply (standard_real μ N).mpr
  have hd := KTheory.descent_subsingleton (X := GAlgebra.Crossed μ N.alg)
  have hz := complexification_vanishing μ hc N hN
  exact hd hz

end Bost.Criterion.Haar
