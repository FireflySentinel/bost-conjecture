module

public import Bost.Criterion.Gamma.ModuleRep
public import Bost.Criterion.Gamma.Regular

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace TensorProduct ZeroAtInfty MultiplierAlgebra
  CStarAlgebra ComplexOrder

namespace Bost.Criterion.Gamma

open Analytic Statement LocallyCompact KK KK.Group Haar TopSide OAI.WeakPureInfiniteness

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{max u v} ℂ G)

local notation "M" => Regular.coeffModule μ D

local notation "N" => ModuleRep.total (Regular.coeffModule μ D)

local instance cornerCoefficientCStar : Fact (IsCStar ℂ D.alg.carrier) := ⟨D.admissible.2.1⟩

local instance cornerOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _

local instance cornerStarOrder : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _

local instance cornerCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local notation "F" => (selfHilbertModule : HilbertModule ℂ D.alg.carrier)

def cornerDiagAdj (S : (M).adjointable) : (N).adjointable :=
  ⟨diagOp M F S.val 0, diagOp M F (star S).val 0,
    diagOp_isAdjoint M F ((M).isAdjoint_star S) fun x y => by
      rw [_root_.zero_apply, _root_.zero_apply, (F).inner_zero_left]
      exact (mul_zero (star (show D.alg.carrier from x))).symm⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem cornerDiagAdj_apply (S : (M).adjointable) (x : (N).V) :
    (cornerDiagAdj μ D S).val x = ModuleRep.first M (S.val x.1) := by
  refine Prod.ext ?_ ?_
  · exact diagOp_fst M F S.val 0 x
  · exact (diagOp_snd M F S.val 0 x).trans (_root_.zero_apply _)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem cornerDiagAdj_ext {T T' : (N).adjointable} (h : ∀ x, T.val x = T'.val x) : T = T' :=
  Subtype.ext (ContinuousLinearMap.ext h)

def cornerDiag : (M).adjointable →⋆ₙₐ[ℂ] (N).adjointable where
  toFun := cornerDiagAdj μ D
  map_zero' := cornerDiagAdj_ext μ D fun x => by
    rw [cornerDiagAdj_apply]
    exact map_zero (ModuleRep.first M)
  map_add' S T := cornerDiagAdj_ext μ D fun x => by
    rw [cornerDiagAdj_apply]
    change ModuleRep.first M (S.val x.1 + T.val x.1) =
      (cornerDiagAdj μ D S).val x + (cornerDiagAdj μ D T).val x
    rw [map_add, cornerDiagAdj_apply, cornerDiagAdj_apply]
  map_smul' c S := cornerDiagAdj_ext μ D fun x => by
    rw [cornerDiagAdj_apply]
    change ModuleRep.first M (c • S.val x.1) = c • (cornerDiagAdj μ D S).val x
    rw [map_smul, cornerDiagAdj_apply]
  map_mul' S T := cornerDiagAdj_ext μ D fun x => by
    rw [cornerDiagAdj_apply]
    change ModuleRep.first M (S.val (T.val x.1)) =
      (cornerDiagAdj μ D S).val ((cornerDiagAdj μ D T).val x)
    rw [cornerDiagAdj_apply μ D T, cornerDiagAdj_apply]
    rfl
  map_star' S := by
    refine Subtype.ext (((N).isAdjoint_star (cornerDiagAdj μ D S)).unique ?_).symm
    exact diagOp_isAdjoint M F ((M).isAdjoint_star S) fun x y => by
      rw [_root_.zero_apply, _root_.zero_apply, (F).inner_zero_left]
      exact (mul_zero (star (show D.alg.carrier from x))).symm

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G]
  [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ] in
theorem cornerDiag_apply (S : (M).adjointable) (x : (N).V) :
    (cornerDiag μ D S).val x = ModuleRep.first M (S.val x.1) :=
  cornerDiagAdj_apply μ D S x

end Bost.Criterion.Gamma
