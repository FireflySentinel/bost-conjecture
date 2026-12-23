module

public import Bost.KK.Existence.RestrictionAction
public import Bost.KK.Existence.RealComplexification
public import Bost.LocallyCompact.NormContinuousEndomorphisms

@[expose] public noncomputable section

namespace Bost.KK.Existence

open Bost.Analytic Bost.Statement ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M : HilbertModule 𝕜 B)

local instance complexifyBReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance complexifyBTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance complexifyBStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)
local instance complexifyBScalarTower : IsScalarTower ℝ B B := ⟨fun r a b => smul_mul_assoc (algebraMap ℝ 𝕜 r) a b⟩
local instance complexifyBSmulComm : SMulCommClass ℝ B B := ⟨fun r a b => smul_comm (algebraMap ℝ 𝕜 r) a b⟩
local instance complexifyBIsCStar : Fact (IsCStar ℝ B) := ⟨RealCStar.isCStar_real (Fact.out : IsCStar 𝕜 B)⟩

abbrev canonicalRealForm : RealForm B (Cx B) := RealComplexification.realForm (B := B)

local notation "R" => canonicalRealForm (𝕜 := 𝕜) (B := B)
local instance complexifyBOrder : PartialOrder (Cx B) := CStarAlgebra.spectralOrder _
local instance complexifyBStarOrder : StarOrderedRing (Cx B) := CStarAlgebra.spectralOrderedRing _

abbrev complexHilbert : HilbertModule ℂ (Cx B) := ComplexModule.module R (RealRestriction.module M)

local notation "MC" => complexHilbert M
local notation "MR" => RealRestriction.module M
local notation "D" => M.adjointable
local notation "DC" => HilbertModule.adjointable (MC)

local instance complexifyDReal : NormedAlgebra ℝ D := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance complexifyDCReal : NormedAlgebra ℝ DC := NormedAlgebra.restrictScalars ℝ ℂ _


def complexifyRealAdjointableHom : (MR).adjointable →⋆ₐ[ℝ] DC where
  toFun := ComplexModule.complexifyAdj R (MR)
  map_zero' := Subtype.ext (ComplexModule.complexify_zero R (MR))
  map_one' := ComplexModule.complexifyAdj_one R (MR)
  map_add' a b := Subtype.ext (ComplexModule.complexify_add R (MR) a.val b.val)
  map_mul' a b := ComplexModule.complexifyAdj_mul R (MR) a b
  map_star' a := (ComplexModule.complexify_star R (MR) a).symm
  commutes' r := by
    apply Subtype.ext
    change ComplexModule.complexify R (MR) (r • 1)=r • 1
    rw [ComplexModule.complexify_smul,ComplexModule.complexify_one]
    rfl

def complexifyAdjointableHom : D →⋆ₐ[ℝ] DC :=
  (complexifyRealAdjointableHom M).comp (RealRestriction.restrictAdjointableHom M)

theorem complexifyAdjointableHom_continuous : Continuous (complexifyAdjointableHom M) := by
  have hR : Continuous (RealRestriction.restrictAdjointableHom M) :=
    ((RealRestriction.restrictMixed_isometry M M).continuous.comp continuous_subtype_val).subtype_mk _
  have hC : Continuous (complexifyRealAdjointableHom M) :=
    ((ComplexModule.continuous_complexify R (MR)).comp continuous_subtype_val).subtype_mk _
  exact hC.comp hR

theorem complexifyAdjointableHom_mem_compact (T : D) (hT : T.val ∈ M.compactOperators) :
    (complexifyAdjointableHom M T).val ∈ (MC).compactOperators := by
  exact ComplexModule.complexify_mem_compact R (MR) ((RealRestriction.restrictMixed_compact_iff M M T.val).mpr hT)

def reComplexAdjointable (T : DC) : D := RealRestriction.restoreAdjointable M (ComplexModule.reAdjointable R (MR) T)

theorem reComplexAdjointable_mem_compact (T : DC) (hT : T.val ∈ (MC).compactOperators) :
    (reComplexAdjointable M T).val ∈ M.compactOperators := by
  have h := ComplexModule.reOperator_mem_compact R (MR) hT
  have he := congrArg Subtype.val (RealRestriction.restrict_restore M (ComplexModule.reAdjointable R (MR) T))
  apply (RealRestriction.restrictMixed_compact_iff M M _).mp
  change (RealRestriction.restrictAdjointable M (RealRestriction.restoreAdjointable M (ComplexModule.reAdjointable R (MR) T))).val ∈ (MR).mixedCompactOperators (MR)
  rw [RealRestriction.restrict_restore]
  exact h

theorem reComplexAdjointable_complexify (T : D) : reComplexAdjointable M (complexifyAdjointableHom M T)=T := by
  change RealRestriction.restoreAdjointable M (ComplexModule.reAdjointable R (MR)
    (ComplexModule.complexifyAdj R (MR) (RealRestriction.restrictAdjointable M T)))=T
  rw [ComplexModule.reAdjointable_complexify,RealRestriction.restore_restrict]

theorem reComplexAdjointable_continuous : Continuous (reComplexAdjointable M) := by
  have h : Isometry (RealRestriction.restoreAdjointableHom M) := by
    apply isometry_iff_dist_eq.mpr
    intro a b
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact RealRestriction.restore_norm M _
  exact h.continuous.comp (ComplexModule.reAdjointableL R (MR)).continuous

theorem complexifyAdjointableHom_compact_iff (T : D) :
    (complexifyAdjointableHom M T).val ∈ (MC).compactOperators ↔ T.val ∈ M.compactOperators := by
  refine ⟨fun h => ?_,complexifyAdjointableHom_mem_compact M T⟩
  have hc := reComplexAdjointable_mem_compact M (complexifyAdjointableHom M T) h
  rw [reComplexAdjointable_complexify] at hc
  exact hc

theorem reComplexAdjointable_one : reComplexAdjointable M 1=1 := by
  change RealRestriction.restoreAdjointableHom M (ComplexModule.reAdjointable R (MR) 1)=1
  rw [ComplexModule.reAdjointable_one,map_one]

theorem reComplexAdjointable_add (T S : DC) : reComplexAdjointable M (T+S)=reComplexAdjointable M T+reComplexAdjointable M S := by
  let L : DC →L[ℝ] (MR).adjointable := ComplexModule.reAdjointableL R (MR)
  let F : (MR).adjointable →⋆ₐ[ℝ] D := RealRestriction.restoreAdjointableHom M
  change F (L (T+S))=F (L T)+F (L S)
  rw [L.map_add]
  exact F.map_add' (L T) (L S)

theorem reComplexAdjointable_sub (T S : DC) : reComplexAdjointable M (T-S)=reComplexAdjointable M T-reComplexAdjointable M S := by
  let L : DC →L[ℝ] (MR).adjointable := ComplexModule.reAdjointableL R (MR)
  let F : (MR).adjointable →⋆ₐ[ℝ] D := RealRestriction.restoreAdjointableHom M
  let f : (MR).adjointable →+ D := F.toAlgHom.toAddMonoidHom'
  change F (L (T-S))=F (L T)-F (L S)
  exact (congrArg F (L.map_sub T S)).trans (map_sub f (L T) (L S))

theorem reComplexAdjointable_mul_right (T : DC) (S : D) :
    reComplexAdjointable M (T*complexifyAdjointableHom M S)=reComplexAdjointable M T*S := by
  change RealRestriction.restoreAdjointableHom M (ComplexModule.reAdjointable R (MR)
    (T*ComplexModule.complexifyAdj R (MR) (RealRestriction.restrictAdjointable M S)))=_
  rw [ComplexModule.reAdjointable_mul_right,map_mul]
  exact congrArg (reComplexAdjointable M T * ·) (RealRestriction.restore_restrict M S)

theorem reComplexAdjointable_mul_left (S : D) (T : DC) :
    reComplexAdjointable M (complexifyAdjointableHom M S*T)=S*reComplexAdjointable M T := by
  change RealRestriction.restoreAdjointableHom M (ComplexModule.reAdjointable R (MR)
    (ComplexModule.complexifyAdj R (MR) (RealRestriction.restrictAdjointable M S)*T))=_
  rw [ComplexModule.reAdjointable_mul_left,map_mul]
  exact congrArg (· * reComplexAdjointable M T) (RealRestriction.restore_restrict M S)

local instance complexifyAdjOrder : PartialOrder DC := CStarAlgebra.spectralOrder _
local instance complexifyAdjStarOrder : StarOrderedRing DC := CStarAlgebra.spectralOrderedRing _

theorem reComplexAdjointable_pos (T : DC) (hT : 0 ≤ T) : RealCStar.IsPos (reComplexAdjointable M T) := by
  obtain ⟨a,ha⟩ := ComplexModule.reAdjointable_pos R (MR) T hT
  let f := RealRestriction.restoreAdjointableHom M
  exact ⟨f a,by change f (ComplexModule.reAdjointable R (MR) T)=_; rw [ha,map_mul,map_star]⟩

theorem complexifyAdjointableHom_pos (T : D) (hT : RealCStar.IsPos T) : 0 ≤ complexifyAdjointableHom M T := by
  obtain ⟨a,rfl⟩ := hT
  rw [map_mul,map_star]
  exact star_mul_self_nonneg _

variable {β : IsometricAction 𝕜 G B} [β.PreservesStar] (E : EquivariantHilbertModule β)

abbrev complexEquivariant : EquivariantHilbertModule (ComplexAction.complexifyAction R (RealRestriction.action β)) :=
  ComplexCycle.equivariant R (RealRestriction.equivariant E)

instance complexEquivariant_stronglyContinuous [TopologicalSpace G] [E.StronglyContinuous] : (complexEquivariant E).StronglyContinuous := by
  let : (RealRestriction.equivariant E).StronglyContinuous :=
    ⟨fun x => EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := E) x⟩
  exact ⟨fun x => ComplexCycle.continuous_orbit R (RealRestriction.equivariant E) x⟩

theorem complexifyAdjointableHom_translate (g : G) (T : E.hilbert.adjointable) :
    complexifyAdjointableHom E.hilbert (E.translate g T)=(complexEquivariant E).translate g (complexifyAdjointableHom E.hilbert T) := by
  apply Subtype.ext
  have h := RealRestriction.restrict_translate E g T
  have hh := congrArg Subtype.val h
  change ComplexModule.complexify R (RealRestriction.module E.hilbert) (RealRestriction.restrictAdjointable E.hilbert (E.translate g T)).val = _
  rw [hh]
  exact (ComplexCycle.translateMap_complexify R (RealRestriction.equivariant E) g _).symm

theorem reComplexAdjointable_translate (g : G) (T : (complexHilbert E.hilbert).adjointable) :
    reComplexAdjointable E.hilbert ((complexEquivariant E).translate g T) =E.translate g (reComplexAdjointable E.hilbert T) := by
  change RealRestriction.restoreAdjointable E.hilbert (ComplexModule.reAdjointable R (RealRestriction.module E.hilbert)
    ((ComplexCycle.equivariant R (RealRestriction.equivariant E)).translate g T)) = _
  have he := ComplexModule.reAdjointable_translate R (RealRestriction.equivariant E) g T
  exact (congrArg (RealRestriction.restoreAdjointable E.hilbert) he).trans (by apply Subtype.ext; ext x; rfl)

end Bost.KK.Existence
