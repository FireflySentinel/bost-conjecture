module

public import Bost.KK.Existence.RealRestriction
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

namespace Bost.KK.Existence.RealRestriction

open Bost.Analytic ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M N : HilbertModule 𝕜 B)

local instance restrictionCoefficient : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictionCoefficientTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance restrictionCoefficientStar : StarModule ℝ B := RealCStar.starModule_real (𝕜 := 𝕜)
local instance restrictionDomain : NormedSpace ℝ M.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictionDomainTower : IsScalarTower ℝ 𝕜 M.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance restrictionCodomain : NormedSpace ℝ N.V := NormedSpace.restrictScalars ℝ 𝕜 _
local instance restrictionCodomainTower : IsScalarTower ℝ 𝕜 N.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)


def restrictMixed (T : M.V →L[𝕜] N.V) : (module M).V →L[ℝ] (module N).V := T.restrictScalars ℝ

omit [StarModule 𝕜 B] in
theorem restrictMixed_apply (T : M.V →L[𝕜] N.V) (x : M.V) : restrictMixed M N T x=T x := rfl

omit [StarModule 𝕜 B] in
theorem restrictMixed_norm (T : M.V →L[𝕜] N.V) : ‖restrictMixed M N T‖=‖T‖ := T.norm_restrictScalars

omit [StarModule 𝕜 B] in
theorem restrictMixed_isometry : Isometry (restrictMixed M N) := by
  apply isometry_iff_dist_eq.mpr
  intro T S
  rw [dist_eq_norm,dist_eq_norm]
  have h : restrictMixed M N T-restrictMixed M N S=restrictMixed M N (T-S) := rfl
  exact (congrArg norm h).trans (restrictMixed_norm M N _)

omit [StarModule 𝕜 B] in
theorem restrictMixed_rankOne (x : N.V) (y : M.V) :
    restrictMixed M N (M.mixedRankOne N x y)=(module M).mixedRankOne (module N) x y := rfl

omit [StarModule 𝕜 B] in
theorem restrictMixed_compact_iff (T : M.V →L[𝕜] N.V) :
    restrictMixed M N T ∈ (module M).mixedCompactOperators (module N) ↔ T ∈ M.mixedCompactOperators N := by
  let K := M.mixedCompactOperators N
  let L := (module M).mixedCompactOperators (module N)
  let F := restrictMixed M N
  have hF := restrictMixed_isometry M N
  constructor
  · intro h
    have hClosed : IsClosed (F '' (K : Set (M.V →L[𝕜] N.V))) :=
      hF.isClosedEmbedding.isClosedMap _ (Submodule.isClosed_topologicalClosure _)
    have hs : (Submodule.span ℝ (Set.range fun p : N.V × M.V =>
      (module M).mixedRankOne (module N) p.1 p.2) : Set _) ⊆ F '' (K : Set _) := by
      intro R hR
      induction hR using Submodule.span_induction with
      | mem R hR =>
        obtain ⟨⟨x,y⟩,rfl⟩ := hR
        exact ⟨M.mixedRankOne N x y,M.mixedRankOne_mem_compact N x y,restrictMixed_rankOne M N x y⟩
      | zero => exact ⟨0,K.zero_mem,rfl⟩
      | add a b ha hb ia ib =>
        obtain ⟨a',ha',rfl⟩ := ia
        obtain ⟨b',hb',rfl⟩ := ib
        exact ⟨a'+b',K.add_mem ha' hb',rfl⟩
      | smul r a ha ia =>
        obtain ⟨a',ha',rfl⟩ := ia
        exact ⟨(r:𝕜) • a',K.smul_mem (r:𝕜) ha',rfl⟩
    obtain ⟨S,hS,hST⟩ := closure_minimal hs hClosed h
    exact hF.injective hST ▸ hS
  · intro h
    have hs : (Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) : Set _) ⊆ F ⁻¹' (L : Set _) := by
      intro R hR
      have hR' : ∀ r : 𝕜, F (r • R) ∈ L := by
        induction hR using Submodule.span_induction with
        | mem R hR =>
          obtain ⟨⟨x,y⟩,rfl⟩ := hR
          intro r
          have he : r • M.mixedRankOne N x y=M.mixedRankOne N (r • x) y := by
            ext z
            exact (map_smul (N.right (M.inner y z)) r x).symm
          rw [he]
          exact (module M).mixedRankOne_mem_compact (module N) _ _
        | zero => intro r; rw [smul_zero]; exact L.zero_mem
        | add a b ha hb ia ib =>
          intro r
          rw [smul_add]
          exact L.add_mem (ia r) (ib r)
        | smul r a ha ia => intro t; rw [smul_smul]; exact ia (t*r)
      change F R ∈ L
      simpa only [one_smul] using hR' 1
    exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage hF.continuous) h

def restrictAdjointable (S : M.adjointable) : (module M).adjointable :=
  ⟨restrictMixed M M S.val,restrictMixed M M (star S).val,M.isAdjoint_star S⟩

def restoreMixed (T : (module M).V →L[ℝ] (module N).V) (S : (module N).V →L[ℝ] (module M).V)
    (h : ∀ x y, (module N).inner (T x) y=(module M).inner x (S y)) : M.V →L[𝕜] N.V :=
  ({ toFun := T
     map_add' := T.map_add
     map_smul' := fun r x => N.eq_of_inner_eq fun y => by
       have h' (z : M.V) : N.inner y (T z)=M.inner (S y) z := by
         have hh := congrArg star (h z y)
         simpa only [M.inner_star,N.inner_star] using hh
       change N.inner y (T (r • x)) = N.inner y (r • T x)
       rw [h',N.inner_smul,h',M.inner_smul] } : M.V →ₗ[𝕜] N.V).mkContinuous ‖T‖ (T.le_opNorm)

omit [StarModule 𝕜 B] in
theorem restoreMixed_apply (T : (module M).V →L[ℝ] (module N).V) (S : (module N).V →L[ℝ] (module M).V)
    (h : ∀ x y, (module N).inner (T x) y=(module M).inner x (S y)) (x : M.V) : restoreMixed M N T S h x=T x := rfl

def restoreAdjointable (T : (module M).adjointable) : M.adjointable :=
  ⟨restoreMixed M M T.val (star T).val ((module M).isAdjoint_star T),
    restoreMixed M M (star T).val T.val (((module M).isAdjoint_star T).symm),
    (module M).isAdjoint_star T⟩

theorem restore_restrict (T : M.adjointable) : restoreAdjointable M (restrictAdjointable M T)=T := by
  apply Subtype.ext
  ext x
  rfl

theorem restrict_restore (T : (module M).adjointable) : restrictAdjointable M (restoreAdjointable M T)=T := by
  apply Subtype.ext
  ext x
  rfl

theorem restore_norm (T : (module M).adjointable) : ‖restoreAdjointable M T‖=‖T‖ :=
  (restrictMixed_norm M M (restoreAdjointable M T).val).symm.trans
    (congrArg norm (congrArg Subtype.val (restrict_restore M T)))

local instance restrictionAdjointableAlgebra : NormedAlgebra ℝ M.adjointable := NormedAlgebra.restrictScalars ℝ 𝕜 _

def restrictAdjointableHom : M.adjointable →⋆ₐ[ℝ] (module M).adjointable where
  toFun := restrictAdjointable M
  map_zero' := by apply Subtype.ext; ext x; rfl
  map_one' := by apply Subtype.ext; ext x; rfl
  map_add' a b := by apply Subtype.ext; ext x; rfl
  map_mul' a b := by apply Subtype.ext; ext x; rfl
  commutes' r := by apply Subtype.ext; ext x; rfl
  map_star' T := by
    have h : (module M).IsAdjoint (restrictAdjointable M T).val (restrictAdjointable M (star T)).val :=
      fun x y => M.isAdjoint_star T x y
    exact (Subtype.ext (((module M).isAdjoint_star (restrictAdjointable M T)).unique h)).symm

def restoreAdjointableHom : (module M).adjointable →⋆ₐ[ℝ] M.adjointable where
  toFun := restoreAdjointable M
  map_zero' := by apply Subtype.ext; ext x; rfl
  map_one' := by apply Subtype.ext; ext x; rfl
  map_add' a b := by apply Subtype.ext; ext x; rfl
  map_mul' a b := by apply Subtype.ext; ext x; rfl
  commutes' r := by apply Subtype.ext; ext x; rfl
  map_star' T := by
    have h : M.IsAdjoint (restoreAdjointable M T).val (restoreAdjointable M (star T)).val :=
      fun x y => (module M).isAdjoint_star T x y
    exact (Subtype.ext ((M.isAdjoint_star (restoreAdjointable M T)).unique h)).symm

theorem restore_rankOne (x y : M.V) : restoreAdjointable M ((module M).adjointableRankOne x y)=M.adjointableRankOne x y := by
  apply Subtype.ext
  ext z
  rfl

end Bost.KK.Existence.RealRestriction
