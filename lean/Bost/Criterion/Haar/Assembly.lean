module

public import Bost.Criterion.Haar.Family
public import Bost.Criterion.Haar.Unique
public import Bost.Criterion.Haar.Cutoff

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w


section Casts

theorem hom_eqToHom_conj {a b a' b' : AddCommGrpCat.{w}} (p : a = a') (q : b = b') (m : a ⟶ b)
    (n : a' ⟶ b') (h : eqToHom p.symm ≫ m ≫ eqToHom q = n) (z : a') :
    m.hom ((eqToHom p.symm).hom z) = (eqToHom q.symm).hom (n.hom z) := by
  subst p q h
  simp

theorem hom_eqToHom_cancel {a b : AddCommGrpCat.{w}} (q : a = b) (z : b) :
    (eqToHom q).hom ((eqToHom q.symm).hom z) = z := by
  subst q
  simp

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {B C : BanachAlgebraObject.{w} 𝕜} {D E : Type w}
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]

def kIn (a : D →ₙₐ[𝕜] B.A) (ha : Continuous a) :
    NonUnitalK 𝕜 (I := D) 0 →+ ↑((BanachAlgebraObject.kFunctor 0).obj B) :=
  nonUnitalKComparisonMap a ha 0

def kOut (b : C.A →ₙₐ[𝕜] E) (hb : Continuous b) :
    ↑((BanachAlgebraObject.kFunctor 0).obj C) →+ NonUnitalK 𝕜 (I := E) 0 :=
  nonUnitalKComparisonMap b hb 0

omit [NeZero (BottData.c 𝕜)] in
theorem kOut_map_kIn (a : D →ₙₐ[𝕜] B.A) (ha : Continuous a) (b : C.A →ₙₐ[𝕜] E)
    (hb : Continuous b)
    (m : (BanachAlgebraObject.kFunctor 0).obj B ⟶ (BanachAlgebraObject.kFunctor 0).obj C)
    (c : NonUnitalK 𝕜 (I := D) 0) :
    kOut b hb (m.hom (kIn a ha c)) = kSandwich 0 a ha b hb m c := rfl

omit [NeZero (BottData.c 𝕜)] in
theorem map_kIn (a : D →ₙₐ[𝕜] B.A) (ha : Continuous a) (b : E →ₙₐ[𝕜] C.A) (hb : Continuous b)
    (g : B ⟶ C) (φ : D →ₙₐ[𝕜] E) (hφ : Continuous φ) (e : ∀ x, g.hom (a x) = b (φ x))
    (c : NonUnitalK 𝕜 (I := D) 0) :
    ((BanachAlgebraObject.kFunctor 0).map g).hom (kIn a ha c) =
      kIn b hb (nonUnitalKComparisonMap φ hφ 0 c) := by
  have he : g.hom.comp a = b.comp φ := NonUnitalAlgHom.ext e
  have h₁ := nonUnitalKComparisonMap_comp 0 a g.hom ha g.continuous (g.continuous.comp ha)
  have h₂ := nonUnitalKComparisonMap_comp 0 φ b hφ hb (hb.comp hφ)
  rw [nonUnitalKComparisonMap_congr 0 he (g.continuous.comp ha) (hb.comp hφ), h₂] at h₁
  exact DFunLike.congr_fun h₁.symm c

end Casts

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ]
  [LocallyCompactSpace G] [T2Space G]


variable [NeZero (BottData.c 𝕜)]

variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MulAction G X] [ContinuousSMul G X]
  {Y W : CocompactSubspace G X}
variable [ProperSMul G X]

attribute [local instance] Top.group

def liftPoint (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] (hA : A.Admissible)
    (Z : Obj.{u} 𝕜 G)
    (hZ : (lift μ 0).obj Z = (BanachAlgebraObject.kFunctor 0).obj (algebra μ (Obj.mk A hA)))
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0) : (lift μ 0).obj Z :=
  (eqToHom hZ.symm).hom (kIn.{max u v} (B := algebra μ (Obj.mk A hA)) (fromCrossed μ A hA)
    (continuous_fromCrossed μ A hA) c)

def liftValue (A : Obj.{u} 𝕜 G) :
    (lift μ 0).obj A →+ NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0 :=
  (kOut.{max u v} (C := algebra μ A) (toCrossed μ A.alg A.admissible)
    (continuous_toCrossed μ A.alg A.admissible)).comp
    (eqToHom (lift_obj_eq μ 0 A)).hom

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem lift_map_liftPoint (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (f : EquivHom (Obj.mk A hA) (Obj.mk B hB))
    (φ : GAlgebra.Crossed μ A →ₙₐ[𝕜] GAlgebra.Crossed μ B) (hφ : Continuous φ)
    (e : ∀ x, (algebraMap μ f).hom (fromCrossed μ A hA x) = fromCrossed μ B hB (φ x))
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0) :
    (lift μ 0).map (ofHom f) (liftPoint μ A hA (Obj.mk A hA) (lift_obj_eq μ 0 _) c) =
      liftPoint μ B hB (Obj.mk B hB) (lift_obj_eq μ 0 _) (nonUnitalKComparisonMap φ hφ 0 c) :=
  (hom_eqToHom_conj (lift_obj_eq μ 0 (Obj.mk A hA)) (lift_obj_eq μ 0 (Obj.mk B hB))
    ((lift μ 0).map (ofHom f)) ((BanachAlgebraObject.kFunctor 0).map (algebraMap μ f))
    ((Category.id_comp _).trans ((Category.comp_id _).trans (liftHom_ofHom μ 0 f))) _).trans
  (congrArg (eqToHom (lift_obj_eq μ 0 (Obj.mk B hB)).symm).hom
    (map_kIn.{max u v} (B := algebra μ (Obj.mk A hA)) (C := algebra μ (Obj.mk B hB))
      (fromCrossed μ A hA) (continuous_fromCrossed μ A hA) (fromCrossed μ B hB)
      (continuous_fromCrossed μ B hB) (algebraMap μ f) φ hφ e c))

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem liftValue_map_liftPoint (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    (hA : A.Admissible) (B : Obj.{u} 𝕜 G) (x : Obj.mk A hA ⟶ B)
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0) :
    liftValue μ B ((lift μ 0).map x (liftPoint μ A hA (Obj.mk A hA) (lift_obj_eq μ 0 _) c)) =
      liftKAlg μ 0 A B.alg hA B.admissible x c := by
  have h : eqToHom (lift_obj_eq μ 0 (Obj.mk A hA)).symm ≫ (lift μ 0).map x ≫
      eqToHom (lift_obj_eq μ 0 B) = liftHom μ 0 x :=
    (Category.id_comp _).trans (Category.comp_id _)
  have h₁ := hom_eqToHom_conj (lift_obj_eq μ 0 (Obj.mk A hA)) (lift_obj_eq μ 0 B)
    ((lift μ 0).map x) (liftHom μ 0 x) h (kIn.{max u v} (B := algebra μ (Obj.mk A hA))
      (fromCrossed μ A hA) (continuous_fromCrossed μ A hA) c)
  have h₂ := (congrArg (eqToHom (lift_obj_eq μ 0 B)).hom h₁).trans
    (hom_eqToHom_cancel (lift_obj_eq μ 0 B) _)
  exact (congrArg (kOut.{max u v} (C := algebra μ B) (toCrossed μ B.alg B.admissible)
    (continuous_toCrossed μ B.alg B.admissible)) h₂).trans
    (kOut_map_kIn.{max u v} (B := algebra μ (Obj.mk A hA)) (C := algebra μ B)
      (fromCrossed μ A hA) (continuous_fromCrossed μ A hA) (toCrossed μ B.alg B.admissible)
      (continuous_toCrossed μ B.alg B.admissible) (liftHom μ 0 x) c)

def point (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    (Y : CocompactSubspace G X) : (lift μ 0).obj (spaceObj 𝕜 Y) :=
  liftPoint μ (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible (spaceObj 𝕜 Y)
    (lift_obj_eq μ 0 (Obj.mk (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible))
    (cutoff μ 𝕜 Y)

theorem point_restrict (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    [NeZero (BottData.c 𝕜)] (h : Y ≤ W) :
    (lift μ 0).map (ofHom (restrict h)) (point μ 𝕜 W) = point μ 𝕜 Y :=
  (lift_map_liftPoint μ (functionAlgebra 𝕜 W) (functionAlgebra 𝕜 Y)
    (spaceObj.{u,v} 𝕜 W).admissible (spaceObj.{u,v} 𝕜 Y).admissible (restrict h)
    (LocallyCompact.HaarCrossedProduct.mapCoefficients (μ := μ)
      (restrictHom h).toNonUnitalAlgHom (continuous (restrict h)) (restrictHom_equivariant h))
    (continuous_crossed μ (restrict h)) (fun _ => rfl) (cutoff μ 𝕜 W)).trans
  (congrArg (liftPoint μ (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible
      (Obj.mk (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible) (lift_obj_eq μ 0 _))
    (cutoff_restrict μ 𝕜 h))

variable (X)

def family : Top.Family X (lift.{u,v} (𝕜 := 𝕜) μ 0) where
  point := point μ 𝕜
  compat h := point_restrict μ 𝕜 h

def assembly (A : Obj.{u} 𝕜 G) :
    Top.space X A →+ NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0 :=
  (liftValue μ A).comp ((family μ X).assemble A)

theorem assembly_apply (A : Obj.{u} 𝕜 G) (x : Top.space X A) :
    assembly μ X A x = liftValue μ A ((family μ X).assemble A x) := rfl

theorem assembly_stage {A : Obj.{u} 𝕜 G} (Y : CocompactSubspace G X)
    (x : spaceObj 𝕜 Y ⟶ A) :
    assembly μ X A (Top.stage Y A x) =
      liftKAlg μ 0 (functionAlgebra 𝕜 Y) A.alg (spaceObj.{u,v} 𝕜 Y).admissible A.admissible x
        (cutoff μ 𝕜 Y) :=
  (congrArg (liftValue μ A) ((family μ X).assemble_stage (Y := Y) x)).trans
    (liftValue_map_liftPoint μ (functionAlgebra 𝕜 Y) (spaceObj.{u,v} 𝕜 Y).admissible A x
      (cutoff μ 𝕜 Y))

theorem assembly_formula (F : Descent.{u,v} 𝕜 μ) (hF : IsDescent μ F)
    {A : Obj.{u} 𝕜 G} (Y : CocompactSubspace G X)
    (x : spaceObj 𝕜 Y ⟶ A) (e : GAlgebra.Crossed μ (functionAlgebra 𝕜 Y))
    (he : IsCutoffProjection μ Y e) :
    assembly μ X A (Top.stage Y A x) = cutoffImage μ F Y A.alg x e he := by
  have h₁ := assembly_stage μ X Y x
  have h₂ : liftKAlg μ 0 (functionAlgebra 𝕜 Y) A.alg (spaceObj.{u,v} 𝕜 Y).admissible
      A.admissible x = F (functionAlgebra 𝕜 Y) A.alg x :=
    (unique_alg μ F hF (functionAlgebra 𝕜 Y) A.alg (spaceObj.{u,v} 𝕜 Y).admissible
      A.admissible x).symm
  have h₃ := congrArg (F (functionAlgebra 𝕜 Y) A.alg x) (cutoff_eq μ e he)
  exact (h₁.trans (DFunLike.congr_fun h₂ (cutoff μ 𝕜 Y))).trans h₃

end Bost.Criterion.Haar
