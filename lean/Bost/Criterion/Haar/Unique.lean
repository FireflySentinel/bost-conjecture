module

public import Bost.Criterion.Haar.Descent

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w


section Unsandwich

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {B C M : BanachAlgebraObject.{w} 𝕜} {D' E' F' : Type w}
  [NonUnitalNormedRing D'] [NormedSpace 𝕜 D'] [IsScalarTower 𝕜 D' D'] [SMulCommClass 𝕜 D' D']
  [NonUnitalNormedRing E'] [NormedSpace 𝕜 E'] [IsScalarTower 𝕜 E' E'] [SMulCommClass 𝕜 E' E']
  [NonUnitalNormedRing F'] [NormedSpace 𝕜 F'] [IsScalarTower 𝕜 F' F'] [SMulCommClass 𝕜 F' F']

def kUnsandwich (j : ℤ) (a : B.A →ₙₐ[𝕜] D') (ha : Continuous a) (b : E' →ₙₐ[𝕜] C.A)
    (hb : Continuous b) (g : NonUnitalK 𝕜 (I := D') j →+ NonUnitalK 𝕜 (I := E') j) :
    (BanachAlgebraObject.kFunctor j).obj B ⟶ (BanachAlgebraObject.kFunctor j).obj C :=
  AddCommGrpCat.ofHom
    ((nonUnitalKComparisonMap b hb j).comp (g.comp (nonUnitalKComparisonMap a ha j)))

omit [NeZero (BottData.c 𝕜)] in
theorem kSandwich_unsandwich (j : ℤ) (a : B.A →ₙₐ[𝕜] D') (ha : Continuous a)
    (a' : D' →ₙₐ[𝕜] B.A) (ha' : Continuous a') (b : E' →ₙₐ[𝕜] C.A) (hb : Continuous b)
    (b' : C.A →ₙₐ[𝕜] E') (hb' : Continuous b') (e : ∀ x, a (a' x) = x) (e' : ∀ x, b' (b x) = x)
    (g : NonUnitalK 𝕜 (I := D') j →+ NonUnitalK 𝕜 (I := E') j) :
    kSandwich j a' ha' b' hb' (kUnsandwich j a ha b hb g) = g := by
  apply AddMonoidHom.ext
  intro x
  exact (kComparison_inverse j b b' hb hb' e' _).trans
    (congrArg g (kComparison_inverse j a' a ha' ha e x))

omit [NeZero (BottData.c 𝕜)] in
theorem kUnsandwich_comp (j : ℤ) (a : B.A →ₙₐ[𝕜] D') (ha : Continuous a) (b : E' →ₙₐ[𝕜] C.A)
    (hb : Continuous b) (c : C.A →ₙₐ[𝕜] E') (hc : Continuous c) (d : F' →ₙₐ[𝕜] M.A)
    (hd : Continuous d) (e : ∀ x, c (b x) = x)
    (g : NonUnitalK 𝕜 (I := D') j →+ NonUnitalK 𝕜 (I := E') j)
    (k : NonUnitalK 𝕜 (I := E') j →+ NonUnitalK 𝕜 (I := F') j) :
    kUnsandwich j a ha d hd (k.comp g) =
      kUnsandwich j a ha b hb g ≫ kUnsandwich j c hc d hd k := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun y => nonUnitalKComparisonMap d hd j (k y))
    (kComparison_inverse j b c hb hc e (g (nonUnitalKComparisonMap a ha j x))).symm

omit [NeZero (BottData.c 𝕜)] in
theorem kUnsandwich_map (j : ℤ) (a : B.A →ₙₐ[𝕜] D') (ha : Continuous a) (b : E' →ₙₐ[𝕜] C.A)
    (hb : Continuous b) (h : D' →ₙₐ[𝕜] E') (hh : Continuous h) (g : B ⟶ C)
    (e : ∀ x, b (h (a x)) = g.hom x) :
    kUnsandwich j a ha b hb (nonUnitalKComparisonMap h hh j) =
      (BanachAlgebraObject.kFunctor j).map g :=
  congrArg AddCommGrpCat.ofHom (kComparison_three j a h b g.hom ha hh hb g.continuous e)

end Unsandwich

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]


variable [NeZero (BottData.c 𝕜)]

variable (F : Descent.{u,v} 𝕜 μ) (hF : IsDescent μ F) {X Y Z : Obj.{u} 𝕜 G}

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def actionOn (x : X ⟶ Y) : (functor (𝕜 := 𝕜) μ 0).obj X ⟶ (functor (𝕜 := 𝕜) μ 0).obj Y :=
  kUnsandwich.{max u v} 0 (B := algebra μ X) (C := algebra μ Y)
    (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
    (fromCrossed μ Y.alg Y.admissible) (continuous_fromCrossed μ Y.alg Y.admissible)
    (F X.alg Y.alg x)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
include hF in
omit [NeZero (BottData.c 𝕜)] in
theorem action_hom (f : EquivHom X Y) : actionOn μ F (ofHom f) = image (functor μ 0) f := by
  obtain ⟨c,hc⟩ := exists_isHomomorphismCycle f
  have h := hF.1 X.alg Y.alg X.admissible Y.admissible f.toHom (continuous f)
    f.equivariant (continuous_crossed μ f) c hc
  have h' : F X.alg Y.alg (ofHom f) = nonUnitalKComparisonMap.{max u v, max u v} (𝕜 := 𝕜)
      (E := GAlgebra.Crossed μ X.alg) (R := GAlgebra.Crossed μ Y.alg)
      (crossed μ f) (continuous_crossed μ f) 0 :=
    (congrArg (F X.alg Y.alg) (ofHom_eq_of_isHomomorphismCycle f c hc)).trans h
  exact (congrArg (fun g => kUnsandwich.{max u v} 0 (B := algebra μ X) (C := algebra μ Y)
      (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
      (fromCrossed μ Y.alg Y.admissible) (continuous_fromCrossed μ Y.alg Y.admissible) g) h').trans
    (kUnsandwich_map.{max u v} 0 (B := algebra μ X) (C := algebra μ Y)
      (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
      (fromCrossed μ Y.alg Y.admissible) (continuous_fromCrossed μ Y.alg Y.admissible)
      (crossed μ f) (continuous_crossed μ f) (algebraMap μ f) fun _ => rfl)

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
include hF in
omit [NeZero (BottData.c 𝕜)] in
theorem action_comp (x : X ⟶ Y) (y : Y ⟶ Z) :
    actionOn μ F (x ≫ y) = actionOn μ F x ≫ actionOn μ F y := by
  obtain ⟨⟨a,b,c⟩,ha,hb,hc⟩ := exists_isKasparovProduct (X := X) (Y := Y) (Z := Z) x y
  change cls a = x at ha
  change cls b = y at hb
  have h := hF.2 X.alg Y.alg Z.alg X.admissible Y.admissible Z.admissible a b c hc
  have h' : F X.alg Z.alg (x ≫ y) = (F Y.alg Z.alg y).comp (F X.alg Y.alg x) := by
    rw [← ha,← hb,comp_eq_of_isKasparovProduct a b c hc]
    exact h
  exact (congrArg (fun g => kUnsandwich.{max u v} 0 (B := algebra μ X) (C := algebra μ Z)
      (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
      (fromCrossed μ Z.alg Z.admissible) (continuous_fromCrossed μ Z.alg Z.admissible) g) h').trans
    (kUnsandwich_comp.{max u v} 0 (B := algebra μ X) (C := algebra μ Y) (M := algebra μ Z)
      (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
      (fromCrossed μ Y.alg Y.admissible) (continuous_fromCrossed μ Y.alg Y.admissible)
      (toCrossed μ Y.alg Y.admissible) (continuous_toCrossed μ Y.alg Y.admissible)
      (fromCrossed μ Z.alg Z.admissible) (continuous_fromCrossed μ Z.alg Z.admissible)
      (fun _ => rfl) (F X.alg Y.alg x) (F Y.alg Z.alg y))

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def asExtension (hF : IsDescent μ F) : MeyerExtension (functor.{u,v} (𝕜 := 𝕜) μ 0) where
  map {X Y} x := actionOn μ F (X := X) (Y := Y) x
  map_id X := by
    have h := action_hom μ F hF (EquivHom.id (X : Obj.{u} 𝕜 G))
    exact h.trans ((functor μ 0).map_id X)
  map_comp {X Y Z} x y := action_comp μ F hF (X := X) (Y := Y) (Z := Z) x y
  map_ofHom {X Y} f := action_hom μ F hF (X := X) (Y := Y) f

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
include hF in
theorem unique (x : X ⟶ Y) : F X.alg Y.alg x = descend μ x := by
  have h : actionOn μ F x = liftHom μ 0 x := MeyerExtension.map_eq (asExtension μ F hF)
    (meyerExtension (functor μ 0) (homotopyInvariant μ 0) (stable μ 0) (splitExact μ 0))
    (X := X) (Y := Y) x
  have h' := congrArg (fun m => kSandwich.{max u v} 0 (B := algebra μ X) (C := algebra μ Y)
    (fromCrossed μ X.alg X.admissible) (continuous_fromCrossed μ X.alg X.admissible)
    (toCrossed μ Y.alg Y.admissible) (continuous_toCrossed μ Y.alg Y.admissible) m) h
  exact (kSandwich_unsandwich.{max u v} 0 (B := algebra μ X) (C := algebra μ Y)
    (toCrossed μ X.alg X.admissible) (continuous_toCrossed μ X.alg X.admissible)
    (fromCrossed μ X.alg X.admissible) (continuous_fromCrossed μ X.alg X.admissible)
    (fromCrossed μ Y.alg Y.admissible) (continuous_fromCrossed μ Y.alg Y.admissible)
    (toCrossed μ Y.alg Y.admissible) (continuous_toCrossed μ Y.alg Y.admissible)
    (fun _ => rfl) (fun _ => rfl) (F X.alg Y.alg x)).symm.trans h'

include hF in
theorem unique_alg (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (x : Obj.mk A hA ⟶ Obj.mk B hB) : F A B x = liftKAlg μ 0 A B hA hB x :=
  unique μ F hF (X := Obj.mk A hA) (Y := Obj.mk B hB) x

end Bost.Criterion.Haar
