module

public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.Criterion.Haar.Assembly
public import Bost.Criterion.Haar.Lift
public import Bost.Criterion.Naturality
public import Bost.KK.Realify.Adjunction
public import Bost.KK.Complexify.FunctionForms
public import Bost.KK.Complexify.InducedComparison
public import Bost.LocallyCompact.HaarFunctoriality
public import Bost.Analytic.IdempotentKZero
public import Bost.Analytic.NonUnitalKFunctoriality

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK KK.Existence Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

attribute [local instance] Top.group

variable [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]

structure KScalarComparison where
  equiv (D : Type w) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
    [SMulCommClass ℂ D D] [CompleteSpace D] :
    NonUnitalK ℝ (I := D) 0 ≃+ NonUnitalK ℂ (I := D) 0
  natural (D E : Type w) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
    [SMulCommClass ℂ D D] [CompleteSpace D] [NonUnitalNormedRing E] [NormedSpace ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [CompleteSpace E]
    (f : D →ₙₐ[ℂ] E) (g : D →ₙₐ[ℝ] E) (hfg : ∀ x, g x = f x) (hf : Continuous f)
    (hg : Continuous g) (x : NonUnitalK ℝ (I := D) 0) :
    equiv E (nonUnitalKComparisonMap g hg 0 x) = nonUnitalKComparisonMap f hf 0 (equiv D x)
  idempotent (D : Type w) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
    [SMulCommClass ℂ D D] [CompleteSpace D] (p : D) (hp : p * p = p) :
    equiv D (idealIdempotentKZero (𝕜 := ℝ) p hp) = idealIdempotentKZero (𝕜 := ℂ) p hp

private def realLinear {D E : Type*} [NonUnitalNormedRing D] [NormedSpace ℂ D]
    [NonUnitalNormedRing E] [NormedSpace ℂ E] (f : D →ₙₐ[ℂ] E) : D →ₙₐ[ℝ] E where
  toFun := f
  map_smul' r x := map_smul f (r : ℂ) x
  map_zero' := map_zero f
  map_add' := map_add f
  map_mul' := map_mul f

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

local instance realifyActionContinuous (A : Obj.{u} ℂ G) :
    (Realify.obj A).alg.action.StronglyContinuous :=
  (Realify.obj A).continuous

def crossedForget (A : Obj.{u} ℂ G) :
    GAlgebra.Crossed μ (Realify.obj A).alg →ₙₐ[ℝ] GAlgebra.Crossed μ A.alg where
  toFun a := (show Lp A.alg.carrier 1 μ from a)
  map_smul' r a := by
    apply HaarCrossedProduct.ext
    filter_upwards [Lp.coeFn_smul r (show Lp (Realify.obj A).alg.carrier 1 μ from a),
      Lp.coeFn_smul (r : ℂ) (show Lp A.alg.carrier 1 μ from a)] with g h₁ h₂
    exact h₁.trans ((algebraMap_smul ℂ r _).symm.trans h₂.symm)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply HaarCrossedProduct.ext
    filter_upwards [HaarCrossedProduct.coe_mul a b,
      HaarCrossedProduct.coe_mul (α := A.alg.action) (μ := μ)
        (show Lp A.alg.carrier 1 μ from a) (show Lp A.alg.carrier 1 μ from b)] with g h₁ h₂
    exact h₁.trans h₂.symm

def crossedRealify (A : Obj.{u} ℂ G) :
    GAlgebra.Crossed μ A.alg →ₙₐ[ℝ] GAlgebra.Crossed μ (Realify.obj A).alg where
  toFun a := (show Lp (Realify.obj A).alg.carrier 1 μ from (show Lp A.alg.carrier 1 μ from a))
  map_smul' r a := by
    apply HaarCrossedProduct.ext
    filter_upwards [Lp.coeFn_smul r (show Lp (Realify.obj A).alg.carrier 1 μ from
        (show Lp A.alg.carrier 1 μ from a)),
      Lp.coeFn_smul (r : ℂ) (show Lp A.alg.carrier 1 μ from a)] with g h₁ h₂
    exact h₂.trans ((algebraMap_smul ℂ r _).trans h₁.symm)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' a b := by
    apply HaarCrossedProduct.ext
    filter_upwards [HaarCrossedProduct.coe_mul a b,
      HaarCrossedProduct.coe_mul (α := (Realify.obj A).alg.action) (μ := μ)
        (show Lp (Realify.obj A).alg.carrier 1 μ from (show Lp A.alg.carrier 1 μ from a))
        (show Lp (Realify.obj A).alg.carrier 1 μ from (show Lp A.alg.carrier 1 μ from b))]
      with g h₁ h₂
    exact h₁.trans h₂.symm

omit [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] [T2Space G] in
theorem continuous_crossedForget (A : Obj.{u} ℂ G) : Continuous (crossedForget μ A) :=
  (AddMonoidHomClass.isometry_of_norm (crossedForget μ A) fun _ => rfl).continuous

omit [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] [T2Space G] in
private theorem continuous_crossedRealify (A : Obj.{u} ℂ G) : Continuous (crossedRealify μ A) :=
  (AddMonoidHomClass.isometry_of_norm (crossedRealify μ A) fun _ => rfl).continuous

omit [BottData ℝ] [NeZero (BottData.d ℝ)]
    [NeZero (BottData.c ℝ)] [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] [T2Space G] in
private theorem crossedForget_natural {A B : Obj.{u} ℂ G} (f : EquivHom A B)
    (a : GAlgebra.Crossed μ (Realify.obj A).alg) :
    crossedForget μ B (crossed μ (Realify.hom f) a) = crossed μ f (crossedForget μ A a) := by
  apply HaarCrossedProduct.ext
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ)
      (Realify.hom f).toHom.toNonUnitalAlgHom (continuous (Realify.hom f))
      (Realify.hom f).equivariant a,
    HaarCrossedProduct.coe_mapCoefficients (μ := μ) f.toHom.toNonUnitalAlgHom
      (continuous f) f.equivariant (crossedForget μ A a)] with g h₁ h₂
  exact h₁.trans h₂.symm

variable (K : KScalarComparison.{max u v})

def crossedComparisonK (A : Obj.{u} ℂ G) :
    NonUnitalK.{max u v} ℝ (I := GAlgebra.Crossed μ (Realify.obj A).alg) 0 →+
      NonUnitalK.{max u v} ℂ (I := GAlgebra.Crossed μ A.alg) 0 :=
  (K.equiv (GAlgebra.Crossed μ A.alg)).toAddMonoidHom.comp
    (nonUnitalKComparisonMap (crossedForget μ A) (continuous_crossedForget μ A) 0)

omit [T2Space G] in
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK in
theorem crossedComparisonK_injective (A : Obj.{u} ℂ G) :
    Function.Injective (crossedComparisonK μ K A) := by
  refine (K.equiv (GAlgebra.Crossed μ A.alg)).injective.comp ?_
  have h : (crossedRealify μ A).comp (crossedForget μ A) = NonUnitalAlgHom.id ℝ _ :=
    NonUnitalAlgHom.ext fun _ => rfl
  have hc : Continuous ((crossedRealify μ A).comp (crossedForget μ A)) :=
    (continuous_crossedRealify μ A).comp (continuous_crossedForget μ A)
  have hk : (nonUnitalKComparisonMap (crossedRealify μ A) (continuous_crossedRealify μ A) 0).comp
      (nonUnitalKComparisonMap (crossedForget μ A) (continuous_crossedForget μ A) 0) =
      AddMonoidHom.id _ :=
    (nonUnitalKComparisonMap_comp 0 _ _ _ _ hc).symm.trans
      ((nonUnitalKComparisonMap_congr 0 h hc continuous_id).trans
        (nonUnitalKComparisonMap_id 0 continuous_id))
  exact Function.LeftInverse.injective fun x => DFunLike.congr_fun hk x

omit [T2Space G] in
set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK in
theorem crossedComparisonK_hom {A B : Obj.{u} ℂ G} (f : EquivHom A B)
    (x : NonUnitalK.{max u v} ℝ (I := GAlgebra.Crossed μ (Realify.obj A).alg) 0) :
    crossedComparisonK μ K B
        (nonUnitalKComparisonMap (crossed μ (Realify.hom f))
          (continuous_crossed μ (Realify.hom f)) 0 x) =
      nonUnitalKComparisonMap (crossed μ f) (continuous_crossed μ f) 0
        (crossedComparisonK μ K A x) := by
  have hg : Continuous (realLinear (crossed μ f)) := continuous_crossed μ f
  have h : (crossedForget μ B).comp (crossed μ (Realify.hom f)) =
      (realLinear (crossed μ f)).comp (crossedForget μ A) :=
    NonUnitalAlgHom.ext fun a => crossedForget_natural μ f a
  have hk := nonUnitalKComparisonMap_natural 0 (crossed μ (Realify.hom f))
    (realLinear (crossed μ f)) (crossedForget μ A) (crossedForget μ B)
    (continuous_crossed μ (Realify.hom f)) hg (continuous_crossedForget μ A)
    (continuous_crossedForget μ B) h
  exact (congrArg (K.equiv (GAlgebra.Crossed μ B.alg)) (DFunLike.congr_fun hk x)).trans
    (K.natural _ _ (crossed μ f) (realLinear (crossed μ f)) (fun _ => rfl)
      (continuous_crossed μ f) hg _)

end Bost.Criterion.Haar
