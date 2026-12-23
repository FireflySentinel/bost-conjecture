module

public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.Criterion.Haar.PushClass
public import Bost.KTheory.CubeCurrying
public import Bost.Paper.AssemblyUnique

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.Analytic.RelativeK
  Bost.TopK.K
open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct TopSide

universe u v

attribute [local instance] Top.group

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

section Small

open Stages KTheory

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

theorem assembly_bijective_of_assemble_susp (Y : Obj.{u} 𝕜 G) (m : ℕ) (hm : m = 0)
    [(Y.alg.susp m).action.StronglyContinuous] [(Y.alg.susp m).action.PreservesStar]
    [Fact (IsCStar 𝕜 (Y.alg.susp m).carrier)]
    (h : Function.Bijective (Stages.assemble (S := S) (A := Y.alg.susp m) μ)) :
    Function.Bijective (assembly μ S Y) := by
  subst hm
  let Y' : Obj.{u} 𝕜 G := { alg := Y.alg.susp 0, admissible := admissible_susp Y.admissible 0 }
  let g : EquivHom Y Y' :=
    { toHom :=
        { toFun := fun a => cubeZeroConst (A := Y.alg.carrier) a
          map_smul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
          map_zero' := ZeroAtInftyContinuousMap.ext fun _ => rfl
          map_add' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
          map_mul' := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
          map_star' := fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
      equivariant := fun _ _ => ZeroAtInftyContinuousMap.ext fun _ => rfl }
  let g' : EquivHom Y' Y :=
    { toHom :=
        { toFun := fun a => (show Susp 0 Y.alg.carrier from a) zeroCubePoint
          map_smul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          map_mul' := fun _ _ => rfl
          map_star' := fun _ => rfl }
      equivariant := fun _ _ => rfl }
  have h₁ : g.comp g' = EquivHom.id Y := EquivHom.ext fun _ => rfl
  have h₂ : g'.comp g = EquivHom.id Y' := EquivHom.ext fun a =>
    ZeroAtInftyContinuousMap.ext fun x => by
      change (show Susp 0 Y.alg.carrier from a) zeroCubePoint =
        (show Susp 0 Y.alg.carrier from a) x
      have : x = zeroCubePoint := Subtype.ext (funext fun i => i.elim0)
      rw [this]
  have k₁ : ofHom g ≫ ofHom g' = 𝟙 Y := by rw [← ofHom_comp, h₁, ofHom_id]
  have k₂ : ofHom g' ≫ ofHom g = 𝟙 Y' := by rw [← ofHom_comp, h₂, ofHom_id]
  have hinv {A B : Obj.{u} 𝕜 G} (a : A ⟶ B) (b : B ⟶ A) (hab : a ≫ b = 𝟙 A)
      (x : Top.space S A) : Top.map S b (Top.map S a x) = x := by
    refine Top.induction (P := fun z => Top.map S b (Top.map S a z) = z) ?_ x
    intro V y
    rw [Top.map_stage, Top.map_stage, Category.assoc, hab, Category.comp_id]
  have ht : Function.Bijective (Top.map S (ofHom g)) :=
    ⟨Function.LeftInverse.injective (g := Top.map S (ofHom g')) (hinv _ _ k₁),
      Function.RightInverse.surjective (g := Top.map S (ofHom g')) (hinv _ _ k₂)⟩
  let f : Arrow Y Y'.alg := ⟨g.toHom, g.equivariant⟩
  have htop (x : Top.space S Y) : f.top S x = Top.map S (ofHom g) x := by
    refine Top.induction (P := fun z => f.top S z = Top.map S (ofHom g) z) ?_ x
    intro V a
    obtain ⟨z, rfl⟩ := cls_surjective a
    rw [f.top_push (f.proof z), Top.map_stage, push_cls (f := g) (z := f.cycle z) (f.proof z)]
    rfl
  have hinv' (a : EquivHom Y Y') (b : EquivHom Y' Y)
      (hab : ∀ x, b.toHom (a.toHom x) = x) (c : NonUnitalK.{max u v} 𝕜
        (I := GAlgebra.Crossed μ Y.alg) 0) : Arrow.homK μ b (Arrow.homK μ a c) = c := by
    refine kComparison_inverse 0 (crossed μ a) (crossed μ b) (continuous_crossed μ a)
      (continuous_crossed μ b) (fun w => ?_) c
    apply HaarCrossedProduct.ext
    filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) b.toHom.toNonUnitalAlgHom
      (Haar.continuous b) b.equivariant (crossed μ a w),
      HaarCrossedProduct.coe_mapCoefficients (μ := μ) a.toHom.toNonUnitalAlgHom
      (Haar.continuous a) a.equivariant w] with x x₁ x₂
    exact x₁.trans ((congrArg b.toHom x₂).trans (hab _))
  have hinv'' (a : EquivHom Y' Y) (b : EquivHom Y Y')
      (hab : ∀ x, b.toHom (a.toHom x) = x) (c : NonUnitalK.{max u v} 𝕜
        (I := GAlgebra.Crossed μ Y'.alg) 0) : Arrow.homK μ b (Arrow.homK μ a c) = c := by
    refine kComparison_inverse 0 (crossed μ a) (crossed μ b) (continuous_crossed μ a)
      (continuous_crossed μ b) (fun w => ?_) c
    apply HaarCrossedProduct.ext
    filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) b.toHom.toNonUnitalAlgHom
      (Haar.continuous b) b.equivariant (crossed μ a w),
      HaarCrossedProduct.coe_mapCoefficients (μ := μ) a.toHom.toNonUnitalAlgHom
      (Haar.continuous a) a.equivariant w] with x x₁ x₂
    exact x₁.trans ((congrArg b.toHom x₂).trans (hab _))
  have hk : Function.Bijective (Arrow.homK μ g) :=
    ⟨Function.LeftInverse.injective (g := Arrow.homK μ g')
        (hinv' g g' fun x => DFunLike.congr_fun (congrArg EquivHom.toHom h₁) x),
      Function.RightInverse.surjective (g := Arrow.homK μ g')
        (hinv'' g' g fun x => DFunLike.congr_fun (congrArg EquivHom.toHom h₂) x)⟩
  have hcomp : ⇑(Arrow.homK μ g) ∘ ⇑(assembly μ S Y) =
      Stages.assemble (S := S) (A := Y'.alg) μ ∘ ⇑(Top.map S (ofHom g)) :=
    funext fun x => (assemble_top μ f x).symm.trans
      (congrArg (Stages.assemble (S := S) (A := Y'.alg) μ) (htop x))
  refine (Function.Bijective.of_comp_iff' hk _).mp ?_
  rw [hcomp]
  exact h.comp ht

theorem separableAssemblyAt_of_bostAt (h : BostAt.{u,v} 𝕜 μ) : SeparableAssemblyAt.{u,v} 𝕜 μ := by
  intro S _ _ _ _ _ _ _ hS Y
  have : Y.alg.action.PreservesStar := Y.admissible.1
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  refine ((h S hS Y.alg Y.admissible.1 Y.admissible.2.1 0).2
    (descent.{u,v} (𝕜 := 𝕜) μ) (isDescent.{u,v} (𝕜 := 𝕜) μ)).elim fun m hm => ?_
  have : (Y.alg.susp (degreeDim 𝕜 0)).action.StronglyContinuous :=
    Suspension.stronglyContinuous_suspensionAction Y.alg.action _
  have : (Y.alg.susp (degreeDim 𝕜 0)).action.PreservesStar :=
    (admissible_susp Y.admissible (degreeDim 𝕜 0)).1
  have : Fact (IsCStar 𝕜 (Y.alg.susp (degreeDim 𝕜 0)).carrier) :=
    ⟨(admissible_susp Y.admissible (degreeDim 𝕜 0)).2.1⟩
  have k := Paper.assembly_unique (descent.{u,v} (𝕜 := 𝕜) μ) m (Stages.allDegrees (A := Y.alg) (S := S) μ 0) hm.1
    (Stages.isAssembly (A := Y.alg) (S := S) μ 0 (descent.{u,v} (𝕜 := 𝕜) μ)
      (isDescent.{u,v} (𝕜 := 𝕜) μ))
  have hb : Function.Bijective (Stages.allDegrees (A := Y.alg) (S := S) μ 0) :=
    Eq.mp (congrArg Function.Bijective k) hm.2
  have hsus : Function.Bijective (Stages.suspended (A := Y.alg) μ 0) := by
    have h₀ := uncurryingKMap_bijective μ Y.alg 0
    exact h₀
  have hasm : Function.Bijective
      (Stages.assemble (S := S) (A := Y.alg.susp (degreeDim 𝕜 0)) μ) :=
    (Function.Bijective.of_comp_iff' hsus _).mp hb
  exact assembly_bijective_of_assemble_susp μ Y (degreeDim 𝕜 0) (by simp [degreeDim]) hasm

end Small

end Bost.Criterion.Haar
