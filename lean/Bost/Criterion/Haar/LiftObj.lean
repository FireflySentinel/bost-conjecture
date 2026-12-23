module

public import Bost.Criterion.Haar.Lift

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

section Homs

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def kHom (j : ℤ) {B C : BanachAlgebraObject.{w} 𝕜}
    (f : (BanachAlgebraObject.kFunctor j).obj B ⟶ (BanachAlgebraObject.kFunctor j).obj C) :
    NonUnitalK 𝕜 (I := B.A) j →+ NonUnitalK 𝕜 (I := C.A) j := f.hom

omit [NeZero (BottData.c 𝕜)] in
theorem kHom_comp (j : ℤ) {B C D : BanachAlgebraObject.{w} 𝕜}
    (f : (BanachAlgebraObject.kFunctor j).obj B ⟶ (BanachAlgebraObject.kFunctor j).obj C)
    (g : (BanachAlgebraObject.kFunctor j).obj C ⟶ (BanachAlgebraObject.kFunctor j).obj D) :
    kHom j (f ≫ g) = (kHom j g).comp (kHom j f) := rfl

omit [NeZero (BottData.c 𝕜)] in
theorem kHom_map (j : ℤ) {B C : BanachAlgebraObject.{w} 𝕜} (g : B ⟶ C) :
    kHom j ((BanachAlgebraObject.kFunctor j).map g) =
      nonUnitalKComparisonMap g.hom g.continuous j := rfl

variable {D E F H : Type w} [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D]
  [SMulCommClass 𝕜 D D] [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E]
  [SMulCommClass 𝕜 E E] [NonUnitalNormedRing F] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 F F]
  [SMulCommClass 𝕜 F F] [NonUnitalNormedRing H] [NormedSpace 𝕜 H] [IsScalarTower 𝕜 H H]
  [SMulCommClass 𝕜 H H]

omit [NeZero (BottData.c 𝕜)] in
theorem kComparison_inverse (j : ℤ) (f : D →ₙₐ[𝕜] E) (g : E →ₙₐ[𝕜] D) (hf : Continuous f)
    (hg : Continuous g) (e : ∀ a, g (f a) = a) (x : NonUnitalK 𝕜 (I := D) j) :
    nonUnitalKComparisonMap g hg j (nonUnitalKComparisonMap f hf j x) = x := by
  have h : g.comp f = NonUnitalAlgHom.id 𝕜 D := NonUnitalAlgHom.ext e
  have hc := nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)
  have hn : Continuous (NonUnitalAlgHom.id 𝕜 D) := continuous_id
  have hi := (nonUnitalKComparisonMap_congr j h (hg.comp hf) hn).trans
    (nonUnitalKComparisonMap_id j hn)
  exact DFunLike.congr_fun (hc.symm.trans hi) x

omit [NeZero (BottData.c 𝕜)] in
theorem kComparison_three (j : ℤ) (f : D →ₙₐ[𝕜] E) (g : E →ₙₐ[𝕜] F) (k : F →ₙₐ[𝕜] H)
    (h : D →ₙₐ[𝕜] H) (hf : Continuous f) (hg : Continuous g) (hk : Continuous k)
    (hh : Continuous h) (e : ∀ a, k (g (f a)) = h a) :
    (nonUnitalKComparisonMap k hk j).comp
        ((nonUnitalKComparisonMap g hg j).comp (nonUnitalKComparisonMap f hf j)) =
      nonUnitalKComparisonMap h hh j := by
  have he : k.comp (g.comp f) = h := NonUnitalAlgHom.ext e
  have h₁ := nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)
  have h₂ := nonUnitalKComparisonMap_comp j (g.comp f) k (hg.comp hf) hk (hk.comp (hg.comp hf))
  rw [nonUnitalKComparisonMap_congr j he (hk.comp (hg.comp hf)) hh, h₁] at h₂
  exact h₂.symm

def kSandwich (j : ℤ) {B C : BanachAlgebraObject.{w} 𝕜} {D' E' : Type w}
    [NonUnitalNormedRing D'] [NormedSpace 𝕜 D'] [IsScalarTower 𝕜 D' D'] [SMulCommClass 𝕜 D' D']
    [NonUnitalNormedRing E'] [NormedSpace 𝕜 E'] [IsScalarTower 𝕜 E' E'] [SMulCommClass 𝕜 E' E']
    (a : D' →ₙₐ[𝕜] B.A) (ha : Continuous a) (b : C.A →ₙₐ[𝕜] E') (hb : Continuous b)
    (m : (BanachAlgebraObject.kFunctor j).obj B ⟶ (BanachAlgebraObject.kFunctor j).obj C) :
    NonUnitalK 𝕜 (I := D') j →+ NonUnitalK 𝕜 (I := E') j :=
  (nonUnitalKComparisonMap b hb j).comp ((kHom j m).comp (nonUnitalKComparisonMap a ha j))

omit [NeZero (BottData.c 𝕜)] in
theorem kSandwich_map (j : ℤ) {B C : BanachAlgebraObject.{w} 𝕜} {D' E' : Type w}
    [NonUnitalNormedRing D'] [NormedSpace 𝕜 D'] [IsScalarTower 𝕜 D' D'] [SMulCommClass 𝕜 D' D']
    [NonUnitalNormedRing E'] [NormedSpace 𝕜 E'] [IsScalarTower 𝕜 E' E'] [SMulCommClass 𝕜 E' E']
    (a : D' →ₙₐ[𝕜] B.A) (ha : Continuous a) (b : C.A →ₙₐ[𝕜] E') (hb : Continuous b)
    (g : B ⟶ C) (h : D' →ₙₐ[𝕜] E') (hh : Continuous h) (e : ∀ x, b (g.hom (a x)) = h x) :
    kSandwich j a ha b hb ((BanachAlgebraObject.kFunctor j).map g) =
      nonUnitalKComparisonMap h hh j :=
  kComparison_three j a g.hom b h ha g.continuous hb hh e

omit [NeZero (BottData.c 𝕜)] in
theorem kSandwich_comp (j : ℤ) {B C M : BanachAlgebraObject.{w} 𝕜} {D' E' F' : Type w}
    [NonUnitalNormedRing D'] [NormedSpace 𝕜 D'] [IsScalarTower 𝕜 D' D'] [SMulCommClass 𝕜 D' D']
    [NonUnitalNormedRing E'] [NormedSpace 𝕜 E'] [IsScalarTower 𝕜 E' E'] [SMulCommClass 𝕜 E' E']
    [NonUnitalNormedRing F'] [NormedSpace 𝕜 F'] [IsScalarTower 𝕜 F' F'] [SMulCommClass 𝕜 F' F']
    (a : D' →ₙₐ[𝕜] B.A) (ha : Continuous a) (b : C.A →ₙₐ[𝕜] E') (hb : Continuous b)
    (c : E' →ₙₐ[𝕜] C.A) (hc : Continuous c) (d : M.A →ₙₐ[𝕜] F') (hd : Continuous d)
    (e : ∀ x, c (b x) = x)
    (m : (BanachAlgebraObject.kFunctor j).obj B ⟶ (BanachAlgebraObject.kFunctor j).obj C)
    (n : (BanachAlgebraObject.kFunctor j).obj C ⟶ (BanachAlgebraObject.kFunctor j).obj M) :
    kSandwich j a ha d hd (m ≫ n) =
      (kSandwich j c hc d hd n).comp (kSandwich j a ha b hb m) := by
  apply AddMonoidHom.ext
  intro x
  exact congrArg (fun y => nonUnitalKComparisonMap d hd j (kHom j n y))
    (kComparison_inverse j b c hb hc e (kHom j m (nonUnitalKComparisonMap a ha j x))).symm

end Homs

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]

variable [NeZero (BottData.c 𝕜)]

attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap

def toCrossed (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] (hA : A.Admissible) :
    (algebra μ (Obj.mk A hA)).A →ₙₐ[𝕜] GAlgebra.Crossed μ A where
  toFun a := a
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def fromCrossed (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] (hA : A.Admissible) :
    GAlgebra.Crossed μ A →ₙₐ[𝕜] (algebra μ (Obj.mk A hA)).A where
  toFun a := a
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G]
  [NeZero (BottData.c 𝕜)] in
theorem continuous_toCrossed (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    (hA : A.Admissible) : Continuous (toCrossed μ A hA) := continuous_id

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [LocallyCompactSpace G] [T2Space G]
  [NeZero (BottData.c 𝕜)] in
theorem continuous_fromCrossed (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    (hA : A.Admissible) : Continuous (fromCrossed μ A hA) := continuous_id

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem lift_obj_eq (j : ℤ) (X : Obj.{u} 𝕜 G) :
    (lift μ j).obj X = (BanachAlgebraObject.kFunctor.{max u v} j).obj (algebra μ X) := rfl

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
def liftHom (j : ℤ) {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) :
    (BanachAlgebraObject.kFunctor.{max u v} j).obj (algebra μ X) ⟶
      (BanachAlgebraObject.kFunctor.{max u v} j).obj (algebra μ Y) := (lift μ j).map x

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem liftHom_comp (j : ℤ) {X Y Z : Obj.{u} 𝕜 G} (x : X ⟶ Y) (y : Y ⟶ Z) :
    liftHom μ j (x ≫ y) = liftHom μ j x ≫ liftHom μ j y := (lift μ j).map_comp x y

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem liftHom_ofHom (j : ℤ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    liftHom μ j (ofHom f) = (BanachAlgebraObject.kFunctor.{max u v} j).map (algebraMap μ f) :=
  lift_hom μ j f

def liftKAlg (j : ℤ) (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (x : Obj.mk A hA ⟶ Obj.mk B hB) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) j →+
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) j :=
  kSandwich.{max u v} j (B := algebra μ (Obj.mk A hA)) (C := algebra μ (Obj.mk B hB))
    (fromCrossed μ A hA) (continuous_fromCrossed μ A hA) (toCrossed μ B hB)
    (continuous_toCrossed μ B hB) (liftHom μ j x)

def liftK (j : ℤ) {X Y : Obj.{u} 𝕜 G} (x : X ⟶ Y) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ X.alg) j →+
      NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ Y.alg) j :=
  liftKAlg μ j X.alg Y.alg X.admissible Y.admissible x

theorem liftKAlg_comp (j : ℤ) (A B C : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] [C.action.StronglyContinuous] (hA : A.Admissible)
    (hB : B.Admissible) (hC : C.Admissible) (x : Obj.mk A hA ⟶ Obj.mk B hB)
    (y : Obj.mk B hB ⟶ Obj.mk C hC) :
    liftKAlg μ j A C hA hC (x ≫ y) =
      (liftKAlg μ j B C hB hC y).comp (liftKAlg μ j A B hA hB x) :=
  (congrArg (fun m => kSandwich.{max u v} j (B := algebra μ (Obj.mk A hA))
      (C := algebra μ (Obj.mk C hC)) (fromCrossed μ A hA) (continuous_fromCrossed μ A hA)
      (toCrossed μ C hC) (continuous_toCrossed μ C hC) m)
    (liftHom_comp μ j x y)).trans
  (kSandwich_comp.{max u v} j (B := algebra μ (Obj.mk A hA)) (C := algebra μ (Obj.mk B hB))
    (M := algebra μ (Obj.mk C hC)) (fromCrossed μ A hA) (continuous_fromCrossed μ A hA)
    (toCrossed μ B hB) (continuous_toCrossed μ B hB) (fromCrossed μ B hB)
    (continuous_fromCrossed μ B hB) (toCrossed μ C hC) (continuous_toCrossed μ C hC)
    (fun _ => rfl) (liftHom μ j x) (liftHom μ j y))

theorem liftKAlg_ofHom (j : ℤ) (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (f : EquivHom (Obj.mk A hA) (Obj.mk B hB))
    (φ : GAlgebra.Crossed μ A →ₙₐ[𝕜] GAlgebra.Crossed μ B) (hφ : Continuous φ)
    (e : ∀ x, toCrossed μ B hB ((algebraMap μ f).hom (fromCrossed μ A hA x)) = φ x) :
    liftKAlg μ j A B hA hB (ofHom f) = nonUnitalKComparisonMap φ hφ j :=
  (congrArg (fun m => kSandwich.{max u v} j (B := algebra μ (Obj.mk A hA))
      (C := algebra μ (Obj.mk B hB)) (fromCrossed μ A hA) (continuous_fromCrossed μ A hA)
      (toCrossed μ B hB) (continuous_toCrossed μ B hB) m)
    (liftHom_ofHom μ j f)).trans
  (kSandwich_map.{max u v} j (B := algebra μ (Obj.mk A hA)) (C := algebra μ (Obj.mk B hB))
    (fromCrossed μ A hA) (continuous_fromCrossed μ A hA) (toCrossed μ B hB)
    (continuous_toCrossed μ B hB) (algebraMap μ f) φ hφ e)

theorem liftK_comp (j : ℤ) {X Y Z : Obj.{u} 𝕜 G} (x : X ⟶ Y) (y : Y ⟶ Z) :
    liftK μ j (x ≫ y) = (liftK μ j y).comp (liftK μ j x) :=
  liftKAlg_comp μ j X.alg Y.alg Z.alg X.admissible Y.admissible Z.admissible x y

theorem liftK_ofHom (j : ℤ) {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    liftK μ j (ofHom f) = nonUnitalKComparisonMap.{max u v, max u v} (𝕜 := 𝕜)
      (E := GAlgebra.Crossed μ X.alg) (R := GAlgebra.Crossed μ Y.alg)
      (crossed μ f) (continuous_crossed μ f) j :=
  liftKAlg_ofHom μ j X.alg Y.alg X.admissible Y.admissible f (crossed μ f)
    (continuous_crossed μ f) fun _ => rfl

end Bost.Criterion.Haar
