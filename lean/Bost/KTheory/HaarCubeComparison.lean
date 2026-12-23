module

public import Bost.KTheory.SuspensionSectionsK
public import Bost.KTheory.SuspensionNaturality
public import Bost.LocallyCompact.HaarSuspensionK

@[expose] public section

noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup
open scoped Classical unitInterval ZeroAtInfty Topology Bost.LocallyCompact.HaarCrossedProduct
open Set Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.LocallyCompact.CellBoundary

namespace Bost.KTheory
open HaarCrossedProduct (mapCoefficients coe_mapCoefficients continuous_mapCoefficients
  mapCoefficients_comp mapCoefficients_congr mapCoefficients_id suspensionSections
  haarSuspensionComparison continuous_haarSuspensionComparison haarSuspensionK_bijective)

set_option backward.isDefEq.respectTransparency false

section ComposedK

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {X Y Z : Type*} [NonUnitalNormedRing X] [NormedSpace 𝕜 X]
  [IsScalarTower 𝕜 X X] [SMulCommClass 𝕜 X X]
  [NonUnitalNormedRing Y] [NormedSpace 𝕜 Y] [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y]
  [NonUnitalNormedRing Z] [NormedSpace 𝕜 Z] [IsScalarTower 𝕜 Z Z] [SMulCommClass 𝕜 Z Z]

theorem nonUnitalKComparisonMap_comp_bijective (f : X →ₙₐ[𝕜] Y) (g : Y →ₙₐ[𝕜] Z)
    (hf : Continuous f) (hg : Continuous g) (j : ℤ)
    (hF : Function.Bijective (nonUnitalKComparisonMap f hf j))
    (hG : Function.Bijective (nonUnitalKComparisonMap g hg j)) :
    Function.Bijective (nonUnitalKComparisonMap (g.comp f) (hg.comp hf) j) := by
  have e := nonUnitalKComparisonMap_comp j f g hf hg (hg.comp hf)
  exact e.symm ▸ (hG.comp hF)

omit [IsScalarTower 𝕜 Y Y] [SMulCommClass 𝕜 Y Y] in
theorem comparison_bijective_of_composite [NeZero (BottData.c 𝕜)]
    (f : X →ₙₐ[𝕜] Y) (g : Y →ₙₐ[𝕜] Z) (d : X →ₙₐ[𝕜] Z)
    (h : d = g.comp f) (hf : Isometry f) (hg : Isometry g)
    (hs : Function.Surjective f) (ht : Function.Surjective g) (hd : Continuous d) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap d hd j) := by
  subst d
  exact nonUnitalKComparisonMap_bijective (g.comp f) (hg.isEmbedding.comp hf.isEmbedding)
    (ht.comp hs) hd j

end ComposedK

section CrossedIso

variable {𝕜 : Type} [RCLike 𝕜] {G A D : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [NormedSpace ℝ D] [IsScalarTower ℝ 𝕜 D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
  [CompleteSpace A] [CompleteSpace D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G D}
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  (f : A →ₙₐ[𝕜] D) (hf : Isometry f)
  (h : ∀ g a, f (α g a) = β g (f a))

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem haar_isometry_of_coefficients : Isometry (mapCoefficients (μ := μ) f hf.continuous h) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  rw [HaarCrossedProduct.norm_eq,HaarCrossedProduct.norm_eq a]
  apply integral_congr_ae
  filter_upwards [coe_mapCoefficients (μ := μ) f hf.continuous h a] with g hg
  rw [hg]
  simpa only [map_zero,dist_zero_right] using hf.dist_eq (a g) 0

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower ℝ 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] in
theorem haar_surjective_of_coefficients (hs : Function.Surjective f) :
    Function.Surjective (mapCoefficients (μ := μ) f hf.continuous h) := by
  let e := comparisonHomeomorph f hf.isEmbedding hs
  let g := f.inverse e.symm e.symm_apply_apply e.apply_symm_apply
  have hg : Continuous g := e.symm.continuous
  have hfg (a : D) : f (g a) = a := e.apply_symm_apply a
  have he (k : G) (a : D) : g (β k a) = α k (g a) := by
    apply hf.injective
    rw [hfg,h,hfg]
  intro a
  refine ⟨mapCoefficients (μ := μ) g hg he a,?_⟩
  apply HaarCrossedProduct.ext
  filter_upwards [coe_mapCoefficients (μ := μ) g hg he a,
    coe_mapCoefficients (μ := μ) f hf.continuous h (mapCoefficients (μ := μ) g hg he a)]
    with k hg' hf'
  exact hf'.trans ((congrArg f hg').trans (hfg _))

end CrossedIso

section Cubic

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} {A : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [CompleteSpace A] [StarRing A] [CStarRing A]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G)
  [IsMulLeftInvariant μ] [SFinite μ]

local notation "Fiber" => HaarCrossedProduct α μ
local notation "Act" n:arg => Statement.suspensionAction α n
local notation "Haar" n:arg => HaarCrossedProduct (Act n) μ
local notation "SAct" n:arg => HaarCrossedProduct.suspensionAction (Act n)
local notation "HaarS" n:arg => HaarCrossedProduct (SAct n) μ

local instance cubeActionStrong (n : ℕ) : (Act n).StronglyContinuous where
  continuous_orbit f := by
    let F : C(G × (Fin n → I), A) :=
      ⟨fun p => α p.1 (extendZeroC0 (isOpen_openCube n) f p.2),
        α.continuous_uncurry.comp (continuous_fst.prodMk
          ((extendZeroC0 (isOpen_openCube n) f).continuous.comp continuous_snd))⟩
    have h (g : G) (x : Fin n → I) (hx : x ∉ openCube n) : F.curry g x = 0 := by
      change α g (extendZeroC0 (isOpen_openCube n) f x) = 0
      rw [extendZeroC0_apply_of_notMem _ _ _ hx, map_zero]
    have hc := (continuous_restrictInterior (U := openCube n) (A := A)).comp
      (F.curry.continuous.subtype_mk h)
    refine hc.congr ?_
    intro g
    apply ZeroAtInftyContinuousMap.ext
    intro x
    change α g (extendZeroC0 (isOpen_openCube n) f x.val) = α g (f x)
    rw [extendZeroC0_apply_of_mem _ _ _ x.property]

local instance fiberNormedSpaceReal : NormedSpace ℝ Fiber := inferInstanceAs (NormedSpace ℝ (Lp A 1 μ))

local instance fiberScalarTowerReal : IsScalarTower ℝ 𝕜 Fiber :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 (Lp A 1 μ))

local instance fiberRealTower : IsScalarTower ℝ Fiber Fiber where
  smul_assoc r x y := by
    change (r • x) * y = r • (x * y)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r x,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) r (x * y),smul_mul_assoc]

local instance fiberRealComm : SMulCommClass ℝ Fiber Fiber where
  smul_comm r x y := by
    change r • (x * y) = x * (r • y)
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) r y,
      RCLike.real_smul_eq_coe_smul (K := 𝕜) r (x * y),mul_smul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [StarRing A] [CStarRing A] [α.StronglyContinuous] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeCurrying_equivariant (n : ℕ) (g : G) (f : Susp (n + 1) A) :
    cubeCurryingHom (𝕜 := 𝕜) n ((Statement.suspensionAction α (n+1)) g f) =
      (HaarCrossedProduct.suspensionAction (Statement.suspensionAction α n)) g (cubeCurryingHom (𝕜 := 𝕜) n f) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  apply cube_evaluate_injective (𝕜 := 𝕜) n
  intro s
  change evaluateInterior (𝕜 := 𝕜) (isOpen_openCube n) s ((cubeCurrying (𝕜 := 𝕜) n ((Statement.suspensionAction α (n+1)) g f)).val t) =
    evaluateInterior (𝕜 := 𝕜) (isOpen_openCube n) s ((Statement.suspensionAction α n) g ((cubeCurrying (𝕜 := 𝕜) n f).val t))
  have h (m : ℕ) (s : Fin m → I) (f : Susp m A) :
      evaluateInterior (𝕜 := 𝕜) (isOpen_openCube m) s ((Statement.suspensionAction α m) g f) =
        α g (evaluateInterior (𝕜 := 𝕜) (isOpen_openCube m) s f) := by
    change extendZeroC0 (isOpen_openCube m) ((Statement.suspensionAction α m) g f) s = α g (extendZeroC0 (isOpen_openCube m) f s)
    by_cases hs : s ∈ openCube m
    · rw [extendZeroC0_apply_of_mem _ _ _ hs,extendZeroC0_apply_of_mem _ _ _ hs]
      rfl
    · rw [extendZeroC0_apply_of_notMem _ _ _ hs,extendZeroC0_apply_of_notMem _ _ _ hs,map_zero]
  rw [cubeCurrying_evaluate,h,h,cubeCurrying_evaluate]

def haarCubeCurry (n : ℕ) : Haar (n + 1) →ₙₐ[𝕜] HaarS n :=
  mapCoefficients (α := Act (n + 1)) (β := SAct n) (μ := μ) (cubeCurryingHom n)
    (cubeCurryingHom_isometry n).continuous (cubeCurrying_equivariant α n)

def haarCubeZero : Haar 0 →ₙₐ[𝕜] Fiber :=
  mapCoefficients (α := Act 0) (β := α) (μ := μ) cubeZeroEval cubeZeroEval_isometry.continuous
    (fun _ _ => rfl)

def cubeUncurryingHom (n : ℕ) :
    ↥(suspensionSections (𝕜 := 𝕜) (A := Susp n Fiber)) →ₙₐ[𝕜] Susp (n + 1) Fiber :=
  (cubeCurryingHom n).inverse (cubeUncurrying n)
    (cubeCurrying_leftInverse n) (cubeCurrying_rightInverse n)

omit [StarRing A] [CStarRing A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeUncurryingHom_isometry (n : ℕ) : Isometry (cubeUncurryingHom α μ n) := by
  intro a b
  rw [← (cubeCurryingHom_isometry (𝕜 := 𝕜) (A := Fiber) n).edist_eq,
    show cubeCurryingHom (𝕜 := 𝕜) n (cubeUncurryingHom α μ n a) = a from cubeCurrying_rightInverse n a,
    show cubeCurryingHom (𝕜 := 𝕜) n (cubeUncurryingHom α μ n b) = b from cubeCurrying_rightInverse n b]

def cubeZeroConstHom : Fiber →ₙₐ[𝕜] Susp 0 Fiber :=
  (cubeZeroEval (𝕜 := 𝕜) (A := Fiber)).inverse cubeZeroConst
    (fun _ => (cubeZeroEval_isometry (𝕜 := 𝕜) (A := Fiber)).injective rfl) (fun _ => rfl)

omit [StarRing A] [CStarRing A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroConstHom_isometry : Isometry (cubeZeroConstHom α μ) := by
  intro a b
  rw [← (cubeZeroEval_isometry (𝕜 := 𝕜) (A := Fiber)).edist_eq]
  rfl

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeCurry_isometry (n : ℕ) : Isometry (haarCubeCurry α μ n) :=
  haar_isometry_of_coefficients (α := Act (n+1)) (β := SAct n) μ (cubeCurryingHom n)
    (cubeCurryingHom_isometry n) (cubeCurrying_equivariant α n)

omit [StarRing A] [CStarRing A] [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeZero_isometry : Isometry (haarCubeZero α μ) :=
  haar_isometry_of_coefficients (α := Act 0) (β := α) μ cubeZeroEval cubeZeroEval_isometry (fun _ _ => rfl)

def haarCubeComparisonStep (n : ℕ) (d : Haar n →ₙₐ[𝕜] Susp n Fiber) (hd : Continuous d) :
    Haar (n + 1) →ₙₐ[𝕜] Susp (n + 1) Fiber :=
  (cubeUncurryingHom α μ n).comp ((suspensionSectionMap d hd).comp
    ((haarSuspensionComparison (Act n) μ).comp (haarCubeCurry α μ n)))

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_haarCubeComparisonStep (n : ℕ) (d : Haar n →ₙₐ[𝕜] Susp n Fiber)
    (hd : Continuous d) : Continuous (haarCubeComparisonStep α μ n d hd) :=
  (cubeUncurryingHom_isometry α μ n).continuous.comp
    ((continuous_suspensionSectionMap d hd).comp
      ((continuous_haarSuspensionComparison (Act n) μ).comp (haarCubeCurry_isometry α μ n).continuous))

def haarCubeComparisonData : (n : ℕ) → {f : Haar n →ₙₐ[𝕜] Susp n Fiber // Continuous f}
  | 0 => ⟨(cubeZeroConstHom α μ).comp (haarCubeZero α μ),
      (cubeZeroConstHom_isometry α μ).continuous.comp (haarCubeZero_isometry α μ).continuous⟩
  | n + 1 =>
    let d := haarCubeComparisonData n
    ⟨haarCubeComparisonStep α μ n d.val d.property,
      continuous_haarCubeComparisonStep α μ n d.val d.property⟩

def haarCubeComparison (n : ℕ) : Haar n →ₙₐ[𝕜] Susp n Fiber :=
  (haarCubeComparisonData α μ n).val

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_haarCubeComparison (n : ℕ) : Continuous (haarCubeComparison α μ n) :=
  (haarCubeComparisonData α μ n).property

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeComparison_zero :
    haarCubeComparison α μ 0 = (cubeZeroConstHom α μ).comp (haarCubeZero α μ) :=
  rfl

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeComparison_succ (n : ℕ) :
    haarCubeComparison α μ (n+1) = haarCubeComparisonStep α μ n (haarCubeComparison α μ n)
      (continuous_haarCubeComparison α μ n) :=
  rfl

omit [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeComparison_eval (n : ℕ) (t : Fin n → I) (x : Haar n) :
    (fun g => evaluateInterior (𝕜 := 𝕜) (isOpen_openCube n) t (haarCubeComparison α μ n x) g)
      =ᵐ[μ] fun g => evaluateInterior (𝕜 := 𝕜) (isOpen_openCube n) t (x g) := by
  induction n with
  | zero =>
    change (fun g => evaluateInterior (𝕜 := 𝕜) (isOpen_openCube 0) t
      (cubeZeroConst (haarCubeZero α μ x)) g) =ᵐ[μ] _
    rw [cubeZeroEval_evaluate]
    have h := coe_mapCoefficients (α := Act 0) (β := α) (μ := μ)
      (cubeZeroEval (𝕜 := 𝕜) (A := A)) cubeZeroEval_isometry.continuous (fun _ _ => rfl) x
    filter_upwards [h] with g hg
    exact hg.trans (cubeZeroEval_evaluate (𝕜 := 𝕜) (x g) t).symm
  | succ n ih =>
    let s : Fin n → I := fun i => t i.succ
    let y := haarCubeCurry α μ n x
    let z := haarSuspensionComparison (Act n) μ y
    let v := (suspensionSectionMap (haarCubeComparison α μ n) (continuous_haarCubeComparison α μ n)) z
    have hx : haarCubeComparison α μ (n + 1) x = cubeUncurrying n v := by
      rfl
    rw [hx]
    simp only [cubeUncurrying_evaluate]
    have hy := coe_mapCoefficients (α := Act (n+1)) (β := SAct n) (μ := μ) (cubeCurryingHom (𝕜 := 𝕜) (A := A) n)
      (cubeCurryingHom_isometry n).continuous (cubeCurrying_equivariant α n) x
    have hz : (fun g => z.val (t 0) g) =ᵐ[μ] fun g => (y g).val (t 0) := by
      change (fun g => HaarCrossedProduct.evaluatePathAt (Act n) μ (t 0)
        (HaarCrossedProduct.haarSuspensionInclusion (Act n) μ y) g) =ᵐ[μ] _
      filter_upwards [HaarCrossedProduct.evaluatePathAt_ae (Act n) μ
        (HaarCrossedProduct.haarSuspensionInclusion (Act n) μ y) (t 0),
        HaarCrossedProduct.haarSuspensionInclusion_ae (Act n) μ y] with g h₁ h₂
      exact h₁.trans (congrArg (fun w : C(I,Susp n A) => w (t 0)) h₂)
    filter_upwards [ih s (z.val (t 0)),hz,hy] with g hi hg hy
    change evaluateInterior (𝕜 := 𝕜) (isOpen_openCube n) s
      (haarCubeComparison α μ n (z.val (t 0))) g =
      evaluateInterior (𝕜 := 𝕜) (isOpen_openCube (n + 1)) t (x g)
    rw [hi,hg,show (y g).val (t 0) = (cubeCurrying (𝕜 := 𝕜) n (x g)).val (t 0) from
      congrArg (fun w => w.val (t 0)) hy,cubeCurrying_evaluate,finCons_tail]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

def haarCubeKComparison (n : ℕ) (j : ℤ) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := Haar n) («R» := Susp n Fiber)
    (haarCubeComparison α μ n) (continuous_haarCubeComparison α μ n) j

def haarCubeStepKComparison (n : ℕ) (j : ℤ)
    (d : Haar n →ₙₐ[𝕜] Susp n Fiber) (hd : Continuous d) :=
  nonUnitalKComparisonMap (𝕜 := 𝕜) (E := Haar (n+1)) («R» := Susp (n+1) Fiber)
    (haarCubeComparisonStep α μ n d hd) (continuous_haarCubeComparisonStep α μ n d hd) j

omit [StarRing A] [CStarRing A] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem cubeZeroConstHom_surjective : Function.Surjective (cubeZeroConstHom α μ) := by
  intro a
  refine ⟨cubeZeroEval (𝕜 := 𝕜) a, ?_⟩
  apply (cubeZeroEval_isometry (𝕜 := 𝕜) (A := Fiber)).injective
  rfl

omit [StarRing A] [CStarRing A] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeZero_surjective : Function.Surjective (haarCubeZero α μ) :=
  haar_surjective_of_coefficients (α := Act 0) (β := α) μ
    (cubeZeroEval (𝕜 := 𝕜) (A := A)) cubeZeroEval_isometry (fun _ _ => rfl) cubeZeroEval_surjective

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [StarRing A] [CStarRing A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarCubeCurry_surjective (n : ℕ) : Function.Surjective (haarCubeCurry α μ n) :=
  haar_surjective_of_coefficients (α := Act (n+1)) (β := SAct n) μ
    (cubeCurryingHom (𝕜 := 𝕜) (A := A) n) (cubeCurryingHom_isometry n)
    (cubeCurrying_equivariant α n) (cubeCurryingHom_surjective n)

omit [NeZero (BottData.c 𝕜)] [StarRing A] [CStarRing A] in
theorem haarCubeCurry_K_bijective (n : ℕ) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (𝕜 := 𝕜)
      (E := Haar (n+1)) («R» := HaarS n) (haarCubeCurry α μ n)
      (haarCubeCurry_isometry α μ n).continuous j) :=
  nonUnitalKComparisonMap_bijective (haarCubeCurry α μ n)
    (haarCubeCurry_isometry α μ n).isEmbedding (haarCubeCurry_surjective α μ n)
    (haarCubeCurry_isometry α μ n).continuous j

omit [NeZero (BottData.c 𝕜)] [StarRing A] [CStarRing A] in
theorem cubeUncurryingHom_K_bijective (n : ℕ) (j : ℤ) :
    Function.Bijective (nonUnitalKComparisonMap (𝕜 := 𝕜)
      (E := ↥(suspensionSections (𝕜 := 𝕜) (A := Susp n Fiber))) («R» := Susp (n+1) Fiber)
      (cubeUncurryingHom α μ n) (cubeUncurryingHom_isometry α μ n).continuous j) :=
  nonUnitalKComparisonMap_bijective (cubeUncurryingHom α μ n)
    (cubeUncurryingHom_isometry α μ n).isEmbedding
    (cubeCurrying_leftInverse (𝕜 := 𝕜) (A := Fiber) n).surjective
    (cubeUncurryingHom_isometry α μ n).continuous j

omit [StarRing A] [CStarRing A] in
theorem haarCubeK_bijective_zero (j : ℤ) :
    Function.Bijective (haarCubeKComparison α μ 0 j) := by
  have core := comparison_bijective_of_composite (𝕜 := 𝕜) (X := Haar 0) (Y := Fiber)
    (Z := Susp 0 Fiber) (haarCubeZero α μ) (cubeZeroConstHom α μ) (haarCubeComparison α μ 0)
    (haarCubeComparison_zero α μ) (haarCubeZero_isometry α μ) (cubeZeroConstHom_isometry α μ)
    (haarCubeZero_surjective α μ) (cubeZeroConstHom_surjective α μ)
    (continuous_haarCubeComparison α μ 0) j
  exact core

end Cubic

end Bost.KTheory
