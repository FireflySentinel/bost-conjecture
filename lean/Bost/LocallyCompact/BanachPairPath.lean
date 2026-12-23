module

public import Bost.LocallyCompact.HaarBanachPairMorphism
public import Bost.LocallyCompact.HaarWeightedPath

@[expose] public section

noncomputable section
open scoped unitInterval
open ContinuousLinearMap

namespace Bost.Analytic.BanachPair

variable {𝕜 : Type} [RCLike 𝕜]

def sectionBilinear {V W U : Type*}
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    [NormedAddCommGroup U] [NormedSpace 𝕜 U] (T : V →L[𝕜] W →L[𝕜] U) :
    C(I, V) →L[𝕜] C(I, W) →L[𝕜] C(I, U) :=
  LinearMap.mkContinuous₂
    { toFun x :=
        { toFun y := ⟨fun t => T (x t) (y t), (T.continuous.comp x.continuous).clm_apply y.continuous⟩
          map_add' y z := ContinuousMap.ext fun t => map_add (T (x t)) (y t) (z t)
          map_smul' a y := ContinuousMap.ext fun t => map_smul (T (x t)) a (y t) }
      map_add' x y := LinearMap.ext fun z => ContinuousMap.ext fun t =>
        show T (x t + y t) (z t) = T (x t) (z t) + T (y t) (z t) by rw [map_add, add_apply]
      map_smul' a x := LinearMap.ext fun y => ContinuousMap.ext fun t =>
        show T (a • x t) (y t) = a • T (x t) (y t) by rw [map_smul, smul_apply] }
    ‖T‖ (fun x y => by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro t
      exact ((T (x t)).le_opNorm (y t)).trans
        (mul_le_mul (((T.le_opNorm (x t)).trans
          (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm t) (norm_nonneg T)))) (y.norm_coe_le_norm t)
          (norm_nonneg _) (by positivity)))

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace 𝕜 B] (E : BanachPair 𝕜 B)

def pathPair : BanachPair 𝕜 C(I, B) where
  Left := C(I, E.Left)
  Right := C(I, E.Right)
  left := sectionBilinear E.left
  right := sectionBilinear E.right
  pairing := sectionBilinear E.pairing
  left_mul a b x := ContinuousMap.ext fun t => E.left_mul (a t) (b t) (x t)
  right_mul a b x := ContinuousMap.ext fun t => E.right_mul (a t) (b t) (x t)
  pairing_left a x y := ContinuousMap.ext fun t => E.pairing_left (a t) (x t) (y t)
  pairing_right a x y := ContinuousMap.ext fun t => E.pairing_right (a t) (x t) (y t)
  pairing_bound x y := (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg x) (norm_nonneg y))).mpr fun t =>
    (E.pairing_bound (x t) (y t)).trans (mul_le_mul (x.norm_coe_le_norm t) (y.norm_coe_le_norm t)
      (norm_nonneg _) (norm_nonneg _))

instance pathPairLeftReal [NormedSpace ℝ E.Left] : NormedSpace ℝ E.pathPair.Left :=
  inferInstanceAs (NormedSpace ℝ C(I, E.Left))

instance pathPairRightReal [NormedSpace ℝ E.Right] : NormedSpace ℝ E.pathPair.Right :=
  inferInstanceAs (NormedSpace ℝ C(I, E.Right))

instance pathPairLeftScalarTower [NormedSpace ℝ E.Left] [IsScalarTower ℝ 𝕜 E.Left] :
    IsScalarTower ℝ 𝕜 E.pathPair.Left :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 C(I, E.Left))

instance pathPairRightScalarTower [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Right] :
    IsScalarTower ℝ 𝕜 E.pathPair.Right :=
  inferInstanceAs (IsScalarTower ℝ 𝕜 C(I, E.Right))

def pathPairEvaluation (t : I) :
    MapOver (Bost.LocallyCompact.WeightedHaarCrossedProduct.pathEvalAlgHom (𝕜 := 𝕜) t) E.pathPair E where
  left := ContinuousMap.evalCLM 𝕜 t
  right := ContinuousMap.evalCLM 𝕜 t
  left_action _ _ := rfl
  right_action _ _ := rfl
  pairing _ _ := rfl

def constSection {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] : V →L[𝕜] C(I, V) :=
  LinearMap.mkContinuous
    { toFun v := ContinuousMap.const I v
      map_add' _ _ := ContinuousMap.ext fun _ => rfl
      map_smul' _ _ := ContinuousMap.ext fun _ => rfl }
    1 (fun v => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg v)).mpr (fun _ => le_rfl))

@[simp] theorem pathPairEvaluation_left_const (t : I) (x : E.Left) :
    (E.pathPairEvaluation t).left (constSection (𝕜 := 𝕜) x) = x := rfl

@[simp] theorem pathPairEvaluation_right_const (t : I) (x : E.Right) :
    (E.pathPairEvaluation t).right (constSection (𝕜 := 𝕜) x) = x := rfl

end Bost.Analytic.BanachPair
