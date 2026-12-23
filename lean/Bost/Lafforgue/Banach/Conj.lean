module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

noncomputable section

namespace Bost.Lafforgue

universe u v

def Conj (V : Type u) : Type u := V

namespace Conj

variable {V : Type u} {W : Type v}

def toConj (x : V) : Conj V := x

def ofConj (x : Conj V) : V := x

@[simp] theorem ofConj_toConj (x : V) : ofConj (toConj x) = x := rfl

@[simp] theorem toConj_ofConj (x : Conj V) : toConj (ofConj x) = x := rfl

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedAddCommGroup W]

instance : NormedAddCommGroup (Conj V) := inferInstanceAs (NormedAddCommGroup V)

instance [CompleteSpace V] : CompleteSpace (Conj V) := inferInstanceAs (CompleteSpace V)

variable [NormedSpace 𝕜 V] [NormedSpace 𝕜 W]

instance : Module 𝕜 (Conj V) := (Module.compHom V (starRingEnd 𝕜) : Module 𝕜 V)

theorem smul_def (c : 𝕜) (x : Conj V) : c • x = toConj ((starRingEnd 𝕜) c • ofConj x) := rfl

@[simp] theorem norm_toConj (x : V) : ‖toConj x‖ = ‖x‖ := rfl

@[simp] theorem norm_ofConj (x : Conj V) : ‖ofConj x‖ = ‖x‖ := rfl

instance : NormedSpace 𝕜 (Conj V) where
  norm_smul_le c x := by
    change ‖(starRingEnd 𝕜) c • ofConj x‖ ≤ ‖c‖ * ‖x‖
    rw [norm_smul, RCLike.norm_conj]
    rfl

@[simp] theorem toConj_add (x y : V) : toConj (x + y) = toConj x + toConj y := rfl

@[simp] theorem toConj_sub (x y : V) : toConj (x - y) = toConj x - toConj y := rfl

@[simp] theorem toConj_neg (x : V) : toConj (-x) = -toConj x := rfl

@[simp] theorem toConj_zero : toConj (0 : V) = 0 := rfl

@[simp] theorem ofConj_add (x y : Conj V) : ofConj (x + y) = ofConj x + ofConj y := rfl

@[simp] theorem ofConj_sub (x y : Conj V) : ofConj (x - y) = ofConj x - ofConj y := rfl

@[simp] theorem ofConj_zero : ofConj (0 : Conj V) = 0 := rfl

theorem toConj_smul (c : 𝕜) (x : V) : toConj (c • x) = (starRingEnd 𝕜) c • toConj x := by
  rw [smul_def, ofConj_toConj, RCLike.conj_conj]

theorem ofConj_smul (c : 𝕜) (x : Conj V) : ofConj (c • x) = (starRingEnd 𝕜) c • ofConj x := rfl

theorem isometry_toConj : Isometry (toConj : V → Conj V) := fun _ _ => rfl

theorem isometry_ofConj : Isometry (ofConj : Conj V → V) := fun _ _ => rfl

theorem continuous_toConj : Continuous (toConj : V → Conj V) := isometry_toConj.continuous

theorem continuous_ofConj : Continuous (ofConj : Conj V → V) := isometry_ofConj.continuous

def map (T : V →L[𝕜] W) : Conj V →L[𝕜] Conj W where
  toFun x := toConj (T (ofConj x))
  map_add' x y := T.map_add (ofConj x) (ofConj y)
  map_smul' c x := T.map_smul ((starRingEnd 𝕜) c) (ofConj x)
  cont := continuous_toConj.comp (T.continuous.comp continuous_ofConj)

@[simp] theorem map_apply (T : V →L[𝕜] W) (x : Conj V) : map T x = toConj (T (ofConj x)) := rfl

@[simp] theorem map_toConj (T : V →L[𝕜] W) (x : V) : map T (toConj x) = toConj (T x) := rfl

@[simp] theorem ofConj_map (T : V →L[𝕜] W) (x : Conj V) : ofConj (map T x) = T (ofConj x) := rfl

theorem map_add_eq (T S : V →L[𝕜] W) : map (T + S) = map T + map S := rfl

theorem map_sub_eq (T S : V →L[𝕜] W) : map (T - S) = map T - map S := rfl

theorem map_neg_eq (T : V →L[𝕜] W) : map (-T) = -map T := rfl

@[simp] theorem map_zero_eq : map (0 : V →L[𝕜] W) = 0 := rfl

theorem map_smul_eq (c : 𝕜) (T : V →L[𝕜] W) : map (c • T) = (starRingEnd 𝕜) c • map T := by
  ext x
  change toConj (c • T (ofConj x)) = _
  rw [toConj_smul]
  rfl

theorem map_mul_eq (T S : V →L[𝕜] V) : map (T * S) = map T * map S := rfl

@[simp] theorem map_one_eq : map (1 : V →L[𝕜] V) = 1 := rfl

theorem norm_map_eq (T : V →L[𝕜] W) : ‖map T‖ = ‖T‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => T.le_opNorm (ofConj x)
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => (map T).le_opNorm (toConj x)

theorem continuous_map_eq : Continuous (map : (V →L[𝕜] W) → (Conj V →L[𝕜] Conj W)) := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) fun T S => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm, ← map_sub_eq, norm_map_eq]
  simp

def mapEquiv (e : V ≃L[𝕜] W) : Conj V ≃L[𝕜] Conj W where
  toLinearMap := (map (e : V →L[𝕜] W)).toLinearMap
  invFun := map (e.symm : W →L[𝕜] V)
  left_inv x := congrArg toConj (e.symm_apply_apply (ofConj x))
  right_inv x := congrArg toConj (e.apply_symm_apply (ofConj x))
  continuous_toFun := (map (e : V →L[𝕜] W)).continuous
  continuous_invFun := (map (e.symm : W →L[𝕜] V)).continuous

@[simp] theorem mapEquiv_apply (e : V ≃L[𝕜] W) (x : Conj V) : mapEquiv e x = toConj (e (ofConj x)) := rfl

@[simp] theorem mapEquiv_symm_apply (e : V ≃L[𝕜] W) (x : Conj W) :
    (mapEquiv e).symm x = toConj (e.symm (ofConj x)) := rfl

end Conj

end Bost.Lafforgue
