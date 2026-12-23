module

public import Bost.Almost.DeRhamCompactProduct
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

theorem contraction_apply_continuous {Z X Y : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {T : Z → X →L[ℂ] Y} {v : Z → X} {b : Z → ℝ}
    (hT : ∀ x, Continuous (fun z => T z x)) (hv : Continuous v)
    (hb : Continuous b) (hB : ∀ z, ‖T z‖ ≤ b z) :
    Continuous (fun z => T z (v z)) := by
  refine continuous_iff_continuousAt.mpr fun z₀ => ?_
  change Tendsto (fun z => T z (v z)) (𝓝 z₀) (𝓝 (T z₀ (v z₀)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₁ := ((hv.tendsto z₀).sub_const (v z₀)).norm
  rw [sub_self,norm_zero] at h₁
  have h₂ := (((hT (v z₀)).tendsto z₀).sub_const (T z₀ (v z₀))).norm
  rw [sub_self,norm_zero] at h₂
  have hlim := ((hb.tendsto z₀).mul h₁).add h₂
  rw [mul_zero,zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  exact Eventually.of_forall fun z =>
    (norm_sub_le_norm_sub_add_norm_sub (T z (v z)) (T z (v z₀)) (T z₀ (v z₀))).trans
      (add_le_add (by
        rw [← map_sub]
        exact ((T z).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))) le_rfl)

private theorem contraction_compact_left {Z X : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {S T : Z → X →L[ℂ] X} {b : Z → ℝ}
    (hS : Continuous S) (hk : ∀ z, IsCompactOperator (S z)) (hT : ∀ x, Continuous fun z => T z x)
    (hb : Continuous b) (hB : ∀ z, ‖T z‖ ≤ b z) : Continuous fun z => T z*S z := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact tendsto_compact_mul_strong (hS.tendsto z) (hk z)
    ((hb.continuousAt.eventually_lt_const (lt_add_one (b z))).mono fun w hw => (hB w).trans hw.le)
    (fun x => (hT x).tendsto z)

private theorem contraction_compact_right {Z X : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℂ X] {S T : Z → X →L[ℂ] X} {b : Z → ℝ}
    (hS : Continuous S) (hk : ∀ z, IsCompactOperator (S z))
    (hT : ∀ x, Continuous fun z => compactDualMap (T z) x)
    (hb : Continuous b) (hB : ∀ z, ‖T z‖ ≤ b z) : Continuous fun z => S z*T z := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact tendsto_compact_mul_dualStrong (hS.tendsto z) (hk z)
    ((hb.continuousAt.eventually_lt_const (lt_add_one (b z))).mono fun w hw => (hB w).trans hw.le)
    (fun x => (hT x).tendsto z)

private theorem contraction_first_identity {A : Type*} [Ring A] (I I' J J' U U' : A) :
    I'*(J'-J)*U'+I'*(J*(U'-U))+(I'-I)*J*U = I'*J'*U'-I*J*U := by
  noncomm_ring

private theorem contraction_second_identity {A : Type*} [Ring A] (j j' B B' P P' : A) :
    -((j'-j)*B')-j*(B'-B)+(P-P')+(-((B'-B)*j)-B'*(j'-j)) =
      (j*B-j'*B')+(P-P')+(B*j-B'*j') := by
  noncomm_ring

variable {X Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [TopologicalSpace Z] [TopologicalSpace W]

theorem contraction_projection_continuous (π : W → Z) (hπ : Continuous π)
    (A A' : W → X →L[ℂ] X) (I U : Z → X →L[ℂ] X) (f : Z → StrongDual ℂ X) (o : Z → X)
    (M : W → ℝ) (hM : Continuous M) (hA : ∀ w, ‖A w‖ ≤ M w) (hA' : ∀ w, ‖A' w‖ ≤ M w)
    (hAs : ∀ x, Continuous fun w => A w x)
    (hDs : ∀ g : StrongDual ℂ X, Continuous fun w => compactDualMap (A' w) g)
    (hℓ : Continuous fun z => (f z).comp (U z)) (hv : Continuous fun z => I z (o z)) :
    Continuous fun w => A w*(I (π w)*(f (π w)).smulRight (o (π w))*U (π w))*A' w := by
  have h₁ := contraction_apply_continuous (T := fun w => compactDualMap (A' w))
    (v := fun w => (f (π w)).comp (U (π w))) hDs (hℓ.comp hπ) hM
    (fun w => (norm_compactDualMap _).trans_le (hA' w))
  have h₂ := contraction_apply_continuous (T := A) (v := fun w => I (π w) (o (π w)))
    hAs (hv.comp hπ) hM hA
  refine (((smulRightL ℂ X X).continuous.comp h₁).clm_apply h₂).congr fun w => ?_
  refine ContinuousLinearMap.ext fun x => ?_
  change f (π w) (U (π w) (A' w x)) • A w (I (π w) (o (π w))) =
    A w (I (π w) (f (π w) (U (π w) (A' w x)) • o (π w)))
  rw [map_smul,map_smul]

theorem contraction_parameter_continuous (π : W → Z) (hπ : Continuous π)
    (φ : W → (X →L[ℂ] X) ≃ₐ[ℂ] (X →L[ℂ] X)) (I U J B P : Z → X →L[ℂ] X)
    (hI : Continuous I) (hU : Continuous U) (hB : Continuous B) (hP : Continuous P)
    (hφI : Continuous fun w => φ w (I (π w))) (hφU : Continuous fun w => φ w (U (π w)))
    (hφB : Continuous fun w => φ w (B (π w))) (hφP : Continuous fun w => φ w (P (π w)))
    (hE : Continuous fun w => φ w (J (π w))-J (π w))
    (M : ℝ) (hJb : ∀ z, ‖J z‖ ≤ M) (hJs : ∀ x, Continuous fun z => J z x)
    (hJd : ∀ f : StrongDual ℂ X, Continuous fun z => compactDualMap (J z) f)
    (hkI : ∀ w, IsCompactOperator (φ w (I (π w))-I (π w) : X →L[ℂ] X))
    (hkU : ∀ w, IsCompactOperator (φ w (U (π w))-U (π w) : X →L[ℂ] X))
    (hkB : ∀ w, IsCompactOperator (φ w (B (π w))-B (π w) : X →L[ℂ] X))
    (j : Z → X →L[ℂ] X) (hj' : ∀ z x, j z x = I z (J z (U z x))) :
    Continuous (fun w => φ w (j (π w))-j (π w)) ∧
    Continuous (fun w => (j (π w)*B (π w)-φ w (j (π w))*φ w (B (π w)))+(P (π w)-φ w (P (π w)))+
      (B (π w)*j (π w)-φ w (B (π w))*φ w (j (π w)))) := by
  have hj (z : Z) : j z = I z*J z*U z := ContinuousLinearMap.ext (hj' z)
  have hjoint (x : X) : Continuous fun z => j z x := by
    have h := hI.clm_apply (contraction_apply_continuous hJs
      (hU.clm_apply (continuous_const (y := x))) continuous_const hJb)
    exact h.congr fun z => (DFunLike.congr_fun (hj z) x).symm
  have hjointD (x : StrongDual ℂ X) : Continuous fun z => compactDualMap (j z) x := by
    have hUd : Continuous fun z => compactDualMap (U z) :=
      ((compL ℂ X X ℂ).flip).continuous.comp hU
    have hId : Continuous fun z => compactDualMap (I z) :=
      ((compL ℂ X X ℂ).flip).continuous.comp hI
    refine (hUd.clm_apply (contraction_apply_continuous hJd (hId.clm_apply (continuous_const (y := x)))
      continuous_const (fun z => (norm_compactDualMap _).trans_le (hJb z)))).congr fun z => ?_
    rw [hj z]
    apply ContinuousLinearMap.ext
    intro y
    rfl
  let K (z : Z) := ‖I z‖*M*‖U z‖
  have hK : Continuous K := (hI.norm.mul continuous_const).mul hU.norm
  have hjb (z : Z) : ‖j z‖ ≤ K z := by
    rw [hj z]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hJb z) (norm_nonneg _))) (norm_nonneg _))
  have hΔU : Continuous fun w => φ w (U (π w))-U (π w) := hφU.sub (hU.comp hπ)
  have hΔI : Continuous fun w => φ w (I (π w))-I (π w) := hφI.sub (hI.comp hπ)
  have hΔB : Continuous fun w => φ w (B (π w))-B (π w) := hφB.sub (hB.comp hπ)
  have hJU := contraction_compact_left (T := fun w => J (π w)) hΔU hkU
    (fun x => (hJs x).comp hπ) continuous_const (fun w => hJb (π w))
  have hIJ := contraction_compact_right (T := fun w => J (π w)) hΔI hkI
    (fun x => (hJd x).comp hπ) continuous_const (fun w => hJb (π w))
  have hS : Continuous fun w => φ w (j (π w))-j (π w) := by
    refine (((hφI.mul hE).mul hφU).add (hφI.mul hJU) |>.add (hIJ.mul (hU.comp hπ))).congr fun w => ?_
    change φ w (I (π w))*(φ w (J (π w))-J (π w))*φ w (U (π w))+
      φ w (I (π w))*(J (π w)*(φ w (U (π w))-U (π w)))+
      (φ w (I (π w))-I (π w))*J (π w)*U (π w) = φ w (j (π w))-j (π w)
    rw [hj (π w),map_mul,map_mul]
    exact contraction_first_identity (I (π w)) (φ w (I (π w))) (J (π w)) (φ w (J (π w)))
      (U (π w)) (φ w (U (π w)))
  have hjB := contraction_compact_left (T := fun w => j (π w)) hΔB hkB
    (fun x => (hjoint x).comp hπ) (hK.comp hπ) (fun w => hjb (π w))
  have hBj := contraction_compact_right (T := fun w => j (π w)) hΔB hkB
    (fun x => (hjointD x).comp hπ) (hK.comp hπ) (fun w => hjb (π w))
  refine ⟨hS,?_⟩
  refine (((hS.mul hφB).neg.sub hjB).add ((hP.comp hπ).sub hφP) |>.add
    (hBj.neg.sub (hφB.mul hS))).congr fun w => ?_
  exact contraction_second_identity (j (π w)) (φ w (j (π w))) (B (π w)) (φ w (B (π w)))
    (P (π w)) (φ w (P (π w)))

end Bost.Lafforgue
