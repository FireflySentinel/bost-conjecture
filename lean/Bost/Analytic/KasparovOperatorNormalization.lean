module

public import Bost.Analytic.ClosedStarIdealQuotient
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

def kasparovRationalFunction (t : ℝ) : ℝ := (2*t)/(1+t^2)
def kasparovRationalDefectFactor (t : ℝ) : ℝ := -t/(1+t^2)

private theorem continuous_kasparovRationalFunction : Continuous kasparovRationalFunction := by
  unfold kasparovRationalFunction
  exact (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)

private theorem continuous_kasparovRationalDefectFactor : Continuous kasparovRationalDefectFactor := by
  unfold kasparovRationalDefectFactor
  exact continuous_id.neg.div (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)

def kasparovRationalNormalize (T : D) : D := cfc kasparovRationalFunction T

omit [PartialOrder D] [StarOrderedRing D] in
theorem kasparovRationalNormalize_selfAdjoint (T : D) : IsSelfAdjoint (kasparovRationalNormalize T) :=
  cfc_predicate _ _

omit [PartialOrder D] [StarOrderedRing D] in
theorem norm_kasparovRationalNormalize_le_one (T : D) : ‖kasparovRationalNormalize T‖ ≤ 1 := by
  apply norm_cfc_le zero_le_one
  intro t _
  rw [kasparovRationalFunction,Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0 ≤ 1+t^2),
    div_le_iff₀ (by positivity),one_mul,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := sq_nonneg (|t|-1)
  nlinarith [sq_abs t]

omit [PartialOrder D] [StarOrderedRing D] in
theorem kasparovRationalNormalize_sub (T : D) (hT : IsSelfAdjoint T) :
    kasparovRationalNormalize T-T=cfc kasparovRationalDefectFactor T*(T*T-1) := by
  have hReal (t : ℝ) : kasparovRationalFunction t-t = kasparovRationalDefectFactor t*(t*t-1) := by
    unfold kasparovRationalFunction kasparovRationalDefectFactor
    field_simp
    ring
  have h₁ : cfc (fun t : ℝ => t*t-1) T=T*T-1 := by
    calc
      _ = cfc (fun t : ℝ => t*t) T-cfc (fun _ : ℝ => 1) T :=
        cfc_sub _ _ T (continuousOn_id.mul continuousOn_id) continuousOn_const
      _ = _ := by
        rw [cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) T continuousOn_id continuousOn_id,
          cfc_id' ℝ T hT,cfc_const_one ℝ T hT]
  calc
    _ = cfc kasparovRationalFunction T-cfc (fun t : ℝ => t) T := by rw [cfc_id' ℝ T hT]; rfl
    _ = cfc (fun t : ℝ => kasparovRationalFunction t-t) T :=
      (cfc_sub _ _ _ continuous_kasparovRationalFunction.continuousOn continuousOn_id).symm
    _ = cfc (fun t : ℝ => kasparovRationalDefectFactor t*(t*t-1)) T :=
      congrArg (fun f : ℝ → ℝ => cfc f T) (funext hReal)
    _ = _ := by
      rw [cfc_mul _ _ _ continuous_kasparovRationalDefectFactor.continuousOn,h₁]

omit [PartialOrder D] [StarOrderedRing D] in
theorem kasparovRationalNormalize_sub_mul_mem (J : OAI.Pureness.ClosedStarIdeal D) (T a : D)
    (hT : IsSelfAdjoint T) (h : (T*T-1)*a ∈ J.ideal) :
    (kasparovRationalNormalize T-T)*a ∈ J.ideal := by
  rw [kasparovRationalNormalize_sub T hT,mul_assoc]
  exact J.ideal.mul_mem_left _ _ h

omit [PartialOrder D] [StarOrderedRing D] in
theorem map_kasparovRationalNormalize {R : Type*} [CStarAlgebra R] (φ : D →⋆ₐ[ℂ] R) (T : D)
    (hT : IsSelfAdjoint T) : φ (kasparovRationalNormalize T)=kasparovRationalNormalize (φ T) := by
  have hφ : Continuous φ := (φ.toAlgHom.toLinearMap.mkContinuous 1 (fun x =>
    (NonUnitalStarAlgHom.norm_apply_le φ x).trans_eq (one_mul _).symm)).continuous
  exact φ.map_cfc kasparovRationalFunction T continuous_kasparovRationalFunction.continuousOn hφ hT (hT.map φ)

omit [PartialOrder D] [StarOrderedRing D] in
theorem kasparovRationalNormalize_neg (T : D) (hT : IsSelfAdjoint T) :
    kasparovRationalNormalize (-T) = -kasparovRationalNormalize T := by
  unfold kasparovRationalNormalize
  rw [← cfc_comp_neg kasparovRationalFunction T continuous_kasparovRationalFunction.continuousOn hT]
  have hf : (fun t : ℝ => kasparovRationalFunction (-t)) = fun t => -kasparovRationalFunction t := by
    funext t
    unfold kasparovRationalFunction
    rw [mul_neg,neg_sq,neg_div]
  rw [hf,cfc_neg]

omit [PartialOrder D] [StarOrderedRing D] in
theorem kasparovRationalNormalize_odd (Γ T : D) (hΓ : IsSelfAdjoint Γ) (hΓ₂ : Γ*Γ=1)
    (hT : IsSelfAdjoint T) (hOdd : Γ*T=-(T*Γ)) :
    Γ*kasparovRationalNormalize T=-(kasparovRationalNormalize T*Γ) := by
  let u : unitary D := ⟨Γ,by change star Γ*Γ=1 ∧ Γ*star Γ=1; rw [hΓ.star_eq]; exact ⟨hΓ₂,hΓ₂⟩⟩
  let φ := (Unitary.conjStarAlgAut ℂ D u).toStarAlgHom
  have h (x : D) : φ x=Γ*x*Γ := by
    change Γ*x*star Γ=Γ*x*Γ
    rw [hΓ.star_eq]
  have hT' : φ T= -T := by rw [h,hOdd,neg_mul,mul_assoc,hΓ₂,mul_one]
  have he := map_kasparovRationalNormalize φ T hT
  rw [hT',kasparovRationalNormalize_neg T hT,h] at he
  have h' := congrArg (·*Γ) he
  rw [mul_assoc (Γ*kasparovRationalNormalize T),hΓ₂,mul_one,neg_mul] at h'
  exact h'

end Bost.Analytic
