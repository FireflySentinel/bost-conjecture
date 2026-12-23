module

public import Bost.KK.BottDirac.SchwartzCore
public import Bost.KK.BottDirac.RealForm

@[expose] public section
noncomputable section
open scoped ENNReal InnerProductSpace SchwartzMap
open MeasureTheory Filter LineDeriv ContinuousLinearMap

namespace Bost.KK.BottDirac

set_option backward.isDefEq.respectTransparency false

variable (𝕜 : Type*) [RCLike 𝕜]

abbrev SCR := 𝓢(Euc,𝕜)

def derivR (j : Fin 8) (u : SCR 𝕜) : SCR 𝕜 := ∂_{basisDir j} u

def lapShiftR (a : ℝ) (u : SCR 𝕜) : SCR 𝕜 := ((a^2:ℝ):𝕜) • u - ∑ j, derivR 𝕜 j (derivR 𝕜 j u)

def frontSC (u : SCR 𝕜) : SC := u.postcompCLM (frontScalar 𝕜)
def backSC (u : SC) : SCR 𝕜 := u.postcompCLM (backScalar 𝕜)

theorem frontSC_toLp (u : SCR 𝕜) : front 𝕜 (u.toLp 2) = (frontSC 𝕜 u).toLp 2 := by
  apply Lp.ext
  filter_upwards [front_ae 𝕜 (u.toLp 2),u.coeFn_toLp 2,(frontSC 𝕜 u).coeFn_toLp 2] with x h h1 h2
  rw [h,h1,h2]
  rfl

theorem backSC_toLp (u : SC) : back 𝕜 (u.toLp 2) = (backSC 𝕜 u).toLp 2 := by
  apply Lp.ext
  filter_upwards [back_ae 𝕜 (u.toLp 2),u.coeFn_toLp 2,(backSC 𝕜 u).coeFn_toLp 2] with x h h1 h2
  rw [h,h1,h2]
  rfl

theorem frontSC_deriv (j : Fin 8) (u : SCR 𝕜) : frontSC 𝕜 (derivR 𝕜 j u) = deriv j (frontSC 𝕜 u) := by
  ext x
  simp only [frontSC,derivR,deriv,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change (frontScalar 𝕜) (fderiv ℝ u x (basisDir j)) = fderiv ℝ ((frontScalar 𝕜) ∘ (u : Euc → 𝕜)) x (basisDir j)
  rw [((frontScalar 𝕜).hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem backSC_deriv (j : Fin 8) (u : SC) : backSC 𝕜 (deriv j u) = derivR 𝕜 j (backSC 𝕜 u) := by
  ext x
  simp only [backSC,derivR,deriv,SchwartzMap.postcompCLM_apply,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  change (backScalar 𝕜) (fderiv ℝ u x (basisDir j)) = fderiv ℝ ((backScalar 𝕜) ∘ (u : Euc → ℂ)) x (basisDir j)
  rw [((backScalar 𝕜).hasFDerivAt.comp x u.differentiableAt.hasFDerivAt).fderiv]
  rfl

theorem frontSC_lapShift (a : ℝ) (u : SCR 𝕜) : frontSC 𝕜 (lapShiftR 𝕜 a u) = lapShift a (frontSC 𝕜 u) := by
  unfold lapShiftR lapShift
  have h1 : ((a^2:ℝ):𝕜) • u = (a^2:ℝ) • u := (RCLike.real_smul_eq_coe_smul _ _).symm
  have h2 : ((a^2:ℝ):ℂ) • frontSC 𝕜 u = (a^2:ℝ) • frontSC 𝕜 u := (RCLike.real_smul_eq_coe_smul _ _).symm
  rw [h1,h2]
  change (SchwartzMap.postcompCLM (frontScalar 𝕜)) ((a^2:ℝ) • u - ∑ j, derivR 𝕜 j (derivR 𝕜 j u)) = _
  rw [map_sub,map_smul,map_sum]
  change (a^2:ℝ) • frontSC 𝕜 u - ∑ j, frontSC 𝕜 (derivR 𝕜 j (derivR 𝕜 j u)) = _
  simp_rw [frontSC_deriv]

theorem backSC_lapShift (a : ℝ) (u : SC) : backSC 𝕜 (lapShift a u) = lapShiftR 𝕜 a (backSC 𝕜 u) := by
  unfold lapShiftR lapShift
  have h1 : ((a^2:ℝ):ℂ) • u = (a^2:ℝ) • u := (RCLike.real_smul_eq_coe_smul _ _).symm
  have h2 : ((a^2:ℝ):𝕜) • backSC 𝕜 u = (a^2:ℝ) • backSC 𝕜 u := (RCLike.real_smul_eq_coe_smul _ _).symm
  rw [h1,h2]
  change (SchwartzMap.postcompCLM (backScalar 𝕜)) ((a^2:ℝ) • u - ∑ j, deriv j (deriv j u)) = _
  rw [map_sub,map_smul,map_sum]
  change (a^2:ℝ) • backSC 𝕜 u - ∑ j, backSC 𝕜 (deriv j (deriv j u)) = _
  simp_rw [backSC_deriv]

theorem qCoord_lapShift (a : ℝ) (ha : 0 < a) (u : SCR 𝕜) : qCoord 𝕜 a ha ((lapShiftR 𝕜 a u).toLp 2) = u.toLp 2 := by
  apply front_injective 𝕜
  rw [qCoord_front,frontSC_toLp,frontSC_toLp,frontSC_lapShift,qOp_lapShift]

theorem rCoord_lapShift (a : ℝ) (ha : 0 < a) (j : Fin 8) (u : SCR 𝕜) : rCoord 𝕜 a ha j ((lapShiftR 𝕜 a u).toLp 2) = (derivR 𝕜 j u).toLp 2 := by
  apply front_injective 𝕜
  rw [rCoord_front,frontSC_toLp,frontSC_toLp,frontSC_lapShift,frontSC_deriv,rOp_lapShift]

theorem dense_lapShiftR (a : ℝ) (ha : 0 < a) : DenseRange (fun u : SCR 𝕜 => (lapShiftR 𝕜 a u).toLp 2) := by
  have hs : Function.Surjective (back 𝕜) := fun x => ⟨front 𝕜 x,back_front 𝕜 x⟩
  have h := hs.denseRange.comp (dense_lapShift a ha) (back 𝕜).continuous
  apply h.mono
  rintro x ⟨u,rfl⟩
  exact ⟨backSC 𝕜 u,by rw [Function.comp_apply,backSC_toLp,backSC_lapShift]⟩

end Bost.KK.BottDirac
