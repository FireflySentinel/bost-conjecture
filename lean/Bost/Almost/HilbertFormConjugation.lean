module

public import Bost.Almost.DeRhamGroupWedge
public import Bost.Almost.UnaugmentedPair
public import Bost.Almost.UntwistedDerivative
public import Bost.Lafforgue.Banach.Conj

@[expose] public section

noncomputable section
open Set Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local instance formConjugationExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance formConjugationLamInner : InnerProductSpace ℂ H := Dirac.instInnerProductSpaceLam
local instance formConjugationLamComplete : CompleteSpace H := Dirac.instCompleteSpaceLam
local instance formConjugationInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace

def formConjugation : H →SL[starRingEnd ℂ] H where
  toFun := Lam.cj V
  map_add' a b := by
    ext k s
    simp only [Lam.cj_apply,WithLp.ofLp_add,Pi.add_apply,Submodule.coe_add,_root_.map_add]
  map_smul' r a := by
    ext k s
    simp only [Lam.cj_apply,WithLp.ofLp_smul,Pi.smul_apply,Submodule.coe_smul,smul_eq_mul,map_mul]
  cont := Lam.continuous_cj V

def hilbertConjugation : L2 →SL[starRingEnd ℂ] L2 := @ContinuousLinearMap.compLpL V H H _ 2 C.vol _ _ ℂ ℂ _ _ (formConjugationLamInner (V:=V)).toNormedSpace (formConjugationLamInner (V:=V)).toNormedSpace (starRingEnd ℂ) _ _ (formConjugation (V:=V))

theorem hilbertConjugation_coe (x : L2) : (C.hilbertConjugation x : V → H) =ᵐ[C.vol] fun z => Lam.cj V (x z) :=
  @ContinuousLinearMap.coeFn_compLpL V H H _ 2 C.vol _ _ ℂ ℂ _ _ (formConjugationLamInner (V:=V)).toNormedSpace (formConjugationLamInner (V:=V)).toNormedSpace (starRingEnd ℂ) _ _ (formConjugation (V:=V)) x

theorem hilbertConjugation_involutive (x : L2) : C.hilbertConjugation (C.hilbertConjugation x) = x := by
  apply Lp.ext
  filter_upwards [C.hilbertConjugation_coe (C.hilbertConjugation x),C.hilbertConjugation_coe x] with z h₁ h₂
  rw [h₁,h₂,Lam.cj_cj]

def hilbertConjEquiv : L2 ≃L[ℂ] Conj L2 where
  toFun x := Conj.toConj (C.hilbertConjugation x)
  invFun x := C.hilbertConjugation (Conj.ofConj x)
  map_add' x y := congrArg Conj.toConj (map_add C.hilbertConjugation x y)
  map_smul' r x := by
    change Conj.toConj (C.hilbertConjugation (r • x)) = Conj.toConj ((starRingEnd ℂ) r • C.hilbertConjugation x)
    rw [map_smulₛₗ]
  left_inv x := C.hilbertConjugation_involutive x
  right_inv x := congrArg Conj.toConj (C.hilbertConjugation_involutive (Conj.ofConj x))
  continuous_toFun := Conj.continuous_toConj.comp C.hilbertConjugation.continuous
  continuous_invFun := C.hilbertConjugation.continuous.comp Conj.continuous_ofConj

def leftAmbientHilbertEquiv : C.wLp (-0) 2 ≃L[ℂ] Conj L2 := (C.wLpToLp (-0) 2).toContinuousLinearEquiv.trans C.hilbertConjEquiv

theorem leftAmbientHilbertEquiv_pair (x : C.wLp 0 2) (y : C.wLp (-0) 2) :
    C.formBilinear (s:=0) (p:=2) (q:=2) y x = ⟪Conj.ofConj (C.leftAmbientHilbertEquiv y),C.zeroWeightedEquiv x⟫_ℂ := by
  rw [C.formBilinear_apply,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hzero : ((C.wEquiv (-0) 2 y : L2) : V → H) =ᵐ[C.vol] (y.val : V → H) := by
    filter_upwards [C.wEquiv_apply (-0) 2 y] with z hz
    simpa only [wt,neg_zero,zero_mul,Real.exp_zero,one_smul] using hz
  have hy : ((Conj.ofConj (V:=L2) (C.leftAmbientHilbertEquiv y)) : V → H) =ᵐ[C.vol] fun z => Lam.cj V (y.val z) :=
    (C.hilbertConjugation_coe (C.wEquiv (-0) 2 y)).trans (hzero.mono fun z hz => congrArg (Lam.cj V) hz)
  filter_upwards [hy,C.zeroWeightedEquiv_coe x] with z hz hx
  rw [hz,hx,Lam.bil_eq_inner]

end Bost.Lafforgue.Chart
