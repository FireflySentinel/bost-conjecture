module

public import Bost.KK.Bott11.Plane.Multiplication
public import Bost.KK.BottTensorAmp
public import Bost.Criterion.Universal.L2GeneralTensor

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TensorProduct
open scoped ENNReal InnerProductSpace BoundedContinuousFunction ZeroAtInfty TensorProduct

namespace Bost.KK.Bott11.Plane
open Analytic Statement RealCStar Fiber.PreHilbert Criterion.Universal BottTensor
open L2GeneralTensor L2Module

set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] (B : Type*)
 [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
 [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
 [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

variable {ι : Type} [Fintype ι]

local notation "H" => PiLp 2 (fun _ : ι => EucL2 𝕜)
local notation "M" => selfHilbertModule (𝕜:=𝕜) (B:=B)
local notation "P" => HilbertTensor.pre M H
local notation "Q" => l2Pre M (volume : Measure Euc)
local notation "L" => HilbertTensor.hilb M H


def spinRaw (i : ι) : H ⊗[𝕜] B →ₗ[𝕜] Lp B 2 (volume : Measure Euc) :=
  (rawTensorLin M volume).comp
    (TensorProduct.map (PiLp.proj 2 (fun _ : ι => EucL2 𝕜) i).toLinearMap LinearMap.id)

omit [Fintype ι] [StarModule 𝕜 B] [Fact (IsCStar 𝕜 B)] in
theorem spinRaw_tmul (i : ι) (v : H) (b : B) :
    spinRaw B i (v ⊗ₜ b) = scalarRaw M volume b (v i) := rfl

theorem spinRaw_pair (x y : H ⊗[𝕜] B) :
    (P).pair x y = ∑ i : ι, (Q).pair (spinRaw B i x) (spinRaw B i y) := by
  induction x with
  | tmul v a =>
    induction y with
    | tmul w b =>
      rw [HilbertTensor.pairSL_tmul,PiLp.inner_apply,Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro i _
      rw [spinRaw_tmul,spinRaw_tmul]
      exact (rawTensorLin_pair_tmul M volume (v i) (w i) a b).symm
    | add y z hy hz =>
      simp only [map_add,hy,hz,Finset.sum_add_distrib]
  | add x z hx hz =>
    rw [(P).pair_add_left,hx,hz]
    simp only [map_add,(Q).pair_add_left,Finset.sum_add_distrib]

local instance selfStar : StarRing (M).adjointable := HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M

def leftAdj (b : B) : (M).adjointable :=
  ⟨selfLeft b,selfLeft (star b),selfLeft_isAdjoint b⟩

def leftAdjLin : B →ₗ[𝕜] (M).adjointable where
  toFun := leftAdj B
  map_add' a b := Subtype.ext (map_add selfLeft a b)
  map_smul' c a := Subtype.ext (map_smul selfLeft c a)

local instance coefficientNormReal : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance coefficientNormTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem coeff_pointwise_bound (b x : B) {r : ℝ} (hr : ‖b‖ ≤ r) :
    IsPos ((r^2 : ℝ) • (star x*x) - star (b*x)*(b*x)) := by
  let T := leftAdj (𝕜:=𝕜) B b
  have hT : ‖T‖ ≤ ‖b‖ := by
    change ‖selfLeft (𝕜:=𝕜) b‖ ≤ ‖b‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_mul_le b)
  obtain ⟨R,hR⟩ := adjointable_factor M T
  have he := congrArg (fun S : (M).adjointable => (M).inner x (S.val x)) hR
  change (M).inner x ((‖T‖^2 : ℝ) • x - (star T).val (T.val x)) =
    (M).inner x ((star R).val (R.val x)) at he
  rw [(M).inner_sub_right,← (M).isAdjoint_star T,← (M).isAdjoint_star R] at he
  change star x * ((‖T‖^2 : ℝ) • x) - (M).inner (T.val x) (T.val x) = _ at he
  rw [RCLike.real_smul_eq_coe_smul (K:=𝕜),mul_smul_comm,← RCLike.real_smul_eq_coe_smul (K:=𝕜)] at he
  have hp : IsPos ((‖T‖^2 : ℝ) • (star x*x) - star (b*x)*(b*x)) := by
    change IsPos ((‖T‖^2 : ℝ) • (M).inner x x - (M).inner (T.val x) (T.val x))
    rw [he]
    exact (M).inner_positive _
  have hgap : 0 ≤ r^2-‖T‖^2 := by nlinarith [norm_nonneg T,hT.trans hr]
  have ha := IsPos.smul_real (𝕜:=𝕜) ((M).inner_positive x) hgap
  have hs := IsPos.add (Fact.out : IsCStar 𝕜 B) ha hp
  change IsPos (((r^2-‖T‖^2 : ℝ) • (star x*x)) + ((‖T‖^2 : ℝ) • (star x*x) - star (b*x)*(b*x))) at hs
  rw [sub_smul] at hs
  convert hs using 1; abel

theorem spinRaw_norm_bound (x y : H ⊗[𝕜] B) (f : Euc → B) (r : ℝ)
    (hf : ∀ t, ‖f t‖ ≤ r)
    (h : ∀ i : ι, (spinRaw B i y : Euc → B) =ᵐ[volume]
      fun t => f t * spinRaw B i x t) :
    ‖(P).pair y y‖ ≤ r^2 * ‖(P).pair x x‖ := by
  classical
  have hpos (i : ι) : IsPos (r^2 • ((Q).pair (spinRaw B i x) (spinRaw B i x)) -
      ((Q).pair (spinRaw B i y) (spinRaw B i y))) := by
    change IsPos (r^2 • (∫ t, star (spinRaw B i x t) * spinRaw B i x t ∂volume) -
      (∫ t, star (spinRaw B i y t) * spinRaw B i y t ∂volume))
    rw [← integral_smul, ← integral_sub]
    · apply integral_isPos (Fact.out : IsCStar 𝕜 B)
      · exact ((pairing_integrable M volume (spinRaw B i x) (spinRaw B i x)).smul _).sub
          (pairing_integrable M volume (spinRaw B i y) (spinRaw B i y))
      · filter_upwards [h i] with t ht
        rw [ht]
        exact coeff_pointwise_bound (𝕜:=𝕜) B (f t) (spinRaw B i x t) (hf t)
    · exact (pairing_integrable M volume (spinRaw B i x) (spinRaw B i x)).smul _
    · exact pairing_integrable M volume (spinRaw B i y) (spinRaw B i y)
  have hs : IsPos (r^2 • (P).pair x x - (P).pair y y) := by
    rw [spinRaw_pair B x x,spinRaw_pair B y y,Finset.smul_sum,← Finset.sum_sub_distrib]
    generalize Finset.univ (α:=ι) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact IsPos.add (Fact.out : IsCStar 𝕜 B) (hpos i) ih
  have hn := IsPos.norm_le (Fact.out : IsCStar 𝕜 B) ((P).pair_nonneg y) hs
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)] using hn


end Bost.KK.Bott11.Plane
