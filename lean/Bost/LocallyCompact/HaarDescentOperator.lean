module

public import Bost.LocallyCompact.HaarDescentAction

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] (E : EquivariantHilbertModule β)
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "V" => E.hilbert.V

def haarL1Operator (T : E.hilbert.adjointable) : Lp V 1 μ →L[𝕜] Lp V 1 μ := T.val.compLpL 1 μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarL1Operator_ae (T : E.hilbert.adjointable) (x : Lp V 1 μ) :
    (E.haarL1Operator μ T x : G → V) =ᵐ[μ] fun g => T.val (x g) :=
  T.val.coeFn_compLp' x

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem norm_haarL1Operator_le (T : E.hilbert.adjointable) : ‖E.haarL1Operator μ T‖ ≤ ‖T‖ :=
  T.val.norm_compLpL_le

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B]
    [SMulCommClass ℝ B B] [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V]
    [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarL1Operator_mul (T S : E.hilbert.adjointable) :
    E.haarL1Operator μ (T * S) = E.haarL1Operator μ T * E.haarL1Operator μ S := by
  ext x : 1
  apply Lp.ext
  filter_upwards [E.haarL1Operator_ae μ (T * S) x, E.haarL1Operator_ae μ T (E.haarL1Operator μ S x),
    E.haarL1Operator_ae μ S x] with g hts ht hs
  change E.haarL1Operator μ (T * S) x g = E.haarL1Operator μ T (E.haarL1Operator μ S x) g
  rw [hts, ht, hs]
  rfl

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarRight_operator (T : E.hilbert.adjointable) {x : G → V} {b : G → B}
    (hx : Integrable x μ) (hb : Integrable b μ) :
    E.haarRight μ (fun g => T.val (x g)) b =ᵐ[μ] fun h => T.val (E.haarRight μ x b h) := by
  filter_upwards [(E.integrable_haarRightKernel μ hx hb).prod_left_ae] with h hh
  change (∫ g, E.haarRightKernel (fun g => T.val (x g)) b (g,h) ∂μ) =
    T.val (∫ g, E.haarRightKernel x b (g,h) ∂μ)
  rw [← T.val.integral_comp_comm hh]
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  exact ((E.hilbert.isAdjoint_star T).rightLinear (x g) (β g (b (g⁻¹ * h)))).symm

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [NormedSpace ℝ B] [CompleteSpace B] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Operator_right (T : E.hilbert.adjointable) (x : Lp V 1 μ) (b : HaarCrossedProduct β μ) :
    E.haarL1Operator μ T (E.haarL1Right μ x b) = E.haarL1Right μ (E.haarL1Operator μ T x) b := by
  apply Lp.ext
  calc
    (E.haarL1Operator μ T (E.haarL1Right μ x b) : G → V) =ᵐ[μ]
        fun h => T.val (E.haarRight μ x b h) :=
      (E.haarL1Operator_ae μ T _).trans ((E.haarL1Right_ae μ x b).mono fun _ h => congrArg T.val h)
    _ =ᵐ[μ] E.haarRight μ (fun g => T.val (x g)) b :=
      (E.haarRight_operator μ T (L1.integrable_coeFn x) b.integrable).symm
    _ =ᵐ[μ] (E.haarL1Right μ (E.haarL1Operator μ T x) b : G → V) :=
      ((E.haarL1Right_ae μ _ _).trans (E.haarRight_congr μ (E.haarL1Operator_ae μ T x) EventuallyEq.rfl)).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [CompleteSpace B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarPairing_operator (T : E.hilbert.adjointable) (x y : G → V) (h : G) :
    E.haarPairing μ (fun g => T.val (x g)) y h = E.haarPairing μ x (fun g => (star T).val (y g)) h := by
  apply integral_congr_ae (ae_of_all _ fun g => ?_)
  exact congrArg (β g⁻¹) (E.hilbert.isAdjoint_star T (x g) (y (g*h)))

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarL1Operator_pairing (T : E.hilbert.adjointable) (x y : Lp V 1 μ) :
    E.haarL1Pairing μ (E.haarL1Operator μ T x) y = E.haarL1Pairing μ x (E.haarL1Operator μ (star T) y) := by
  apply HaarCrossedProduct.ext
  calc
    E.haarL1Pairing μ (E.haarL1Operator μ T x) y =ᵐ[μ] E.haarPairing μ (fun g => T.val (x g)) y :=
      (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ (E.haarL1Operator_ae μ T x) EventuallyEq.rfl)
    _ =ᵐ[μ] E.haarPairing μ x (fun g => (star T).val (y g)) := ae_of_all _ (E.haarPairing_operator μ T x y)
    _ =ᵐ[μ] E.haarL1Pairing μ x (E.haarL1Operator μ (star T) y) :=
      ((E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ EventuallyEq.rfl
        (E.haarL1Operator_ae μ (star T) y))).symm

end Bost.Analytic.EquivariantHilbertModule
