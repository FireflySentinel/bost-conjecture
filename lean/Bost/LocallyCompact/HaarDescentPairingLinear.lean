module

public import Bost.LocallyCompact.HaarDescentPairing

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NonUnitalNormedRing B]
    [NormedSpace 𝕜 B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    {β : IsometricAction 𝕜 G B} [β.StronglyContinuous] (E : EquivariantHilbertModule β)
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "V" => E.hilbert.V
local notation "W" => Lp V 1 μ
local notation "A" => HaarCrossedProduct β μ

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarPairing_add_right {x y z : G → V} (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) :
    E.haarPairing μ x (y+z) =ᵐ[μ] E.haarPairing μ x y + E.haarPairing μ x z := by
  filter_upwards [(E.integrable_haarPairingKernel μ hx hy).prod_left_ae,
    (E.integrable_haarPairingKernel μ hx hz).prod_left_ae] with h hy' hz'
  simp only [haarPairing, haarPairingKernel, haarPairingProductKernel, Pi.add_apply, E.hilbert.inner_add, map_add]
  exact integral_add hy' hz'

omit [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
omit [CompleteSpace B] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
theorem haarPairing_add_left {x y z : G → V} (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) :
    E.haarPairing μ (x+y) z =ᵐ[μ] E.haarPairing μ x z + E.haarPairing μ y z := by
  filter_upwards [(E.integrable_haarPairingKernel μ hx hz).prod_left_ae,
    (E.integrable_haarPairingKernel μ hy hz).prod_left_ae] with h hx' hy'
  simp only [haarPairing, haarPairingKernel, haarPairingProductKernel, Pi.add_apply, E.hilbert.inner_add_left, map_add]
  exact integral_add hx' hy'

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [StarModule 𝕜 B]
    [β.StronglyContinuous] [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V]
    [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarPairing_smul_right (r : 𝕜) (x y : G → V) (h : G) :
    E.haarPairing μ x (r • y) h = r • E.haarPairing μ x y h := by
  simp only [haarPairing, haarPairingKernel, haarPairingProductKernel, Pi.smul_apply, E.hilbert.inner_smul, β.map_smul]
  exact integral_smul r _

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [CompleteSpace B] [β.StronglyContinuous]
    [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] [μ.IsMulLeftInvariant] [SFinite μ] in
theorem haarPairing_smul_left (r : 𝕜) (x y : G → V) (h : G) :
    E.haarPairing μ (r • x) y h = star r • E.haarPairing μ x y h := by
  simp only [haarPairing, haarPairingKernel, haarPairingProductKernel, Pi.smul_apply, E.hilbert.inner_smul_left, β.map_smul]
  exact integral_smul (star r) _

def haarL1PairingRightCLM (x : W) : W →L[𝕜] A :=
  ({ toFun y := E.haarL1Pairing μ x y
     map_add' y z := by
       apply HaarCrossedProduct.ext
       calc
         E.haarL1Pairing μ x (y+z) =ᵐ[μ] E.haarPairing μ x ((y : G → V) + z) :=
           (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ EventuallyEq.rfl (Lp.coeFn_add y z))
         _ =ᵐ[μ] E.haarPairing μ x y + E.haarPairing μ x z :=
           E.haarPairing_add_right μ (L1.integrable_coeFn x) (L1.integrable_coeFn y) (L1.integrable_coeFn z)
         _ =ᵐ[μ] (E.haarL1Pairing μ x y + E.haarL1Pairing μ x z : A) :=
           ((HaarCrossedProduct.coe_add _ _).trans ((E.haarL1Pairing_ae μ x y).add (E.haarL1Pairing_ae μ x z))).symm
     map_smul' r y := by
       apply HaarCrossedProduct.ext
       calc
         E.haarL1Pairing μ x (r • y) =ᵐ[μ] E.haarPairing μ x (r • (y : G → V)) :=
           (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ EventuallyEq.rfl (Lp.coeFn_smul r y))
         _ =ᵐ[μ] r • E.haarPairing μ x y := ae_of_all _ (E.haarPairing_smul_right μ r x y)
         _ =ᵐ[μ] (r • E.haarL1Pairing μ x y : A) :=
           ((HaarCrossedProduct.coe_smul r _).trans ((E.haarL1Pairing_ae μ x y).const_smul r)).symm } :
    W →ₗ[𝕜] A).mkContinuous ‖x‖ (E.norm_haarL1Pairing_le μ x)

def haarL1PairingLeftCLM (y : W) : W →L⋆[𝕜] A :=
  ({ toFun x := E.haarL1Pairing μ x y
     map_add' x z := by
       apply HaarCrossedProduct.ext
       calc
         E.haarL1Pairing μ (x+z) y =ᵐ[μ] E.haarPairing μ ((x : G → V) + z) y :=
           (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ (Lp.coeFn_add x z) EventuallyEq.rfl)
         _ =ᵐ[μ] E.haarPairing μ x y + E.haarPairing μ z y :=
           E.haarPairing_add_left μ (L1.integrable_coeFn x) (L1.integrable_coeFn z) (L1.integrable_coeFn y)
         _ =ᵐ[μ] (E.haarL1Pairing μ x y + E.haarL1Pairing μ z y : A) :=
           ((HaarCrossedProduct.coe_add _ _).trans ((E.haarL1Pairing_ae μ x y).add (E.haarL1Pairing_ae μ z y))).symm
     map_smul' r x := by
       apply HaarCrossedProduct.ext
       calc
         E.haarL1Pairing μ (r • x) y =ᵐ[μ] E.haarPairing μ (r • (x : G → V)) y :=
           (E.haarL1Pairing_ae μ _ _).trans (E.haarPairing_congr μ (Lp.coeFn_smul r x) EventuallyEq.rfl)
         _ =ᵐ[μ] star r • E.haarPairing μ x y := ae_of_all _ (E.haarPairing_smul_left μ r x y)
         _ =ᵐ[μ] (star r • E.haarL1Pairing μ x y : A) :=
           ((HaarCrossedProduct.coe_smul (star r) _).trans ((E.haarL1Pairing_ae μ x y).const_smul (star r))).symm } :
    W →ₗ⋆[𝕜] A).mkContinuous ‖y‖ (fun x => (E.norm_haarL1Pairing_le μ x y).trans_eq (mul_comm _ _))

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
@[simp] theorem haarL1PairingRightCLM_apply (x y : W) : E.haarL1PairingRightCLM μ x y = E.haarL1Pairing μ x y := rfl

omit [NormedSpace ℝ E.hilbert.V] [IsScalarTower ℝ 𝕜 E.hilbert.V] in
@[simp] theorem haarL1PairingLeftCLM_apply (x y : W) : E.haarL1PairingLeftCLM μ y x = E.haarL1Pairing μ x y := rfl

end Bost.Analytic.EquivariantHilbertModule
