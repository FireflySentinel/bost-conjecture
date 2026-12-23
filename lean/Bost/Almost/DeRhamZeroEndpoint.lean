module

public import Bost.Almost.DeRhamZeroRight
public import Bost.Almost.DeRhamZeroCycle
public import Bost.Almost.DeRhamZeroGrade
public import Bost.Almost.DeRhamCorrectedContraction
public import Bost.Almost.DeRhamFieldCorrected
public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.GraphLengthChange
public import Bost.Almost.UnaugmentedUnit

@[expose] public noncomputable section

open ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact
open scoped ENNReal

namespace Bost.Lafforgue.Chart

open Set Topology
open scoped unitInterval

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [MulAction Q V] (C : Chart V Q)
    (t a p q : I → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "P" z => ENNReal.ofReal (p z)
local notation "Q₀" z => ENNReal.ofReal (q z)
local notation "ρ" => leftJRightWeight t p hp1
local notation "hρ" => ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
local notation "σw" => leftJWeight t q hq1
local notation "hσw" => continuous_leftJWeight t q ht hq hq1

local instance zeroE_expP : ∀ z, Fact (1 ≤ ENNReal.ofReal ((ρ z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hp1 z).le⟩

local instance zeroE_expQ : ∀ z, Fact (1 ≤ ENNReal.ofReal ((σw z).2.val)) :=
  fun z => ⟨ENNReal.one_le_ofReal.mpr (hq1 z).le⟩

local instance zeroE_expHolder : ∀ z, (ENNReal.ofReal ((ρ z).2.val)).HolderConjugate (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local instance zeroE_expMixed : ∀ z, (ENNReal.ofReal (p z)).HolderConjugate
    (ENNReal.ofReal ((σw z).2.val)) :=
  fun z => inferInstanceAs ((P z).HolderConjugate (Q₀ z))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "Γ" => C.deRhamGammaFiberFamily t p q ht hp hq hp1 hq1
local notation "τ" => C.deRhamFieldFredholm t a p q ht ha hp hq hp1 hq1 hz
local notation "D" => C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
local notation "J" => C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz

variable {M : ℝ} (hM : 0 ≤ M) (ht₁ : ∀ z, 0 ≤ t z) (ht₂ : ∀ z, t z ≤ M)

local notation "A" => C.deRhamFieldAction ρ σw hρ hσw (fun _ : I => rfl) hM ht₁ ht₂
local notation "L" => C.orbitLength.scale M hM

theorem deRhamFieldZero_toKK (z : I) (ha₀ : a z=0)
    (hΓtr : ∀ g z, ((A).fiberGroup F z).translate g ((Γ).fiber z)=(Γ).fiber z)
    (hodd : ∀ z, composeOperator ((Γ).fiber z) ((τ).fiber z) = -composeOperator ((τ).fiber z) ((Γ).fiber z))
    (hKf : ∀ z g, ((A).fiberGroup F z).translate g ((τ).fiber z)-(τ).fiber z ∈ ((F).fiberPair z).compactOperators)
    (hCf : ∀ z, Continuous fun g => ((A).fiberGroup F z).translate g ((τ).fiber z)-(τ).fiber z)
    (hsqf : ∀ z, composeOperator ((τ).fiber z) ((τ).fiber z)-operatorId ((F).fiberPair z) ∈
      ((F).fiberPair z).compactOperators) :
    ((F).fiberCycle A (Γ).fiber (τ).fiber (Γ).module_fiber (τ).module_fiber
      (fun z => Prod.ext (C.deRhamFiberGrade_square ρ σw hρ hσw (fun _ : I => rfl) z).1
        (C.deRhamFiberGrade_square ρ σw hρ hσw (fun _ : I => rfl) z).2)
      hΓtr hodd hKf hCf hsqf z).toKK = (scalarBanachUnit L).toKK := by
  let s := t z
  let p₀ := P z
  let q₀ := Q₀ z
  have hz₀ : C.regionA s 0 p₀ := by simpa only [ha₀] using hz z
  let hlen := C.deRhamGrowthLower ρ hM ht₁ ht₂ z
  let y := (C.deRhamCycle (q := q₀) hz₀ ENNReal.ofReal_ne_top).enlargeLength hlen
  let x := (F).fiberCycle A (Γ).fiber (τ).fiber (Γ).module_fiber (τ).module_fiber
    (fun z => Prod.ext (C.deRhamFiberGrade_square ρ σw hρ hσw (fun _ : I => rfl) z).1
      (C.deRhamFiberGrade_square ρ σw hρ hσw (fun _ : I => rfl) z).2)
    hΓtr hodd hKf hCf hsqf z
  have hRight : x.op.2=y.op.2 := ContinuousLinearMap.ext fun v =>
    (C.deRhamFieldFredholm_zero_right t a p q ht ha hp hq hp1 hq1 hz z ha₀ hz₀ v).trans
      (C.deRhamCycle_zero_rightOp (q := q₀) hz₀ ENNReal.ofReal_ne_top v).symm
  have hGrade : x.grading.2=y.grading.2 :=
    (C.deRhamCycle_zero_rightGrade (q := q₀) hz₀ ENNReal.ofReal_ne_top).symm
  let he : x.Iso y := {
    left := ContinuousLinearEquiv.refl ℂ _
    right := ContinuousLinearEquiv.refl ℂ _
    left_coeff _ _ := rfl
    right_coeff _ _ := rfl
    pairing _ _ := rfl
    left_group _ _ := rfl
    right_group _ _ := rfl
    left_source _ _ := rfl
    right_source _ _ := rfl
    left_grading v := DFunLike.congr_fun
      (C.deRhamZero_leftOp_eq hz₀ x.grading y.grading x.grading_module y.grading_module hGrade) v
    right_grading v := DFunLike.congr_fun hGrade v
    left_op v := DFunLike.congr_fun
      (C.deRhamZero_leftOp_eq hz₀ x.op y.op x.op_module y.op_module hRight) v
    right_op v := DFunLike.congr_fun hRight v }
  have hu := congrArg (BanachKK.enlargeLength hlen) (C.deRhamCycle_unit (q := q₀) hz₀ ENNReal.ofReal_ne_top)
  exact (BanachCycle.toKK_eq_of_iso he).trans
    (hu.trans (scalarBanachUnit_enlargeLength hlen))

end Bost.Lafforgue.Chart
