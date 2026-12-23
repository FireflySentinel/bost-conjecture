module

public import Bost.Almost.CliffordRadialDefect
public import Bost.Almost.CliffordRadialPositive
public import Bost.Almost.DiracCliffordBoundedGraph

@[expose] public noncomputable section

open Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} (hs : C.region s 2)

local notation "H" => Lam V
local notation "L2" => Lp H 2 C.vol
local notation "n" => Module.finrank ℝ V
local instance cliffordRadialGraphExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordRadialGraphNormedAdd : NormedAddCommGroup H :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordRadialGraphComplex : NormedSpace ℂ H :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (n+1) => Fib V k))
local instance cliffordRadialGraphReal : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ ℂ H
local instance cliffordRadialGraphOpNormedAdd : NormedAddCommGroup (H →L[ℂ] H) := ContinuousLinearMap.toNormedAddCommGroup
local instance cliffordRadialGraphOpComplex : NormedSpace ℂ (H →L[ℂ] H) := ContinuousLinearMap.toNormedSpace
local instance cliffordRadialGraphOpReal : NormedSpace ℝ (H →L[ℂ] H) := NormedSpace.restrictScalars ℝ ℂ _
local instance cliffordRadialGraphL2NormedAdd : NormedAddCommGroup L2 := MeasureTheory.Lp.instNormedAddCommGroup
local instance cliffordRadialGraphL2Complex : NormedSpace ℂ L2 := MeasureTheory.Lp.instNormedSpace
local instance cliffordRadialGraphL2OpRing : NormedRing (L2 →L[ℂ] L2) := ContinuousLinearMap.toNormedRing
local instance cliffordRadialGraphL2OpAdd : Add (L2 →L[ℂ] L2) := ContinuousLinearMap.add
local instance cliffordRadialGraphL2OpMul : Mul (L2 →L[ℂ] L2) := ContinuousLinearMap.instMul
local instance cliffordRadialGraphL2OpNeg : Neg (L2 →L[ℂ] L2) := ContinuousLinearMap.neg
local instance cliffordRadialGraphInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordRadialGraphComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

local notation "P" => C.radialCliffordMultiplier
local notation "D0" => C.unweightedDirac hs

def radialBoundedDiracFields (B : ℝ) (hB : 0 ≤ B) (hZ : ∀ x, ‖C.radialDiracDefect x‖ ≤ B) :
    C.BoundedDiracFields where
  A := radialDiracField
  B := -radialDiracField
  hA := contDiff_radialDiracField
  hB := contDiff_radialDiracField.continuous.neg
  rA := 1
  rB := 1
  rZ := B
  hrA := zero_le_one
  hAb := cliffordRadial_norm_le
  hrB := zero_le_one
  hBb x := (norm_neg (radialDiracField x)).le.trans (cliffordRadial_norm_le x)
  hrZ := hB
  hZb := hZ
  hprincipal i x := C.radialPrincipal_anticommute x i (cliffordRadialVector x)

theorem radialBoundedDiracFields_MA (B : ℝ) (hB : 0 ≤ B) (hZ : ∀ x, ‖C.radialDiracDefect x‖ ≤ B) :
    (C.radialBoundedDiracFields B hB hZ).MA = (P) := rfl

theorem radialBoundedDiracFields_MB (B : ℝ) (hB : 0 ≤ B) (hZ : ∀ x, ‖C.radialDiracDefect x‖ ≤ B) :
    (C.radialBoundedDiracFields B hB hZ).MB = -(P) := by
  let d := C.radialBoundedDiracFields B hB hZ
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [C.hilbertPointField_coe 0 d.B d.hB d.hrB d.hBb u,
    C.radialCliffordMultiplier_coe u,Lp.coeFn_neg ((P) u)] with x hx hy hz
  change (d.MB u) x = (-((P) u)) x
  have he : d.B x (u x) = -cliff (cliffordRadialVector x) (u x) := rfl
  exact hx.trans (he.trans (((congrArg Neg.neg hy).symm).trans hz.symm))

theorem radialBoundedDiracFields_MZ_coe (B : ℝ) (hB : 0 ≤ B) (hZ : ∀ x, ‖C.radialDiracDefect x‖ ≤ B)
    (u : L2) : (((C.radialBoundedDiracFields B hB hZ).MZ u : L2) : V → H) =ᵐ[C.vol]
      fun x => C.radialDiracDefect x (u x) := by
  let d := C.radialBoundedDiracFields B hB hZ
  exact C.hilbertPointField_coe 0 (C.localDiracDefect d.A d.B)
    (C.localDiracDefect_continuous d.A d.B d.hA d.hB) d.hrZ d.hZb u

theorem radialPhase_positive (hCore : C.unweightedTestGraphCore hs)
    (B : ℝ) (hB : 0 ≤ B) (hS : B ≤ s) (hZ : ∀ x, ‖C.radialDiracDefect x‖ ≤ B) :
    Dirac.PositiveAnticommutator (C.deRhamHilbertPhase hs) (P) := by
  let d := C.radialBoundedDiracFields B hB hZ
  have ha : d.MA = (P) := C.radialBoundedDiracFields_MA B hB hZ
  have hb : d.MB = -(P) := C.radialBoundedDiracFields_MB B hB hZ
  have hGraph (x : L2) (hx : x ∈ (D0).domain) := C.pointFieldDirac_domain hs d hCore x hx
  have hDom (x : L2) (hx : x ∈ (D0).domain) : (P) x ∈ (D0).domain := ha ▸ (hGraph x hx).1
  have hAnti (x : L2) (hx : x ∈ (D0).domain) :
      tot D0 ((P) x)+(P) (tot D0 x)=d.MZ x := by
    have he := (hGraph x hx).2
    rw [ha,hb,neg_apply] at he
    have hc (a b : L2) : -a+b+a=b := by abel
    exact (congrArg (fun z : L2 => z+(P) (tot D0 x)) he).trans (hc _ _)
  exact C.radialPhase_positive_of_anticommutator hs d.MZ C.radialDiracDefect B hB hS hZ
    hDom hAnti (C.radialBoundedDiracFields_MZ_coe B hB hZ)

end Bost.Lafforgue.Chart
