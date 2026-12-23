module

public import Bost.Criterion.Universal.SmallGroup
public import Bost.Criterion.Universal.StabilizationModule
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Bost.Criterion.Universal


variable {𝕜 : Type} [RCLike 𝕜]

local instance regularHilbertScalarSeparable : SeparableSpace 𝕜 := by
  let f : ℝ × ℝ → 𝕜 := fun z => (z.1 : 𝕜)+(z.2 : 𝕜)*RCLike.I
  have hf : Continuous f := (RCLike.continuous_ofReal.comp continuous_fst).add
    ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hs : Function.Surjective f := fun x => ⟨(RCLike.re x,RCLike.im x),RCLike.re_add_im x⟩
  exact hs.denseRange.separableSpace hf

section Infinite

variable (G : Type*) [Group G] [TopologicalSpace G]

def infiniteBasis : HilbertBasis (ℕ × Fin 2) 𝕜 (lp (fun _ : ℕ × Fin 2 => 𝕜) 2) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl 𝕜 _)

instance infiniteHilbertSeparable : SeparableSpace (lp (fun _ : ℕ × Fin 2 => 𝕜) 2) := by
  let b := infiniteBasis (𝕜:=𝕜)
  have h := ((Set.countable_range b).isSeparable.span (R:=𝕜)).closure
  rw [← Submodule.topologicalClosure_coe,b.dense_span,Submodule.top_coe] at h
  exact isSeparable_univ_iff.mp h

def infiniteTrivial : GHilbertSpace 𝕜 G where
  H := lp (fun _ : ℕ × Fin 2 => 𝕜) 2
  U := 1
  isUnitary _ := by simp
  continuous _ := continuous_const
  unit := infiniteBasis (𝕜:=𝕜) (0,0)
  norm_unit := (infiniteBasis (𝕜:=𝕜)).orthonormal.1 (0,0)

end Infinite

section Regular
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (K : PositiveCompacts G)

local notation "μ" => haarMeasure K
local notation "L" => Lp 𝕜 2 (μ)

def scalarShift (g : G) : L →ₗᵢ[𝕜] L :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun t => g⁻¹*t) (measurePreserving_mul_left μ g⁻¹)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem scalarShift_ae (g : G) (x : L) :
    (scalarShift K g x : G → 𝕜) =ᵐ[μ] fun t => x (g⁻¹*t) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem scalarShift_one (x : L) : scalarShift K 1 x=x := by
  apply Lp.ext
  filter_upwards [scalarShift_ae K 1 x] with t ht
  rw [ht,inv_one,one_mul]

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem scalarShift_mul (g h : G) (x : L) : scalarShift K (g*h) x=scalarShift K g (scalarShift K h x) := by
  apply Lp.ext
  filter_upwards [scalarShift_ae K (g*h) x,scalarShift_ae K g (scalarShift K h x),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (scalarShift_ae K h x)] with t h₁ h₂ h₃
  rw [h₁,h₂,h₃,mul_inv_rev,mul_assoc]

def scalarShiftIso (g : G) : L ≃ₗᵢ[𝕜] L :=
  LinearIsometryEquiv.ofSurjective (scalarShift K g) (fun x => ⟨scalarShift K g⁻¹ x,by
    rw [← scalarShift_mul,mul_inv_cancel,scalarShift_one]⟩)

omit [T2Space G] [SecondCountableTopology G] in
theorem scalarShift_continuous (x : L) : Continuous fun g : G => scalarShift K g x := by
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (2:ℝ≥0∞) ≠ ∞)

def scalarUnit : L := indicatorConstLp 2 K.isCompact.measurableSet (by rw [haarMeasure_self]; exact ENNReal.one_ne_top) (1:𝕜)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem scalarUnit_norm : ‖scalarUnit (𝕜:=𝕜) K‖=1 := by
  rw [scalarUnit,norm_indicatorConstLp (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top]
  simp [measureReal_def,haarMeasure_self]

def regularHilbert : GHilbertSpace 𝕜 G where
  H := L
  separable := by
    let : MeasureTheory.IsSeparable (μ) := inferInstance
    let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
    let : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
    let : SecondCountableTopology L := inferInstance
    exact SecondCountableTopology.to_separableSpace
  U :=
    { toFun := fun g => (scalarShift K g).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext (scalarShift_one K)
      map_mul' g h := ContinuousLinearMap.ext (scalarShift_mul K g h) }
  isUnitary g := by
    let v := scalarShiftIso (𝕜:=𝕜) K g
    let q := (Unitary.linearIsometryEquiv (𝕜:=𝕜) (H:=L)).symm v
    have h : q.val=(scalarShift (𝕜:=𝕜) K g).toContinuousLinearMap := by ext x; rfl
    change (scalarShift (𝕜:=𝕜) K g).toContinuousLinearMap ∈ unitary (L →L[𝕜] L)
    rw [← h]
    exact q.property
  continuous := scalarShift_continuous K
  unit := scalarUnit K
  norm_unit := scalarUnit_norm K

end Regular

end Bost.Criterion.Universal
