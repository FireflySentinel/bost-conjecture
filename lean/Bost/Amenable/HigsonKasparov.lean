module

public import Bost.Amenable.Haagerup
public import Bost.Amenable.HigsonKasparovProper
public import Bost.Amenable.HigsonKasparovSecondCountable
public import Bost.Amenable.HigsonKasparovCenterApprox
public import Bost.Amenable.HigsonKasparovCenterTransition
public import Bost.Amenable.HigsonKasparovStageLimit
public import Bost.Amenable.HigsonKasparovCovariance
public import Bost.Amenable.HigsonKasparovComposition
public import Bost.Amenable.HigsonKasparovAmbientCenter
public import Bost.Amenable.HigsonKasparovStageAction
public import Bost.Amenable.HigsonKasparovOscillatorKernel
public import Bost.Amenable.HigsonKasparovStageContinuity
public import Bost.Amenable.HigsonKasparovAffineSplit
public import Bost.Amenable.HigsonKasparovCliffordSplit
public import Bost.Amenable.HigsonKasparovAffineMove
public import Bost.Amenable.HigsonKasparovAffineIdentity
public import Bost.Amenable.HigsonKasparovLimitAction
public import Bost.Amenable.HigsonKasparovAffineLimit
public import Bost.Amenable.HigsonKasparovAffineCenterAction
public import Bost.Amenable.HigsonKasparovAffineNormContinuity
public import Bost.Amenable.HigsonKasparovProperAlgebra
public import Bost.Amenable.HigsonKasparovDenseFrames
public import Bost.Amenable.HigsonKasparovUnboundedOscillator
public import Bost.Amenable.HigsonKasparovWeightContinuity
public import Bost.Amenable.HigsonKasparovStrictLimit
public import Bost.Amenable.HigsonKasparovBottDefect
public import Bost.Amenable.HigsonKasparovBottCycle
public import Bost.Amenable.HigsonKasparovRealWeightTransform

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic

namespace Bost.Amenable.HigsonKasparov

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (A : AffineData H G)

def cocycleSpan : Submodule ℝ H :=
  (Submodule.span ℝ (range A.cocycle)).topologicalClosure

theorem cocycle_mem_span (g : G) : A.cocycle g ∈ cocycleSpan A :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g,rfl⟩)

theorem linear_mem_cocycleSpan (g : G) {x : H} (hx : x ∈ cocycleSpan A) :
    A.linear g x ∈ cocycleSpan A := by
  let L := (A.linear g).toLinearEquiv.toLinearMap
  have hs : Submodule.span ℝ (range A.cocycle) ≤ (cocycleSpan A).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    change A.linear g (A.cocycle h) ∈ cocycleSpan A
    have he : A.linear g (A.cocycle h) = A.cocycle (g*h) - A.cocycle g := by
      rw [A.cocycle_mul,add_sub_cancel_right]
    rw [he]
    exact (cocycleSpan A).sub_mem (cocycle_mem_span A _) (cocycle_mem_span A _)
  have hclosed : IsClosed ((cocycleSpan A : Set H)) := Submodule.isClosed_topologicalClosure _
  change x ∈ closure (Submodule.span ℝ (range A.cocycle) : Set H) at hx
  exact closure_minimal (fun _ hy => hs hy) (hclosed.preimage (A.linear g).continuous) hx

def restrictLinear (g : G) : cocycleSpan A ≃ₗᵢ[ℝ] cocycleSpan A where
  toFun x := ⟨A.linear g x.val,linear_mem_cocycleSpan A g x.property⟩
  invFun x := ⟨A.linear g⁻¹ x.val,linear_mem_cocycleSpan A g⁻¹ x.property⟩
  left_inv x := by
    apply Subtype.ext
    change A.linear g⁻¹ (A.linear g x.val) = _
    change (A.linear g⁻¹ * A.linear g) x.val = x.val
    rw [← map_mul,inv_mul_cancel,map_one,LinearIsometryEquiv.coe_one,id_eq]
  right_inv x := by
    apply Subtype.ext
    change A.linear g (A.linear g⁻¹ x.val) = _
    change (A.linear g * A.linear g⁻¹) x.val = x.val
    rw [← map_mul,mul_inv_cancel,map_one,LinearIsometryEquiv.coe_one,id_eq]
  map_add' x y := Subtype.ext (map_add (A.linear g) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (A.linear g) c x.val)
  norm_map' x := (A.linear g).norm_map x.val

def restrictAffine : AffineData (cocycleSpan A) G where
  linear :=
    {toFun := restrictLinear A
     map_one' := by
       ext x
       change A.linear 1 x.val = x.val
       rw [map_one,LinearIsometryEquiv.coe_one,id_eq]
     map_mul' g h := by
       ext x
       change A.linear (g*h) x.val = A.linear g (A.linear h x.val)
       rw [map_mul]
       rfl}
  cocycle g := ⟨A.cocycle g,cocycle_mem_span A g⟩
  cocycle_mul g h := Subtype.ext (A.cocycle_mul g h)

variable [TopologicalSpace G]

theorem restrictAffine_continuous_cocycle (hb : Continuous A.cocycle) :
    Continuous (restrictAffine A).cocycle := by
  change Continuous (fun g => (⟨A.cocycle g,cocycle_mem_span A g⟩ : cocycleSpan A))
  exact hb.subtype_mk _

theorem restrictAffine_continuous_linear (hπ : ∀ x, Continuous fun g => A.linear g x)
    (x : cocycleSpan A) : Continuous fun g => (restrictAffine A).linear g x := by
  change Continuous (fun g => (⟨A.linear g x.val,linear_mem_cocycleSpan A g x.property⟩ : cocycleSpan A))
  exact (hπ x.val).subtype_mk _

theorem cocycleSpan_separable [SeparableSpace G] (hb : Continuous A.cocycle) :
    SeparableSpace (cocycleSpan A) :=
  (show IsSeparable (closure (Submodule.span ℝ (range A.cocycle) : Set H)) from
    (isSeparable_range hb).span.closure).separableSpace

omit [TopologicalSpace G] in
theorem cocycleSpan_complete [CompleteSpace H] : CompleteSpace (cocycleSpan A) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

universe u

theorem amenable_proper_center {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (m : InvariantRUCMean G) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : SeparableSpace H) (A : AffineData H G),
      (∀ x, Continuous fun g => A.linear g x) ∧ Continuous A.cocycle ∧
      IsProperMap (fun z : G × Center H => (centerAction H A z.1 z.2,z.2)) := by
  obtain ⟨H,hadd,hinner,hcomplete,π,b,hb,hbc,hπ,hp⟩ := haagerup m
  let : NormedAddCommGroup H := hadd
  let : InnerProductSpace ℝ H := hinner
  let : CompleteSpace H := hcomplete
  let A : AffineData H G := ⟨π,b,hb⟩
  let : CompleteSpace (cocycleSpan A) := cocycleSpan_complete A
  let : SeparableSpace (cocycleSpan A) := cocycleSpan_separable A hbc
  let A' := restrictAffine A
  have hp' : Tendsto (fun g => ‖A'.cocycle g‖) (cocompact G) atTop := by
    change Tendsto (fun g => ‖b g‖) (cocompact G) atTop
    exact hp
  have hπ' := restrictAffine_continuous_linear A hπ
  have hb' := restrictAffine_continuous_cocycle A hbc
  exact ⟨cocycleSpan A,inferInstance,inferInstance,inferInstance,inferInstance,A',
    hπ',hb',proper_centerAction A' hπ' hb' hp'⟩

theorem amenable_proper_supported_object {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (m : InvariantRUCMean G) :
    Nonempty (ProperSupportedObject.{u,u} G) := by
  obtain ⟨H,hAdd,hInner,hComplete,hSeparable,A,hlinear,hcocycle,hproper⟩ := amenable_proper_center m
  let _ : NormedAddCommGroup H := hAdd
  let _ : InnerProductSpace ℝ H := hInner
  let _ : CompleteSpace H := hComplete
  let _ : SeparableSpace H := hSeparable
  exact ⟨hilbertAlgebraProperSupported A hlinear hcocycle hproper⟩

end Bost.Amenable.HigsonKasparov
