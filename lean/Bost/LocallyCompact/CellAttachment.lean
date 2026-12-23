module

public import Bost.LocallyCompact.CellBoundaryExtension
public import Bost.Analytic.C0OpenClosed

@[expose] public section

noncomputable section
open scoped ZeroAtInfty
open Set Filter Topology Bost.Analytic

namespace Bost.LocallyCompact.CellBoundary

variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable {𝕜 S A : Type*} [RCLike 𝕜]
  [NonUnitalNormedRing S] [NormedSpace 𝕜 S] [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedSpace ℝ A]

def boundaryRestriction : C(Cube ι, A) →ₙₐ[𝕜] C(boundary ι, A) where
  toFun f := f.comp ⟨Subtype.val,continuous_subtype_val⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [NormedSpace ℝ A] in
theorem continuous_boundaryRestriction : Continuous (boundaryRestriction (𝕜 := 𝕜) (ι := ι) (A := A)) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact (ContinuousMap.norm_le _ (norm_nonneg (f-g))).mpr fun x => (f-g).norm_coe_le_norm x.val

variable (b : S →ₙₐ[𝕜] C(boundary ι,A))

def attachment : NonUnitalSubalgebra 𝕜 (S × C(Cube ι,A)) where
  carrier := {z | boundaryRestriction (𝕜 := 𝕜) z.2 = b z.1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change boundaryRestriction (𝕜 := 𝕜) (x.2+y.2) = b (x.1+y.1)
    rw [map_add,map_add,show _ = _ from hx,show _ = _ from hy]
  mul_mem' {x y} hx hy := by
    change boundaryRestriction (𝕜 := 𝕜) (x.2*y.2) = b (x.1*y.1)
    rw [map_mul,map_mul,show _ = _ from hx,show _ = _ from hy]
  smul_mem' a {x} hx := by
    change boundaryRestriction (𝕜 := 𝕜) (a • x.2) = b (a • x.1)
    rw [map_smul,map_smul,show _ = _ from hx]

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] in
theorem isClosed_attachment (hb : Continuous b) : IsClosed (attachment b : Set (S × C(Cube ι,A))) :=
  isClosed_eq ((continuous_boundaryRestriction (𝕜 := 𝕜)).comp continuous_snd) (hb.comp continuous_fst)

def forgetCell : attachment b →ₙₐ[𝕜] S where
  toFun z := z.val.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] [Nonempty ι] [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A]
    [SMulCommClass 𝕜 A A] [NormedSpace ℝ A] in
theorem continuous_forgetCell : Continuous (forgetCell b) := continuous_fst.comp continuous_subtype_val

def sectionCell (x : S) : attachment b := ⟨(x,extensionL (b x)),by
  apply ContinuousMap.ext
  exact fun y => extensionL_boundary (b x) y⟩

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_sectionCell (hb : Continuous b) : Continuous (sectionCell b) :=
  (continuous_id.prodMk (extensionL.continuous.comp hb)).subtype_mk _

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem sectionCell_zero : sectionCell b 0 = 0 := by
  apply Subtype.ext
  exact Prod.ext rfl (show extensionL (b 0) = 0 by rw [map_zero,map_zero])

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem forgetCell_sectionCell (x : S) : forgetCell b (sectionCell b x) = x := rfl

def includeInterior : C₀(↥((boundary ι)ᶜ), A) →ₙₐ[𝕜] attachment b where
  toFun f := ⟨(0,(extendZeroC0 isClosed_boundary.isOpen_compl f).toContinuousMap),by
    apply ContinuousMap.ext
    intro x
    change extendZeroC0 isClosed_boundary.isOpen_compl f x.val = b 0 x
    rw [extendZeroC0_apply_of_notMem _ _ _ (not_not_intro x.property),map_zero]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun x => ?_)
    by_cases hx : x ∈ (boundary ι)ᶜ <;> simp [hx]
  map_add' f g := by
    apply Subtype.ext
    refine Prod.ext (zero_add 0).symm (ContinuousMap.ext fun x => ?_)
    by_cases hx : x ∈ (boundary ι)ᶜ <;> simp [hx]
  map_mul' f g := by
    apply Subtype.ext
    refine Prod.ext (zero_mul 0).symm (ContinuousMap.ext fun x => ?_)
    by_cases hx : x ∈ (boundary ι)ᶜ <;> simp [hx]
  map_smul' a f := by
    apply Subtype.ext
    refine Prod.ext (smul_zero a).symm (ContinuousMap.ext fun x => ?_)
    by_cases hx : x ∈ (boundary ι)ᶜ <;> simp [hx]

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedSpace ℝ A] in
theorem forgetCell_includeInterior (f : C₀(↥((boundary ι)ᶜ),A)) :
    forgetCell b (includeInterior b f) = 0 := rfl

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedSpace ℝ A] in
theorem includeInterior_norm (f : C₀(↥((boundary ι)ᶜ),A)) : ‖includeInterior b f‖ = ‖f‖ := by
  change ‖((0 : S),(extendZeroC0 isClosed_boundary.isOpen_compl f).toContinuousMap)‖ = ‖f‖
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
    intro x
    change ‖extendZeroC0 isClosed_boundary.isOpen_compl f x‖ ≤ ‖f‖
    by_cases hx : x ∈ (boundary ι)ᶜ
    · rw [extendZeroC0_apply_of_mem _ _ _ hx]
      exact f.toBCF.norm_coe_le_norm _
    · rw [extendZeroC0_apply_of_notMem _ _ _ hx,norm_zero]
      exact norm_nonneg _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
    intro x
    exact (extendZeroC0_apply_of_mem isClosed_boundary.isOpen_compl f x.val x.property).symm ▸
      (extendZeroC0 isClosed_boundary.isOpen_compl f).toContinuousMap.norm_coe_le_norm x.val

theorem isometry_includeInterior : Isometry (includeInterior b) :=
  AddMonoidHomClass.isometry_of_norm (includeInterior b) (includeInterior_norm b)

omit [IsScalarTower 𝕜 S S] [SMulCommClass 𝕜 S S] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NormedSpace ℝ A] in
theorem exists_includeInterior (z : attachment b) (hz : forgetCell b z = 0) :
    ∃ f : C₀(↥((boundary ι)ᶜ),A), includeInterior b f = z := by
  have hb : boundaryRestriction (𝕜 := 𝕜) z.val.2 = b z.val.1 := z.property
  change z.val.1 = 0 at hz
  rw [hz,map_zero] at hb
  let F : C₀(Cube ι,A) := ⟨z.val.2, by simp [cocompact_eq_bot]⟩
  have hF (x : Cube ι) (hx : x ∉ (boundary ι)ᶜ) : F x = 0 :=
    congrArg (fun g : C(boundary ι,A) => g ⟨x,not_not.mp hx⟩) hb
  refine ⟨restrictSupportedC0 F hF,Subtype.ext (Prod.ext hz.symm ?_)⟩
  exact congrArg ZeroAtInftyContinuousMap.toContinuousMap
    (extendZeroC0_restrictSupportedC0 isClosed_boundary.isOpen_compl F hF)

end Bost.LocallyCompact.CellBoundary
