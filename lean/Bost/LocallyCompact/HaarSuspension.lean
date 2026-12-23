module

public import Bost.LocallyCompact.HaarContinuousPaths
public import Bost.LocallyCompact.HaarMappingCylinderAction
public import Bost.LocallyCompact.HaarSplitExact

@[expose] public section

noncomputable section
open scoped unitInterval
open Filter MeasureTheory MeasureTheory.Measure Topology
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

section EndpointSections

variable {𝕜 : Type} {A : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

def suspensionSections : NonUnitalSubalgebra 𝕜 C(I, A) where
  carrier := {a | a 0=0 ∧ a 1=0}
  zero_mem' := ⟨rfl,rfl⟩
  add_mem' := by
    rintro a b ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩
    exact ⟨by change a 0+b 0=0; rw [ha₀,hb₀,add_zero],
      by change a 1+b 1=0; rw [ha₁,hb₁,add_zero]⟩
  mul_mem' := by
    rintro a b ⟨ha₀,ha₁⟩ _
    exact ⟨by change a 0*b 0=0; rw [ha₀,zero_mul],
      by change a 1*b 1=0; rw [ha₁,zero_mul]⟩
  smul_mem' := by
    rintro r a ⟨ha₀,ha₁⟩
    exact ⟨by change r • a 0=0; rw [ha₀,smul_zero],
      by change r • a 1=0; rw [ha₁,smul_zero]⟩

abbrev suspensionSectionType := ↥(suspensionSections (𝕜 := 𝕜) (A := A))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem suspensionSections_closed : IsClosed (suspensionSections (𝕜 := 𝕜) (A := A) : Set C(I, A)) :=
  (isClosed_eq (continuous_eval_const 0) continuous_const).inter
    (isClosed_eq (continuous_eval_const 1) continuous_const)

instance suspensionSections_completeSpace [CompleteSpace A] :
    CompleteSpace ↥(suspensionSections (𝕜 := 𝕜) (A := A)) :=
  suspensionSections_closed.completeSpace_coe

def suspensionInclusion : ↥(suspensionSections (𝕜 := 𝕜) (A := A)) →ₙₐ[𝕜] C(I, A) :=
  NonUnitalSubalgebraClass.subtype _

def bothEndpoints : C(I, A) →ₙₐ[𝕜] A × A where
  toFun a := (a 0,a 1)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_bothEndpoints : Continuous (bothEndpoints (𝕜 := 𝕜) (A := A)) :=
  (continuous_eval_const 0).prodMk (continuous_eval_const 1)

def leftEndpointWeight : C(I, 𝕜) :=
  ⟨fun t => ((1-t.val : ℝ) : 𝕜),RCLike.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)⟩

def rightEndpointWeight : C(I, 𝕜) :=
  ⟨fun t => (t.val : 𝕜),RCLike.continuous_ofReal.comp continuous_subtype_val⟩

@[simp] theorem leftEndpointWeight_zero : leftEndpointWeight (𝕜 := 𝕜) 0=1 := by
  change ((1-(0 : ℝ) : ℝ) : 𝕜)=1
  rw [sub_zero,RCLike.ofReal_one]

@[simp] theorem leftEndpointWeight_one : leftEndpointWeight (𝕜 := 𝕜) 1=0 := by
  change ((1-(1 : ℝ) : ℝ) : 𝕜)=0
  rw [sub_self,RCLike.ofReal_zero]

@[simp] theorem rightEndpointWeight_zero : rightEndpointWeight (𝕜 := 𝕜) 0=0 :=
  RCLike.ofReal_zero

@[simp] theorem rightEndpointWeight_one : rightEndpointWeight (𝕜 := 𝕜) 1=1 :=
  RCLike.ofReal_one

def bothEndpointsSection : A × A →L[𝕜] C(I, A) :=
  (separatedCoefficient leftEndpointWeight (𝕜 := 𝕜)).comp (ContinuousLinearMap.fst 𝕜 A A) +
    (separatedCoefficient rightEndpointWeight (𝕜 := 𝕜)).comp (ContinuousLinearMap.snd 𝕜 A A)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
@[simp] theorem bothEndpointsSection_apply (p : A × A) (t : I) :
    bothEndpointsSection (𝕜 := 𝕜) p t=leftEndpointWeight (𝕜 := 𝕜) t • p.1+rightEndpointWeight (𝕜 := 𝕜) t • p.2 := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem bothEndpoints_bothEndpointsSection (p : A × A) :
    bothEndpoints (𝕜 := 𝕜) (bothEndpointsSection (𝕜 := 𝕜) p)=p := by
  apply Prod.ext
  · change bothEndpointsSection (𝕜 := 𝕜) p 0=p.1
    simp
  · change bothEndpointsSection (𝕜 := 𝕜) p 1=p.2
    simp

end EndpointSections

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]


local notation "SectionAction" => sectionAction (J := I) α
local notation "Path" => HaarCrossedProduct (SectionAction) μ
local notation "Fiber" => HaarCrossedProduct α μ
local notation "Suspension" => suspensionSectionType (𝕜 := 𝕜) (A := A)

scoped instance suspensionNormedSpaceReal : NormedSpace ℝ Suspension where
  norm_smul_le r x := norm_smul_le r x.val

scoped instance suspensionScalarTower : IsScalarTower ℝ Suspension Suspension where
  smul_assoc r x y := Subtype.ext (smul_mul_assoc r x.val y.val)

scoped instance suspensionScalarComm : SMulCommClass ℝ Suspension Suspension where
  smul_comm r x y := Subtype.ext (smul_comm r x.val y.val)

def suspensionAction : IsometricAction 𝕜 G Suspension :=
  (SectionAction).restrictSubalgebra suspensionSections (fun g a h => by
    change a 0=0 ∧ a 1=0 at h
    exact ⟨(congrArg (α g) h.1).trans (map_zero _),(congrArg (α g) h.2).trans (map_zero _)⟩)

instance suspensionAction_stronglyContinuous : (suspensionAction α).StronglyContinuous := by
  unfold suspensionAction
  infer_instance

local notation "HaarSusp" => HaarCrossedProduct (suspensionAction α) μ
local notation "SuspHaar" => suspensionSectionType (𝕜 := 𝕜) (A := Fiber)

def haarSuspensionInclusion : HaarSusp →ₙₐ[𝕜] Path :=
  mapCoefficients (α := suspensionAction α) (β := SectionAction) (μ := μ)
    (suspensionInclusion (𝕜 := 𝕜) (A := A)) continuous_subtype_val (fun _ _ => rfl)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarSuspensionInclusion_ae (a : HaarSusp) :
    (haarSuspensionInclusion α μ a : G → C(I, A)) =ᵐ[μ] fun g => ((a g : Suspension) : C(I, A)) :=
  coe_mapCoefficients (α := suspensionAction α) (β := SectionAction) (μ := μ)
    (suspensionInclusion (𝕜 := 𝕜) (A := A)) continuous_subtype_val (fun _ _ => rfl) a

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem haarSuspensionInclusion_isometry : Isometry (haarSuspensionInclusion α μ) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  rw [norm_eq,norm_eq a]
  exact integral_congr_ae
    ((haarSuspensionInclusion_ae α μ a).fun_comp norm)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem evaluate_haarSuspensionInclusion_zero (a : HaarSusp) :
    evaluatePath α μ (haarSuspensionInclusion α μ a) 0=0 := by
  apply HaarCrossedProduct.ext
  filter_upwards [evaluatePathAt_ae α μ (haarSuspensionInclusion α μ a) 0,
    haarSuspensionInclusion_ae α μ a,
    coe_zero (α := α) (μ := μ)] with g h₀ h₁ h₂
  change evaluatePathAt α μ 0 (haarSuspensionInclusion α μ a) g=(0 : Fiber) g
  rw [h₀,h₁,h₂]
  exact (a g).property.1

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem evaluate_haarSuspensionInclusion_one (a : HaarSusp) :
    evaluatePath α μ (haarSuspensionInclusion α μ a) 1=0 := by
  apply HaarCrossedProduct.ext
  filter_upwards [evaluatePathAt_ae α μ (haarSuspensionInclusion α μ a) 1,
    haarSuspensionInclusion_ae α μ a,
    coe_zero (α := α) (μ := μ)] with g h₀ h₁ h₂
  change evaluatePathAt α μ 1 (haarSuspensionInclusion α μ a) g=(0 : Fiber) g
  rw [h₀,h₁,h₂]
  exact (a g).property.2

def haarSuspensionComparison : HaarSusp →ₙₐ[𝕜] SuspHaar where
  toFun a := ⟨evaluatePath α μ (haarSuspensionInclusion α μ a),
    evaluate_haarSuspensionInclusion_zero α μ a,evaluate_haarSuspensionInclusion_one α μ a⟩
  map_zero' := Subtype.ext (map_zero ((evaluatePath α μ).comp (haarSuspensionInclusion α μ)))
  map_add' a b := Subtype.ext (map_add ((evaluatePath α μ).comp (haarSuspensionInclusion α μ)) a b)
  map_mul' a b := Subtype.ext (map_mul ((evaluatePath α μ).comp (haarSuspensionInclusion α μ)) a b)
  map_smul' r a := Subtype.ext (map_smul ((evaluatePath α μ).comp (haarSuspensionInclusion α μ)) r a)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem continuous_haarSuspensionComparison : Continuous (haarSuspensionComparison α μ) :=
  ((continuous_evaluatePath α μ).comp (haarSuspensionInclusion_isometry α μ).continuous).subtype_mk _

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem injective_haarSuspensionComparison : Function.Injective (haarSuspensionComparison α μ) := by
  intro a b h
  exact (haarSuspensionInclusion_isometry α μ).injective
    ((evaluatePath_injective α μ) (congrArg Subtype.val h))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem exists_haarSuspensionInclusion_preimage (a : Path)
    (h₀ : evaluatePath α μ a 0=0) (h₁ : evaluatePath α μ a 1=0) :
    ∃ b : HaarSusp, haarSuspensionInclusion α μ b=a := by
  let q : C(I, A) →ₙₐ[𝕜] A × A := bothEndpoints
  let hCov (g : G) (b : C(I, A)) : q ((SectionAction) g b)=(α.diagonalProduct α) g (q b) := rfl
  let Q : Path →ₙₐ[𝕜] HaarCrossedProduct (α.diagonalProduct α) μ :=
    mapCoefficients (α := SectionAction) (β := α.diagonalProduct α) (μ := μ) q
      continuous_bothEndpoints hCov
  have hq : Q a=0 := by
    have hAt₀ : evaluatePathAt α μ 0 a=0 := h₀
    have hAt₁ : evaluatePathAt α μ 1 a=0 := h₁
    have hA₀ := evaluatePathAt_ae α μ a 0
    have hA₁ := evaluatePathAt_ae α μ a 1
    rw [hAt₀] at hA₀
    rw [hAt₁] at hA₁
    apply HaarCrossedProduct.ext
    filter_upwards [coe_mapCoefficients (α := SectionAction) (β := α.diagonalProduct α) (μ := μ) q continuous_bothEndpoints hCov a,
      hA₀.symm.trans (coe_zero (α := α) (μ := μ)),
      hA₁.symm.trans (coe_zero (α := α) (μ := μ)),
      coe_zero (α := α.diagonalProduct α) (μ := μ)] with g hg hg₀ hg₁ hgQ
    rw [hg,hgQ]
    exact Prod.ext hg₀ hg₁
  exact exists_mapCoefficients_preimage_of_split (αI := suspensionAction α) (αE := SectionAction)
    (αQ := α.diagonalProduct α) (μ := μ) (suspensionInclusion (𝕜 := 𝕜) (A := A)) q
    (fun _ => rfl) continuous_bothEndpoints (fun _ _ => rfl) hCov bothEndpointsSection
    bothEndpoints_bothEndpointsSection
    (fun b => Prod.ext b.property.1 b.property.2)
    (fun b hb => ⟨⟨b,congrArg Prod.fst hb,congrArg Prod.snd hb⟩,rfl⟩) a hq

def removePathEndpoints : C(I, Fiber) →L[𝕜] C(I, Fiber) :=
  (ContinuousLinearMap.id 𝕜 _) -
    ((separatedCoefficient leftEndpointWeight (𝕜 := 𝕜)).comp (ContinuousMap.evalCLM 𝕜 (0 : I)) +
      (separatedCoefficient rightEndpointWeight (𝕜 := 𝕜)).comp (ContinuousMap.evalCLM 𝕜 (1 : I)))

def removeHaarPathEndpoints : Path →L[𝕜] Path :=
  (ContinuousLinearMap.id 𝕜 _) -
    ((separatedHaarPath α μ leftEndpointWeight (𝕜 := 𝕜)).comp
      ⟨(evaluatePathAt α μ 0 : Path →ₗ[𝕜] Fiber), continuous_evaluatePathAt_member α μ 0⟩ +
      (separatedHaarPath α μ rightEndpointWeight (𝕜 := 𝕜)).comp
        ⟨(evaluatePathAt α μ 1 : Path →ₗ[𝕜] Fiber), continuous_evaluatePathAt_member α μ 1⟩)

omit [IsScalarTower ℝ 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem evaluatePath_removeHaarPathEndpoints (a : Path) :
    evaluatePath α μ (removeHaarPathEndpoints α μ a)=
      removePathEndpoints α μ (evaluatePath α μ a) := by
  apply ContinuousMap.ext
  intro t
  change evaluatePath α μ (a -
    (separatedHaarPath α μ leftEndpointWeight (𝕜 := 𝕜) (evaluatePathAt α μ 0 a) +
      separatedHaarPath α μ rightEndpointWeight (𝕜 := 𝕜) (evaluatePathAt α μ 1 a))) t=
    evaluatePath α μ a t -
      (leftEndpointWeight (𝕜 := 𝕜) t • evaluatePath α μ a 0+rightEndpointWeight (𝕜 := 𝕜) t • evaluatePath α μ a 1)
  rw [map_sub, map_add, ContinuousMap.sub_apply, ContinuousMap.add_apply, evaluatePath_separated,
    evaluatePath_separated]
  rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem removePathEndpoints_zero (a : C(I, Fiber)) : removePathEndpoints α μ a 0=0 := by
  change a 0 - (leftEndpointWeight (𝕜 := 𝕜) 0 • a 0+rightEndpointWeight (𝕜 := 𝕜) 0 • a 1)=0
  simp

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem removePathEndpoints_one (a : C(I, Fiber)) : removePathEndpoints α μ a 1=0 := by
  change a 1 - (leftEndpointWeight (𝕜 := 𝕜) 1 • a 0+rightEndpointWeight (𝕜 := 𝕜) 1 • a 1)=0
  simp

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
theorem denseRange_haarSuspensionComparison : DenseRange (haarSuspensionComparison α μ) := by
  let C := removePathEndpoints α μ
  let E := evaluatePath α μ
  intro y
  have hy : C y.val = y.val := by
    apply ContinuousMap.ext
    intro t
    change y.val t - (leftEndpointWeight (𝕜 := 𝕜) t • y.val 0+rightEndpointWeight (𝕜 := 𝕜) t • y.val 1)=y.val t
    rw [y.property.1,y.property.2,smul_zero,smul_zero,add_zero,sub_zero]
  have hDense : y.val ∈ closure (Set.range fun a : Path => C (E a)) := by
    rw [← hy]
    exact map_mem_closure C.continuous (denseRange_evaluatePath α μ y.val)
      (fun _ h => by obtain ⟨a,rfl⟩ := h; exact ⟨a,rfl⟩)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := Metric.mem_closure_iff.mp hDense ε hε
  let b := removeHaarPathEndpoints α μ a
  have hb : evaluatePath α μ b=C (E a) := evaluatePath_removeHaarPathEndpoints α μ a
  obtain ⟨x,hx⟩ := exists_haarSuspensionInclusion_preimage α μ b
    ((congrArg (fun h : C(I, Fiber) => h 0) hb).trans (removePathEndpoints_zero α μ (E a)))
    ((congrArg (fun h : C(I, Fiber) => h 1) hb).trans (removePathEndpoints_one α μ (E a)))
  refine ⟨haarSuspensionComparison α μ x,⟨x,rfl⟩,?_⟩
  change dist y.val (evaluatePath α μ (haarSuspensionInclusion α μ x)) < ε
  rw [hx,hb]
  exact ha

end Bost.LocallyCompact.HaarCrossedProduct
