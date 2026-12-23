module

public import Bost.MeyerNest.ClosedInductionHom
public import Bost.KK.Pullback
public import Bost.MeyerNest.KKCone.Basic
public import Bost.Criterion.Haar.CompactInducedData

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Filter Topology
open scoped BoundedContinuousFunction ZeroAtInfty Pointwise

namespace Bost.MeyerNest.ClosedInduction

open KK Analytic Lafforgue.Dirac Criterion.Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)] (K : Subgroup H)
  (hK : IsCompact (K : Set H)) (A : Obj.{max u v} ℂ K)

local instance : LocallyCompactSpace H := hH.locallyCompactSpace

abbrev outerSubgroup := K.map H.subtype

abbrev outerEquiv : K ≃* outerSubgroup H K :=
  K.equivMapOfInjective H.subtype H.subtype_injective

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] hH in
theorem outerSubgroup_compact (hK : IsCompact (K : Set H)) :
    IsCompact (outerSubgroup H K : Set G) :=
  hK.image continuous_subtype_val

variable [IsClosed (K : Set H)] [IsClosed (outerSubgroup H K : Set G)]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] hH [IsClosed (K : Set H)] [IsClosed (outerSubgroup H K : Set G)] in
theorem continuous_outerEquiv_symm : Continuous (outerEquiv H K).symm := by
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  have h : Subtype.val ∘ Subtype.val ∘ ⇑(outerEquiv H K).symm =
    fun x : outerSubgroup H K => x.val := by
    funext x
    exact congrArg Subtype.val ((outerEquiv H K).apply_symm_apply x)
  rw [h]
  exact continuous_subtype_val

abbrev outerObj : Obj.{max u v} ℂ (outerSubgroup H K) :=
  A.pullback (outerEquiv H K).symm.toMonoidHom (continuous_outerEquiv_symm H K)

local notation "L" => outerSubgroup H K
local notation "B" => A.ind K
local notation "D" => Induced L (Statement.GAlgebra.action (Obj.alg (outerObj H K A)))
local notation "E" => Induced H (Statement.GAlgebra.action (Obj.alg B))

def restrictedSection (f : D) : Induced K A.alg.action := by
  let c := inducedToCompact L (outerSubgroup_compact H K hK) (outerObj H K A).alg.action f
  let j : CocompactMap H G := ⟨⟨Subtype.val,continuous_subtype_val⟩,by
    apply CocompactMap.tendsto_of_forall_preimage
    intro U hU
    exact hH.isProperMap_subtypeVal.isCompact_preimage hU⟩
  refine compactToInduced K hK A.alg.action ⟨c.val.comp j,fun g k => ?_⟩
  have h := f.apply_mul (g : G) (outerEquiv H K k)
  change f.val ((g : G) * k.val.val) =
    A.alg.action ((outerEquiv H K).symm ((outerEquiv H K k)⁻¹)) (f.val g) at h
  rw [← map_inv, MulEquiv.symm_apply_apply] at h
  exact h

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsClosed (K : Set H)] [IsClosed (outerSubgroup H K : Set G)] in
@[simp] theorem restrictedSection_apply (f : D) (h : H) :
    (restrictedSection H K hK A f).val h = f.val h := rfl

def restrictedSectionCLM : D →L[ℂ] Induced K A.alg.action :=
  LinearMap.mkContinuous
    { toFun := restrictedSection H K hK A
      map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl))
      map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext (fun _ => rfl)) }
    1 (fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
        (fun h => f.norm_apply_le h))

def outerQuotient : G ⧸ L → G ⧸ H :=
  Quotient.map' id (fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨k,hk,hke⟩ := h
    change a⁻¹ * b ∈ H
    rw [← hke]
    exact k.property)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hH
  [IsClosed (K : Set H)] [IsClosed (outerSubgroup H K : Set G)] in
theorem continuous_outerQuotient : Continuous (outerQuotient H K) := by
  apply (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
  exact QuotientGroup.continuous_mk

def indStagesCurry (f : D) : E := by
  let c (g : G) := restrictedSection H K hK A (inducedAction L (outerObj H K A).alg.action g⁻¹ f)
  have hc : Continuous c :=
    (restrictedSectionCLM H K hK A).continuous.comp
      ((IsometricAction.StronglyContinuous.continuous_orbit
        (α := inducedAction L (outerObj H K A).alg.action) f).comp continuous_inv)
  have hcf (g : G) (h : H) : (c g).val h = f.val (g * (h:G)) := by
    change f.val ((g⁻¹)⁻¹ * (h:G)) = _
    rw [inv_inv]
  let a := BoundedContinuousFunction.ofNormedAddCommGroup c hc ‖f‖ (fun g =>
    (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr (fun h =>
      (congrArg norm (hcf g h)).trans_le (f.norm_apply_le _)))
  refine ⟨a,fun g h => ?_,?_⟩
  · apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro t
    change (c (g*h)).val t = (inducedAction K A.alg.action h⁻¹ (c g)).val t
    rw [inducedAction_apply,inv_inv,hcf,hcf]
    exact congrArg f.val (mul_assoc _ _ _)
  · intro ε hε
    obtain ⟨D₀,hD,hd⟩ := f.vanishes (ε/2) (half_pos hε)
    refine ⟨outerQuotient H K '' D₀,hD.image (continuous_outerQuotient H K),fun g hg => ?_⟩
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
    intro h
    change ‖(c g).val h‖ ≤ ε/2
    rw [hcf]
    apply (hd _ ?_).le
    intro hu
    apply hg
    refine ⟨QuotientGroup.mk (g*(h:G)),hu,?_⟩
    exact QuotientGroup.mk_mul_of_mem g h.property

omit [IsClosed (outerSubgroup H K : Set G)] in
@[simp] theorem indStagesCurry_apply (f : D) (g : G) (h : H) :
    ((indStagesCurry H K hK A f).val g).val h = f.val (g * (h:G)) := by
  change f.val ((g⁻¹)⁻¹*(h:G)) = _
  rw [inv_inv]

omit [IsClosed (outerSubgroup H K : Set G)] in
theorem compactFamily_uniformTail (a : E) {D₀ : Set G} (hD : IsCompact D₀)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set (H ⧸ K), IsCompact C ∧ ∀ z ∈ D₀,
      ∀ h : H, (h : H ⧸ K) ∉ C → ‖(a.val z).val h‖ < ε := by
  classical
  choose C hC ht using fun y : Induced K A.alg.action =>
    y.vanishes (ε/2) (half_pos hε)
  let F : Set (Induced K A.alg.action) := a.val '' D₀
  have hF : IsCompact F := hD.image a.val.continuous
  obtain ⟨s,hs⟩ := hF.elim_finite_subcover (fun y => Metric.ball y (ε/2))
    (fun _ => Metric.isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y,Metric.mem_ball_self (half_pos hε)⟩)
  refine ⟨⋃ y ∈ s, C y, s.finite_toSet.isCompact_biUnion (fun y _ => hC y),?_⟩
  intro z hz h hh
  obtain ⟨y,hy,hyz⟩ := mem_iUnion₂.mp (hs ⟨z,hz,rfl⟩)
  have hhy : (h : H ⧸ K) ∉ C y := fun h => hh (mem_iUnion₂.mpr ⟨y,hy,h⟩)
  have hr : ‖(a.val z).val h-y.val h‖ ≤ dist (a.val z) y := by
    rw [dist_eq_norm]
    exact BoundedContinuousFunction.norm_coe_le_norm (((show Induced K A.alg.action from a.val z)-y).val) h
  change dist (a.val z) y < ε/2 at hyz
  calc
    ‖(a.val z).val h‖ ≤ ‖(a.val z).val h-y.val h‖ + ‖y.val h‖ := norm_le_norm_sub_add _ _
    _ < ε := by linarith [ht y h hhy]

def indStagesUncurry (a : E) : D := by
  let eval : Induced K A.alg.action →L[ℂ] A.alg.carrier :=
    (BoundedContinuousFunction.evalCLM ℂ (1:H)).comp
      (inducedSubalgebra K A.alg.action).toSubmodule.subtypeL
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (fun g => (a.val g).val 1)
    (eval.continuous.comp a.val.continuous) ‖a‖
    (fun g => ((a.val g).norm_apply_le 1).trans (a.norm_apply_le g))
  have hmul (g : G) (h : H) : f (g*h) = (a.val g).val h := by
    have h1 : (show Induced K A.alg.action from a.val (g*h)).val 1 =
        (show Induced K A.alg.action from a.val g).val ((h⁻¹)⁻¹*1) :=
      congrArg (fun w : Induced K A.alg.action => w.val 1) (a.apply_mul g h)
    rw [inv_inv,mul_one] at h1
    exact h1
  refine ⟨f,fun g l => ?_,?_⟩
  · obtain ⟨k,rfl⟩ := (outerEquiv H K).surjective l
    refine (hmul g (k:H)).trans ?_
    have h := (a.val g).apply_mul 1 k
    rw [one_mul] at h
    change (a.val g).val (k:H) =
      A.alg.action ((outerEquiv H K).symm ((outerEquiv H K k)⁻¹)) ((a.val g).val 1)
    rw [← map_inv,MulEquiv.symm_apply_apply]
    exact h
  · intro ε hε
    obtain ⟨C,hC,hsmall⟩ := a.vanishes ε hε
    obtain ⟨D₀,hD,hCD⟩ := exists_isCompact_image_superset H hC
    obtain ⟨L₀,hL,hinner⟩ := compactFamily_uniformTail H K A a hD ε hε
    let U : Set H := (QuotientGroup.mk : H → H ⧸ K) ⁻¹' L₀
    have hU : IsCompact U := isCompact_preimage_compactCosetProjection K hK hL
    let V : Set G := D₀ * (Subtype.val '' U)
    have hV : IsCompact V := hD.mul (hU.image continuous_subtype_val)
    refine ⟨QuotientGroup.mk '' V,hV.image QuotientGroup.continuous_mk,fun g hg => ?_⟩
    by_cases hgC : (g : G ⧸ H) ∈ C
    · obtain ⟨z,hz,hzg⟩ := hCD hgC
      obtain ⟨h,rfl⟩ : ∃ h : H, g = z*h :=
        ⟨⟨z⁻¹*g,QuotientGroup.eq.mp hzg⟩,by simp⟩
      change ‖f (z*h)‖ < ε
      rw [hmul]
      apply hinner z hz h
      intro hh
      apply hg
      exact ⟨z*h,⟨z,hz,(h:G),⟨h,hh,rfl⟩,rfl⟩,rfl⟩
    · exact ((a.val g).norm_apply_le 1).trans_lt (hsmall g hgC)

omit [IsClosed (outerSubgroup H K : Set G)] in
@[simp] theorem indStagesUncurry_apply (a : E) (g : G) :
    (indStagesUncurry H K hK A a).val g = (a.val g).val 1 := rfl

omit [IsClosed (outerSubgroup H K : Set G)] in
theorem indStagesCurry_bijective : Function.Bijective (indStagesCurry H K hK A) := by
  constructor
  · apply Function.LeftInverse.injective (g := indStagesUncurry H K hK A)
    intro f
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    simp only [indStagesUncurry_apply,indStagesCurry_apply,Subgroup.coe_one,mul_one]
  · apply Function.RightInverse.surjective (g := indStagesUncurry H K hK A)
    intro a
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro g
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro h
    rw [indStagesCurry_apply,indStagesUncurry_apply]
    have h1 : (show Induced K A.alg.action from a.val (g*h)).val 1 =
        (show Induced K A.alg.action from a.val g).val ((h⁻¹)⁻¹*1) :=
      congrArg (fun w : Induced K A.alg.action => w.val 1) (a.apply_mul g h)
    rw [inv_inv,mul_one] at h1
    exact h1

def indStagesHom : EquivHom ((outerObj H K A).ind L) ((B).ind H) where
  toHom := {
    toFun := indStagesCurry H K hK A
    map_zero' := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      rw [indStagesCurry_apply]
      rfl
    map_add' f f' := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((indStagesCurry H K hK A (f+f')).val g).val h =
        ((indStagesCurry H K hK A f).val g).val h + ((indStagesCurry H K hK A f').val g).val h
      rw [indStagesCurry_apply,indStagesCurry_apply,indStagesCurry_apply]
      rfl
    map_mul' x y := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((indStagesCurry H K hK A (x*y)).val g).val h = ((indStagesCurry H K hK A x).val g).val h * ((indStagesCurry H K hK A y).val g).val h
      rw [indStagesCurry_apply,indStagesCurry_apply,indStagesCurry_apply]
      rfl
    map_smul' r x := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((indStagesCurry H K hK A (r • x)).val g).val h = r • ((indStagesCurry H K hK A x).val g).val h
      rw [indStagesCurry_apply,indStagesCurry_apply]
      rfl
    map_star' x := by
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro g
      apply Subtype.ext
      apply BoundedContinuousFunction.ext
      intro h
      change ((indStagesCurry H K hK A (star x)).val g).val h = star (((indStagesCurry H K hK A x).val g).val h)
      rw [indStagesCurry_apply,indStagesCurry_apply]
      rfl }
  equivariant g f := by
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro a
    apply Subtype.ext
    apply BoundedContinuousFunction.ext
    intro b
    change ((indStagesCurry H K hK A (inducedAction L _ g f)).val a).val b =
      ((indStagesCurry H K hK A f).val (g⁻¹*a)).val b
    rw [indStagesCurry_apply,indStagesCurry_apply,inducedAction_apply,mul_assoc]

def indStagesIso : (outerObj H K A).ind L ≅ ((B).ind H) :=
  KKCone.isoOfBijective (indStagesHom H K hK A) (indStagesCurry_bijective H K hK A)

end Bost.MeyerNest.ClosedInduction
