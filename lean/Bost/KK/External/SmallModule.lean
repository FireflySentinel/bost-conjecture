module

public import Bost.KK.External.CStarShrink
public import Bost.KK.External.TensorBase
public import Bost.Analytic.KasparovCoefficientEquiv
public import Bost.LocallyCompact.KasparovUnitization
public import Bost.Analytic.HilbertModuleSeparable
public import Mathlib.Analysis.Normed.Module.TransferInstance

@[expose] public section

noncomputable section
open Bost.Analytic ContinuousLinearMap TopologicalSpace


namespace Bost.KK.External

universe u v w

variable (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [Small.{u} X]

def SmallSpace := Shrink.{u} X

abbrev spaceEquiv : SmallSpace.{u} X ≃ X := (equivShrink X).symm

instance : NormedAddCommGroup (SmallSpace.{u} X) := (spaceEquiv X).normedAddCommGroup

instance : NormedSpace ℂ (SmallSpace.{u} X) := (spaceEquiv X).addEquiv.normedSpace ℂ

def spaceIso : SmallSpace.{u} X ≃ₗᵢ[ℂ] X where
  toLinearEquiv := ((spaceEquiv X).addEquiv).linearEquiv ℂ
  norm_map' _ := rfl

instance : CompleteSpace (SmallSpace.{u} X) := (spaceIso X).toIsometryEquiv.completeSpace_iff.mpr inferInstance

variable {B : Type w} [NonUnitalCStarAlgebra B] (M : HilbertModule.{0,w,v} ℂ B) [Small.{u} M.V]

abbrev moduleIso : SmallSpace.{u} M.V ≃ₗᵢ[ℂ] M.V := spaceIso M.V

def shrinkOperator : (M.V →L[ℂ] M.V) →L[ℂ] ((SmallSpace.{u} M.V) →L[ℂ] (SmallSpace.{u} M.V)) :=
  ((ContinuousLinearMap.compL ℂ (SmallSpace.{u} M.V) M.V (SmallSpace.{u} M.V)) (moduleIso M).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ (SmallSpace.{u} M.V) M.V M.V).flip (moduleIso M).toLinearIsometry.toContinuousLinearMap)

@[simp] theorem shrinkOperator_apply (T : M.V →L[ℂ] M.V) (x : (SmallSpace.{u} M.V)) :
    shrinkOperator M T x = (moduleIso M).symm (T ((moduleIso M) x)) := rfl

theorem norm_shrinkOperator (T : M.V →L[ℂ] M.V) : ‖shrinkOperator M T‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [shrinkOperator_apply,(moduleIso M).symm.norm_map,← (moduleIso M).norm_map x]
  exact T.le_opNorm ((moduleIso M) x)

def smallModule : HilbertModule.{0,w,u} ℂ B where
  V := (SmallSpace.{u} M.V)
  right := (shrinkOperator M).comp M.right
  right_mul b c x := (moduleIso M).injective (by simp only [ContinuousLinearMap.comp_apply,shrinkOperator_apply,LinearIsometryEquiv.apply_symm_apply,M.right_mul])
  right_bound b x := by change ‖shrinkOperator M (M.right b) x‖ ≤ _; rw [shrinkOperator_apply,(moduleIso M).symm.norm_map,← (moduleIso M).norm_map x]; exact M.right_bound b ((moduleIso M) x)
  inner x y := M.inner ((moduleIso M) x) ((moduleIso M) y)
  inner_add x y z := by rw [map_add,M.inner_add]
  inner_smul r x y := by rw [map_smul,M.inner_smul]
  inner_right x y b := by change M.inner ((moduleIso M) x) ((moduleIso M) ((moduleIso M).symm (M.right b ((moduleIso M) y)))) = _; rw [LinearIsometryEquiv.apply_symm_apply,M.inner_right]
  inner_star x y := M.inner_star _ _
  inner_positive x := M.inner_positive _
  inner_norm x := by rw [M.inner_norm,(moduleIso M).norm_map]
  inner_bound x y := by rw [← (moduleIso M).norm_map x,← (moduleIso M).norm_map y]; exact M.inner_bound _ _

local notation "Q" => smallModule M

local instance : PartialOrder B := CStarAlgebra.spectralOrder B
local instance : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B

theorem smallModule_isAdjoint (T S : M.V →L[ℂ] M.V) (h : M.IsAdjoint T S) :
    (Q).IsAdjoint (shrinkOperator M T) (shrinkOperator M S) := by
  intro x y
  change M.inner ((moduleIso M) ((moduleIso M).symm (T ((moduleIso M) x)))) ((moduleIso M) y) = M.inner ((moduleIso M) x) ((moduleIso M) ((moduleIso M).symm (S ((moduleIso M) y))))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using h ((moduleIso M) x) ((moduleIso M) y)

def shrinkAdjointable : M.adjointable →⋆ₐ[ℂ] (Q).adjointable where
  toFun T := ⟨shrinkOperator M T.val,shrinkOperator M (star T).val,smallModule_isAdjoint M _ _ (M.isAdjoint_star T)⟩
  map_zero' := Subtype.ext (map_zero (shrinkOperator M))
  map_add' T S := Subtype.ext (map_add (shrinkOperator M) T.val S.val)
  map_mul' T S := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change (moduleIso M).symm (T.val (S.val ((moduleIso M) x))) =
      (moduleIso M).symm (T.val ((moduleIso M) ((moduleIso M).symm (S.val ((moduleIso M) x)))))
    rw [LinearIsometryEquiv.apply_symm_apply])
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change (moduleIso M).symm ((moduleIso M) x) = x
    exact (moduleIso M).symm_apply_apply x)
  commutes' r := Subtype.ext (ContinuousLinearMap.ext fun x => by
    change (moduleIso M).symm (r • ((moduleIso M) x)) = r • x
    rw [map_smul]
    exact congrArg (fun y : SmallSpace.{u} M.V => r • y) ((moduleIso M).symm_apply_apply x))
  map_star' T := Subtype.ext (((Q).isAdjoint_star ⟨shrinkOperator M T.val,shrinkOperator M (star T).val,
    smallModule_isAdjoint M _ _ (M.isAdjoint_star T)⟩).unique (smallModule_isAdjoint M _ _ (M.isAdjoint_star T))).symm

theorem shrinkOperator_rankOne (x y : M.V) : shrinkOperator M (M.rankOne x y) = (Q).rankOne ((moduleIso M).symm x) ((moduleIso M).symm y) := by
  ext z
  change (moduleIso M).symm (M.right (M.inner y ((moduleIso M) z)) x) =
    (moduleIso M).symm (M.right (M.inner ((moduleIso M) ((moduleIso M).symm y)) ((moduleIso M) z)) ((moduleIso M) ((moduleIso M).symm x)))
  simp only [LinearIsometryEquiv.apply_symm_apply]

theorem shrinkAdjointable_compact (T : M.adjointable) (hT : T.val ∈ M.compactOperators) :
    (shrinkAdjointable M T).val ∈ (Q).compactOperators :=
  M.mapsTo_compact (Q) (shrinkOperator M) (fun x y => by
    have h := shrinkOperator_rankOne M x y
    exact h.symm ▸ (Q).rankOne_mem_compact _ _) hT

theorem shrinkModule_countablyGenerated [SeparableSpace B] (hM : M.CountablyGenerated) : (Q).CountablyGenerated := by
  have := M.separableSpace_of_countablyGenerated hM
  have : SeparableSpace (Q).V := (moduleIso M).symm.surjective.denseRange.separableSpace (moduleIso M).symm.continuous
  exact (Q).countablyGenerated_of_separableSpace

section Cycles

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*} [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
  (E : EquivariantHilbertModule.{v} β) [Small.{u} E.hilbert.V]

local notation "eE" => moduleIso E.hilbert

abbrev shrinkEquivariant : EquivariantHilbertModule.{u} β where
  hilbert := smallModule E.hilbert
  act g := (eE).trans ((E.act g).trans (eE).symm)
  act_one x := (eE).injective (by change (eE) ((eE).symm (E.act 1 ((eE) x))) = (eE) x; rw [LinearIsometryEquiv.apply_symm_apply,E.act_one])
  act_mul g h x := (eE).injective (by change (eE) ((eE).symm (E.act (g*h) ((eE) x))) = (eE) ((eE).symm (E.act g ((eE) ((eE).symm (E.act h ((eE) x)))))); simp only [LinearIsometryEquiv.apply_symm_apply,E.act_mul])
  act_right g x b := (eE).injective (by
    change (eE) ((eE).symm (E.act g ((eE) ((eE).symm (E.hilbert.right b ((eE) x)))))) =
      (eE) ((eE).symm (E.hilbert.right (β g b) ((eE) ((eE).symm (E.act g ((eE) x))))))
    simp only [LinearIsometryEquiv.apply_symm_apply,E.act_right])
  act_inner g x y := by
    change E.hilbert.inner ((eE) ((eE).symm (E.act g ((eE) x)))) ((eE) ((eE).symm (E.act g ((eE) y)))) = β g (E.hilbert.inner ((eE) x) ((eE) y))
    simp only [LinearIsometryEquiv.apply_symm_apply,E.act_inner]

omit [TopologicalSpace G] in
theorem shrink_translate (g : G) (T : E.hilbert.adjointable) :
    (shrinkEquivariant E).translate g (shrinkAdjointable E.hilbert T) = shrinkAdjointable E.hilbert (E.translate g T) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (eE).symm (E.act g ((eE) ((eE).symm (T.val ((eE) ((eE).symm (E.act g⁻¹ ((eE) x)))))))) =
    (eE).symm (E.act g (T.val (E.act g⁻¹ ((eE) x))))
  simp only [LinearIsometryEquiv.apply_symm_apply]

variable [SeparableSpace B] (c : ContinuousKasparovCycle.{_,0,_,_,v} α β) [Small.{u} c.E.hilbert.V]

local notation "Mc" => c.E.hilbert
local notation "Jc" => shrinkEquivariant c.E
local notation "Fc" => shrinkAdjointable c.E.hilbert

omit [SeparableSpace B] in
theorem smallModule_defect (g : G) (a : A) :
    Fc ((c.E.translate g c.operator - c.operator) * c.toKasparovCycle.adjointableRepresentation a) =
      ((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a) := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T := c.E.translate g c.operator
  calc
    Fc ((T-c.operator)*R) = Fc (T-c.operator)*Fc R := map_mul Fc _ _
    _ = (Fc T-Fc c.operator)*Fc R := congrArg (·*Fc R) (map_sub Fc T c.operator)
    _ = _ := congrArg (fun V => (V-Fc c.operator)*Fc R) (shrink_translate c.E g c.operator).symm

omit [SeparableSpace B] in
theorem smallModule_continuousDefect (a : A) :
    Continuous fun g : G =>
      (((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val := by
  have h := (shrinkOperator Mc).continuous.comp (c.continuous_equivariance_defect a)
  exact h.congr (fun g => congrArg Subtype.val (smallModule_defect c g a))

omit [SeparableSpace B] in
theorem smallModule_compactCommutator (a : A) :
    (Fc c.operator * Fc (c.toKasparovCycle.adjointableRepresentation a) - Fc (c.toKasparovCycle.adjointableRepresentation a) * Fc c.operator).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := c.operator*R-R*c.operator
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    shrinkAdjointable_compact Mc T (c.compact_commutator a)
  have he : Fc T = Fc c.operator * Fc (c.toKasparovCycle.adjointableRepresentation a) - Fc (c.toKasparovCycle.adjointableRepresentation a) * Fc c.operator :=
    (map_sub Fc _ _).trans (congrArg₂ (·-·) (map_mul Fc _ _) (map_mul Fc _ _))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem smallModule_compactSquare (a : A) :
    ((Fc c.operator * Fc c.operator - 1) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.operator*c.operator-1)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    shrinkAdjointable_compact Mc T (c.compact_square a)
  have he : Fc T = (Fc c.operator * Fc c.operator - 1) * Fc (c.toKasparovCycle.adjointableRepresentation a) :=
    (map_mul Fc _ _).trans
      (congrArg (fun V => V*Fc R) ((map_sub Fc _ _).trans
        (congrArg₂ (·-·) (map_mul Fc _ _) (map_one Fc))))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem smallModule_compactAdjoint (a : A) :
    ((Fc c.operator - star (Fc c.operator)) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈ (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.operator-star c.operator)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    shrinkAdjointable_compact Mc T (c.compact_adjoint a)
  have he : Fc T = (Fc c.operator - star (Fc c.operator)) * Fc (c.toKasparovCycle.adjointableRepresentation a) :=
    (map_mul Fc _ _).trans
      (congrArg (fun V => V*Fc R) ((map_sub Fc _ _).trans
        (congrArg (Fc c.operator - ·) (map_star Fc c.operator))))
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) he) ▸ h

omit [SeparableSpace B] in
theorem smallModule_compactEquivariance (g : G) (a : A) :
    (((Jc).translate g (Fc c.operator) - Fc c.operator) * Fc (c.toKasparovCycle.adjointableRepresentation a)).val ∈
      (Jc).hilbert.compactOperators := by
  let R := c.toKasparovCycle.adjointableRepresentation a
  let T : (Mc).adjointable := (c.E.translate g c.operator-c.operator)*R
  have h : (Fc T).val ∈ (Jc).hilbert.compactOperators :=
    shrinkAdjointable_compact Mc T (c.compact_equivariance g a)
  exact (congrArg (fun V : (Jc).hilbert.adjointable => V.val) (smallModule_defect c g a)) ▸ h

def shrinkCycle : ContinuousKasparovCycle.{_,0,_,_,u} α β where
  E := Jc
  countablyGenerated := shrinkModule_countablyGenerated Mc c.countablyGenerated
  grading := Fc c.grading
  grading_star := by change star (Fc c.grading) = Fc c.grading; rw [← map_star,c.grading_star]
  grading_square := by change Fc c.grading * Fc c.grading = 1; rw [← map_mul,c.grading_square,map_one]
  grading_equivariant g := by rw [shrink_translate,c.grading_equivariant]
  representation := ((Jc).hilbert.adjointable.val.toNonUnitalAlgHom.comp (Fc).toAlgHom.toNonUnitalAlgHom).comp c.toKasparovCycle.adjointableRepresentation.toNonUnitalAlgHom
  representation_star a := by
    change (Jc).hilbert.IsAdjoint (Fc (c.toKasparovCycle.adjointableRepresentation a)).val (Fc (c.toKasparovCycle.adjointableRepresentation (star a))).val
    let R := c.toKasparovCycle.adjointableRepresentation
    have h : Fc (R (star a)) = star (Fc (R a)) :=
      (congrArg Fc (map_star R a)).trans (map_star Fc (R a))
    exact (congrArg (fun t => (Jc).hilbert.IsAdjoint (Fc (R a)).val t.val) h).mpr
      ((Jc).hilbert.isAdjoint_star (Fc (R a)))
  representation_bound a := (norm_shrinkOperator Mc (c.representation a)).trans (c.representation_bound a)
  representation_even a := by
    let R := c.toKasparovCycle.adjointableRepresentation a
    have h : c.grading*R = R*c.grading := Subtype.ext (c.representation_even a)
    have he := congrArg (fun T : (Mc).adjointable => Fc T) h
    change (Fc c.grading * Fc R).val = (Fc R * Fc c.grading).val
    exact congrArg Subtype.val (by simpa only [map_mul] using he)
  representation_equivariant g a := by
    let R := c.toKasparovCycle.adjointableRepresentation
    have h : c.E.translate g (R a) = R (α g a) := Subtype.ext (c.representation_equivariant g a)
    have hTransport := (shrink_translate c.E g (R a)).trans (congrArg Fc h)
    exact congrArg Subtype.val hTransport
  operator := Fc c.operator
  operator_odd := by
    have h := congrArg (fun T : (Mc).adjointable => Fc T) c.operator_odd
    change Fc c.grading * Fc c.operator = -(Fc c.operator * Fc c.grading)
    simpa only [map_mul,map_neg] using h
  compact_commutator := smallModule_compactCommutator c
  compact_square := smallModule_compactSquare c
  compact_adjoint := smallModule_compactAdjoint c
  compact_equivariance := smallModule_compactEquivariance c
  continuous_domain := c.continuous_domain
  continuous_codomain := c.continuous_codomain
  continuous_module := ⟨fun x => (moduleIso Mc).symm.continuous.comp (c.continuous_module.continuous_orbit ((moduleIso Mc) x))⟩
  continuous_equivariance_defect := smallModule_continuousDefect c

end Cycles

end Bost.KK.External
