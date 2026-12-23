module

public import Bost.KK.Complexify.Object
public import Bost.KK.RealCStar.Foundation
public import Bost.Statement.Reduced

public noncomputable section
open scoped BoundedContinuousFunction
open Bost.Analytic Bost.Lafforgue.Dirac

namespace Bost.KK.Complexify

open Existence Statement

set_option backward.isDefEq.respectTransparency false

universe u v

section Map
variable {G : Type v} [Group G] [TopologicalSpace G]
  {K : Subgroup G} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {A B : Type u}
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  [NonUnitalNormedRing B] [NormedSpace 𝕜' B] [StarRing B] [CStarRing B]
  {α : IsometricAction 𝕜 K A} [α.PreservesStar]
  {β : IsometricAction 𝕜' K B} [β.PreservesStar]

private def mapSection (F : A → B) (hF : Continuous F) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ a, ‖F a‖ ≤ M * ‖a‖) (he : ∀ k a, F (α k a)=β k (F a))
    (f : Induced K α) : Induced K β :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => F (f.val g)) (hF.comp f.val.continuous)
      (M * ‖f‖) (fun g => (hB _).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le g) hM)),
    fun g k => (congrArg F (f.apply_mul g k)).trans (he _ _),
    (f.vanishes.const_mul M hM (fun _ => norm_nonneg _)).mono (fun g => hB (f.val g))⟩

private theorem mapSection_norm_le (F : A → B) (hF : Continuous F) (M : ℝ) (hM : 0 ≤ M)
    (hB : ∀ a, ‖F a‖ ≤ M * ‖a‖) (he : ∀ k a, F (α k a)=β k (F a))
    (f : Induced K α) : ‖mapSection F hF M hM hB he f‖ ≤ M * ‖f‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg hM (norm_nonneg _))).2
    (fun g => (hB (f.val g)).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le g) hM))
end Map

section Form
variable {G : Type v} [Group G] [TopologicalSpace G]
  {K : Subgroup G} {A B : Type u}
  [NonUnitalNormedRing A] [NormedSpace ℝ A] [StarRing A] [CStarRing A]
  [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℝ K A} [α.PreservesStar] {β : IsometricAction ℂ K B} [β.PreservesStar]
  (R : RealForm A B) (hc : IsCompat (asData R) α β)

private def inducedInclFun : Induced K α → Induced K β :=
  mapSection R.ι (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous 1 zero_le_one
    (fun a => by rw [R.norm_ι,one_mul]) (fun k a => (hc k a).symm)

private def inducedIncl : Induced K α →⋆ₙₐ[ℝ] Induced K β where
  toFun := inducedInclFun R hc
  map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_zero R.ι)
  map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_add R.ι _ _)
  map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_smul R.ι _ _)
  map_mul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_mul R.ι _ _)
  map_star' _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_star R.ι _)

private theorem inducedIncl_norm (f : Induced K α) : ‖inducedIncl R hc f‖=‖f‖ := by
  change ‖(inducedInclFun R hc f).val‖=‖f.val‖
  rw [BoundedContinuousFunction.norm_eq_iSup_norm,BoundedContinuousFunction.norm_eq_iSup_norm]
  exact congrArg (fun f : G → ℝ => ⨆ g,f g) (funext fun g => R.norm_ι (f.val g))

private def inducedPart (F : B →L[ℝ] A) (he : ∀ k a, F (β k a)=α k (F a)) :
    Induced K β →L[ℝ] Induced K α :=
  LinearMap.mkContinuous
    { toFun := mapSection F F.continuous ‖F‖ (norm_nonneg _) F.le_opNorm he
      map_add' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_add F _ _)
      map_smul' _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_smul F _ _) }
    ‖F‖ (mapSection_norm_le F F.continuous ‖F‖ (norm_nonneg _) F.le_opNorm he)

private def inducedRe : Induced K β →L[ℝ] Induced K α := inducedPart R.re hc.re_apply
private def inducedIm : Induced K β →L[ℝ] Induced K α := inducedPart R.im hc.im_apply

def inducedRealForm : RealForm (Induced K α) (Induced K β) where
  ι := inducedIncl R hc
  norm_ι := inducedIncl_norm R hc
  re := inducedRe R hc
  im := inducedIm R hc
  re_ι _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => R.re_ι _)
  im_ι _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => R.im_ι _)
  re_I _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => R.re_I _)
  im_I _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => R.im_I _)
  decompose _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => R.decompose _)
  norm_conj f := by
    change ‖(inducedIncl R hc (inducedRe R hc f) +
      Complex.I • inducedIncl R hc (-inducedIm R hc f)).val‖ = ‖f.val‖
    rw [BoundedContinuousFunction.norm_eq_iSup_norm,BoundedContinuousFunction.norm_eq_iSup_norm]
    exact congrArg (fun f : G → ℝ => ⨆ g,f g) (funext fun g => R.norm_conj (f.val g))

@[simp] theorem inducedRealForm_incl_apply (f : Induced K α) (g : G) :
    ((inducedRealForm R hc).ι f).val g=R.ι (f.val g) := by rfl

@[simp] theorem inducedRealForm_re_apply (f : Induced K β) (g : G) :
    ((inducedRealForm R hc).re f).val g=R.re (f.val g) := by rfl

@[simp] theorem inducedRealForm_im_apply (f : Induced K β) (g : G) :
    ((inducedRealForm R hc).im f).val g=R.im (f.val g) := by rfl

theorem inducedRealForm_compat [IsTopologicalGroup G] : IsCompat (asData (inducedRealForm R hc)) (inducedAction K α) (inducedAction K β) :=
  fun _ _ => Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

private theorem realForm_isCStar {X Y : Type*} [NonUnitalNormedRing X] [StarRing X]
    [NormedSpace ℝ X] [StarModule ℝ X] [IsScalarTower ℝ X X] [SMulCommClass ℝ X X]
    [NonUnitalCStarAlgebra Y] (S : RealForm X Y) : IsCStar ℝ X := by
  apply RealCStar.isCStar_iff_quasi.mpr
  intro a
  obtain ⟨y,hy,hy'⟩ := (RealCStar.isCStar_iff_quasi.mp (isCStar_of_nonUnitalCStarAlgebra Y)) (S.ι a)
  refine ⟨S.re y,?_,?_⟩
  · simpa only [←map_star,←map_mul,map_add,map_zero,S.re_mul,S.re_ι,S.im_ι,zero_mul,sub_zero]
      using congrArg S.re hy
  · simpa only [←map_star,←map_mul,map_add,map_zero,S.re_mul,S.re_ι,S.im_ι,mul_zero,sub_zero]
      using congrArg S.re hy'

end Form

end Bost.KK.Complexify

namespace Bost.KK

open Complexify Existence Statement

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  (K : Subgroup G) [IsClosed (K : Set G)]

@[expose] def Obj.realIndAlgebra (X : Obj.{max u v} ℝ K) : GAlgebra.{max u v} ℝ G :=
  realAlgebra (Induced K X.alg.action) (inducedAction K X.alg.action)

private theorem realIndAlgebra_admissible (X : Obj.{max u v} ℝ K) :
    (Obj.realIndAlgebra K X).Admissible := by
  obtain ⟨Y,R,hc⟩ := exists_complexification X
  exact ⟨inferInstanceAs (inducedAction K X.alg.action).PreservesStar,
    realForm_isCStar (inducedRealForm R hc),inferInstanceAs (TopologicalSpace.SeparableSpace (Induced K X.alg.action))⟩

@[expose] def Obj.realInd (X : Obj.{max u v} ℝ K) : Obj.{max u v} ℝ G where
  alg := X.realIndAlgebra K
  admissible := by exact realIndAlgebra_admissible K X
  continuous := inferInstanceAs (inducedAction K X.alg.action).StronglyContinuous

end Bost.KK
