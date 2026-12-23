module

public import Bost.KK.Complexify.Cycle
public import Bost.KK.Complexify.PathData
public import Bost.LocallyCompact.HaarRealComplexCoordinates
public import Bost.LocallyCompact.HaarUntwistingK

@[expose] public noncomputable section
open Filter MeasureTheory MeasureTheory.Measure

namespace Bost.LocallyCompact.HaarComplexification

open Analytic KTheory KK.Existence KK.Complexify


universe u

variable {G : Type*} {A B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace ℝ A] [StarRing A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℝ G A} [α.StronglyContinuous]
    {β : IsometricAction ℂ G B} [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
    (R : RealForm A B)

local notation "X" => HaarCrossedProduct α μ
local notation "Y" => HaarCrossedProduct β μ
local instance : NormedSpace ℝ Y := inferInstanceAs (NormedSpace ℝ (Lp B 1 μ))

def coordinates : B ≃L[ℝ] A × A where
  toFun x := (R.re x, R.im x)
  invFun p := R.ι p.1 + Complex.I • R.ι p.2
  left_inv x := R.decompose x
  right_inv p := Prod.ext (R.re_mk _ _) (R.im_mk _ _)
  map_add' _ _ := Prod.ext (map_add R.re _ _) (map_add R.im _ _)
  map_smul' r x := Prod.ext (map_smul R.re r x) (map_smul R.im r x)
  continuous_toFun := R.re.continuous.prodMk R.im.continuous
  continuous_invFun := by
    have h : Continuous R.ι := (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous
    exact (h.comp continuous_fst).add ((h.comp continuous_snd).const_smul Complex.I)

variable (α β) in
def equiv : Y ≃L[ℝ] Cplx X :=
  (haarRealComplexCoordinates α β μ (coordinates R)).trans Cplx.toProdL.symm

local notation "F" => equiv α β μ R

theorem re_ae (x : Y) :
    (fun t => (F x).re t) =ᵐ[μ] fun t => R.re (x t) :=
  haarRealComplexCoordinates_fst_ae α β μ (coordinates R) x

theorem im_ae (x : Y) :
    (fun t => (F x).im t) =ᵐ[μ] fun t => R.im (x t) :=
  haarRealComplexCoordinates_snd_ae α β μ (coordinates R) x

theorem equiv_smul (z : ℂ) (x : Y) : F (z • x) = z • F x := by
  have hr := re_ae (α := α) μ R x
  have hi := im_ae (α := α) μ R x
  have hz := HaarCrossedProduct.coe_smul z x
  apply Cplx.ext <;> apply HaarCrossedProduct.ext
  · refine (re_ae (α := α) μ R (z • x)).trans ?_
    refine EventuallyEq.trans ?_ ((Lp.coeFn_sub (show Lp A 1 μ from z.re • (F x).re)
      (show Lp A 1 μ from z.im • (F x).im)).trans
        (((HaarCrossedProduct.coe_smul z.re (F x).re).trans (hr.const_smul _)).sub
         ((HaarCrossedProduct.coe_smul z.im (F x).im).trans (hi.const_smul _)))).symm
    exact (hz.fun_comp R.re).trans (Eventually.of_forall fun t => R.re_smul z (x t))
  · refine (im_ae (α := α) μ R (z • x)).trans ?_
    refine EventuallyEq.trans ?_ ((HaarCrossedProduct.coe_add (z.re • (F x).im) (z.im • (F x).re)).trans
       (((HaarCrossedProduct.coe_smul z.re (F x).im).trans (hi.const_smul _)).add
        ((HaarCrossedProduct.coe_smul z.im (F x).re).trans (hr.const_smul _)))).symm
    exact (hz.fun_comp R.im).trans (Eventually.of_forall fun t =>
      (R.im_smul z (x t)).trans (add_comm _ _))

variable {R} (h : IsCompat (asData R) α β)

include h in
theorem equiv_mul (x y : Y) : F (x * y) = F x * F y := by
  apply Cplx.toProd_injective
  refine haarRealComplexCoordinates_mul α β μ (coordinates R) ?_ ?_ x y
  · exact fun g b => Prod.ext (h.re_apply g b) (h.im_apply g b)
  · exact fun b c => Prod.ext (R.re_mul b c) (R.im_mul b c)

def hom (h : IsCompat (asData R) α β) : Y →ₙₐ[ℂ] Cplx X where
  toFun := F
  map_zero' := map_zero F
  map_add' := map_add F
  map_mul' := equiv_mul μ h
  map_smul' := equiv_smul μ R

def inv (h : IsCompat (asData R) α β) : Cplx X →ₙₐ[ℂ] Y where
  toFun := (F).symm
  map_zero' := map_zero (F).symm
  map_add' := map_add (F).symm
  map_mul' x y := (F).injective (by rw [equiv_mul μ h]; simp)
  map_smul' z x := (F).injective (by rw [equiv_smul μ R]; simp)

def equivK (h : IsCompat (asData R) α β) (j : ℤ) :
    NonUnitalK ℂ (I := Y) j ≃+ NonUnitalK ℂ (I := Cplx X) j :=
  CoefficientUntwisting.nonUnitalK_equiv_of_inverse j (hom μ h) (inv μ h)
    (F).continuous (F).symm.continuous (NonUnitalAlgHom.ext fun x => (F).symm_apply_apply x)
    (NonUnitalAlgHom.ext fun x => (F).apply_symm_apply x)

end Bost.LocallyCompact.HaarComplexification
