module

public import Bost.KK.Complexify.ClassMap
public import Bost.MeyerNest.KKCone.Basic

public noncomputable section
open scoped unitInterval
open Complex

namespace Bost.KK.Complexify

open Existence Analytic Statement MeyerNest

universe u v

set_option backward.isDefEq.respectTransparency false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable {G : Type v} [Group G] [TopologicalSpace G] {X Y : Obj.{u} ℝ G} (f : EquivHom X Y)

local notation "R" => GAlgebra.carrier (Obj.alg (KKCone.obj f))
local notation "C" => GAlgebra.carrier (Obj.alg (KKCone.obj (complexHom f)))

local instance complexRealNorm (W : Obj.{u} ℝ G) : NormedSpace ℝ (obj W).alg.carrier := NormedSpace.complexToReal
local instance complexConeRealNorm : NormedSpace ℝ C := NormedSpace.complexToReal

private theorem realCone_ext {p q : R} (h₁ : p.val.1=q.val.1) (h₂ : ∀ t, p.val.2 t=q.val.2 t) : p=q :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

private theorem complexCone_ext {p q : C} (h₁ : p.val.1=q.val.1) (h₂ : ∀ t, p.val.2 t=q.val.2 t) : p=q :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

private def coneInclFun (p : R) : C := by
  let y : ContinuousMap I (obj Y).alg.carrier := along (asData (form Y)).j
    (AddMonoidHomClass.isometry_of_norm (form Y).ι (form Y).norm_ι).continuous p.val.2
  refine ⟨((form X).ι p.val.1,y),?_,?_⟩
  · change (form Y).ι (p.val.2 0)=0
    rw [p.property.1,map_zero]
  · change (form Y).ι (p.val.2 1)=(complexHom f).toHom ((form X).ι p.val.1)
    exact (congrArg (form Y).ι p.property.2).trans (complexHom_ι f p.val.1).symm

private def coneIncl : R →⋆ₙₐ[ℝ] C where
  toFun := coneInclFun f
  map_zero' := complexCone_ext f (map_zero (form X).ι) fun _ => map_zero (form Y).ι
  map_add' _ _ := complexCone_ext f (map_add (form X).ι _ _) fun _ => map_add (form Y).ι _ _
  map_smul' _ _ := complexCone_ext f (map_smul (form X).ι _ _) fun _ => map_smul (form Y).ι _ _
  map_mul' _ _ := complexCone_ext f (map_mul (form X).ι _ _) fun _ => map_mul (form Y).ι _ _
  map_star' _ := complexCone_ext f (map_star (form X).ι _) fun _ => map_star (form Y).ι _

private theorem coneIncl_norm (p : R) : ‖coneIncl f p‖=‖p‖ := by
  change max ‖(form X).ι p.val.1‖ ‖(coneIncl f p).val.2‖=max ‖p.val.1‖ ‖p.val.2‖
  rw [(form X).norm_ι,norm_path (p:=(coneIncl f p).val.2) (q:=p.val.2) (fun t => (form Y).norm_ι (p.val.2 t))]

private def conePartFun (U : (obj X).alg.carrier →L[ℝ] X.alg.carrier)
    (V : (obj Y).alg.carrier →L[ℝ] Y.alg.carrier)
    (h : ∀ x, V ((complexHom f).toHom x)=f.toHom (U x)) (p : C) : R := by
  let y : ContinuousMap I Y.alg.carrier := along V.toLinearMap.toAddMonoidHom V.continuous p.val.2
  refine ⟨(U p.val.1,y),?_,?_⟩
  · change V (p.val.2 0)=0
    rw [p.property.1,map_zero]
  · change V (p.val.2 1)=f.toHom (U p.val.1)
    exact (congrArg V p.property.2).trans (h p.val.1)

private def conePart (U : (obj X).alg.carrier →L[ℝ] X.alg.carrier)
    (V : (obj Y).alg.carrier →L[ℝ] Y.alg.carrier)
    (h : ∀ x, V ((complexHom f).toHom x)=f.toHom (U x)) : C →L[ℝ] R :=
  LinearMap.mkContinuous
    { toFun := conePartFun f U V h
      map_add' _ _ := realCone_ext f (map_add U _ _) fun _ => map_add V _ _
      map_smul' _ _ := realCone_ext f (map_smul U _ _) fun _ => map_smul V _ _ }
    (max ‖U‖ ‖V‖) (fun p => by
      change max ‖U p.val.1‖ ‖(conePartFun f U V h p).val.2‖ ≤ max ‖U‖ ‖V‖ * ‖p‖
      apply max_le
      · refine (U.le_opNorm _).trans (mul_le_mul (le_max_left _ _) ?_ (norm_nonneg _) ?_)
        · exact le_max_left _ _
        · exact (norm_nonneg U).trans (le_max_left _ _)
      · apply (ContinuousMap.norm_le _ (mul_nonneg ((norm_nonneg V).trans (le_max_right _ _)) (norm_nonneg _))).2
        intro t
        change ‖V (p.val.2 t)‖ ≤ _
        exact (V.le_opNorm _).trans (mul_le_mul (le_max_right _ _)
          ((p.val.2.norm_coe_le_norm t).trans (le_max_right _ _)) (norm_nonneg _)
          ((norm_nonneg V).trans (le_max_right _ _))))

private def coneRe : C →L[ℝ] R := conePart f (form X).re (form Y).re (complexHom_re f)
private def coneIm : C →L[ℝ] R := conePart f (form X).im (form Y).im (complexHom_im f)

def coneRealForm : RealForm R C where
  ι := coneIncl f
  norm_ι := coneIncl_norm f
  re := coneRe f
  im := coneIm f
  re_ι _ := realCone_ext f ((form X).re_ι _) fun _ => (form Y).re_ι _
  im_ι _ := realCone_ext f ((form X).im_ι _) fun _ => (form Y).im_ι _
  re_I _ := realCone_ext f ((form X).re_I _) fun _ => (form Y).re_I _
  im_I _ := realCone_ext f ((form X).im_I _) fun _ => (form Y).im_I _
  decompose _ := complexCone_ext f ((form X).decompose _) fun _ => (form Y).decompose _
  norm_conj p := by
    change max ‖(form X).ι ((form X).re p.val.1) + Complex.I • (form X).ι (-(form X).im p.val.1)‖
      ‖(coneIncl f (coneRe f p)+ Complex.I • coneIncl f (-coneIm f p)).val.2‖=max ‖p.val.1‖ ‖p.val.2‖
    rw [(form X).norm_conj,norm_path (p:=(coneIncl f (coneRe f p)+ Complex.I • coneIncl f (-coneIm f p)).val.2)
      (q:=p.val.2) (fun t => (form Y).norm_conj (p.val.2 t))]

theorem coneRealForm_compat :
    IsCompat (asData (coneRealForm f)) (KKCone.obj f).alg.action (KKCone.obj (complexHom f)).alg.action :=
  fun g p => complexCone_ext f (compat X g p.val.1) (fun t => compat Y g (p.val.2 t))

end Bost.KK.Complexify
