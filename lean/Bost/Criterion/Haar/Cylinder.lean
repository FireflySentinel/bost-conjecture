module

public import Bost.Criterion.Haar.Linear
public import Bost.MeyerNest.KKCone.Links

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open MeyerNest.KKCone unitInterval

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y)

abbrev cylinderObj := pb (EquivHom.id Y) f

def includeCone : EquivHom (obj f) (cylinderObj f) :=
  intoPb (EquivHom.id Y) f (EquivHom.zero _ _) (proj f) (eval f) (eval_continuous f)
    (eval_zero f) (eval_one f)

def sectionObj : EquivHom X (cylinderObj f) :=
  intoPb (EquivHom.id Y) f f (EquivHom.id X) (fun _ => f) (fun _ => continuous_const)
    (fun _ => rfl) (fun _ => rfl)

abbrev quotient := fst (EquivHom.id Y) f

abbrev project := snd (EquivHom.id Y) f

theorem includeCone_injective : Function.Injective (includeCone f).toHom := by
  intro a b h
  apply ext_obj f
  · exact congrArg (project f).toHom h
  · intro t
    exact congrArg (along (EquivHom.id Y) f t).toHom h

theorem quotient_kernel (w : (cylinderObj f).alg.carrier) :
    (quotient f).toHom w = 0 ↔ ∃ x, (includeCone f).toHom x = w := by
  constructor
  · intro hw
    let x : (obj f).alg.carrier :=
      ⟨(w.val.2.2,w.val.2.1),(along_zero (EquivHom.id Y) f w).trans hw,w.property.2⟩
    exact ⟨x,Subtype.ext (Prod.ext hw.symm rfl)⟩
  · rintro ⟨x,rfl⟩
    rfl

def segment (y : Y.alg.carrier) : C(I,Y.alg.carrier) :=
  ⟨fun t => ((unitInterval.symm t : ℝ) : 𝕜) • y,
    (RCLike.continuous_ofReal.comp (continuous_subtype_val.comp continuous_symm)).smul continuous_const⟩

theorem segment_bound (y : Y.alg.carrier) : ‖segment (Y := Y) y‖ ≤ ‖y‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg y)).mpr
  intro t
  change ‖((unitInterval.symm t : ℝ) : 𝕜) • y‖ ≤ _
  rw [norm_smul,RCLike.norm_ofReal,abs_of_nonneg (unitInterval.symm t).2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (unitInterval.symm t).2.2

def linearSection : Y.alg.carrier →ₗ[𝕜] (cylinderObj f).alg.carrier where
  toFun y := ⟨(y,segment (Y := Y) y,0),by simp [segment,EquivHom.id],by simp [segment]⟩
  map_add' a b := Subtype.ext (Prod.ext rfl (Prod.ext
    (ContinuousMap.ext fun t => smul_add _ a b) (zero_add _).symm))
  map_smul' c a := Subtype.ext (Prod.ext rfl (Prod.ext
    (ContinuousMap.ext fun t => smul_comm _ c a) (smul_zero _).symm))

def liftSection : Y.alg.carrier →L[𝕜] (cylinderObj f).alg.carrier :=
  (linearSection f).mkContinuous 1 fun y => by
    change ‖(y,segment (Y := Y) y,(0 : X.alg.carrier))‖ ≤ _
    rw [one_mul,Prod.norm_def,Prod.norm_def,norm_zero]
    exact max_le le_rfl (max_le (segment_bound _) (norm_nonneg _))

variable [IsTopologicalGroup G] [SecondCountableTopology G]

def image {X Y : Obj.{u} 𝕜 G} (F : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) (a : EquivHom X Y) :
    F.obj X ⟶ F.obj Y := F.map (X := X) (Y := Y) a

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem const_project (F : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) :
    image F (sectionObj f) ≫ image F (project f) = 𝟙 _ := by
  unfold image
  erw [← F.map_comp]
  exact F.map_id _

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem include_project (F : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) :
    image F (includeCone f) ≫ image F (project f) = image F (proj f) := by
  unfold image
  erw [← F.map_comp]
  rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem project_eq (F : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) (hF : HomotopyInvariant F) :
    image F (project f) ≫ image F f = image F (quotient f) := by
  let H : I → EquivHom (cylinderObj f) Y := along (EquivHom.id Y) f
  have hc : Continuous fun p : I × (cylinderObj f).alg.carrier => (H p.1).toHom p.2 :=
    continuous_eval.comp ((continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_snd))).prodMk continuous_fst)
  have h := hF (X := cylinderObj f) (Y := Y) (fun t => (H t).toHom) hc
    (fun t => (H t).equivariant)
  have h₀ : H 0 = quotient f := EquivHom.ext (along_zero (EquivHom.id Y) f)
  have h₁ : H 1 = (project f).comp f := EquivHom.ext (along_one (EquivHom.id Y) f)
  change image F (H 0) = image F (H 1) at h
  rw [h₀,h₁] at h
  unfold image
  erw [← F.map_comp]
  exact h.symm

omit [IsTopologicalGroup G] [SecondCountableTopology G] in
theorem exact_of_cylinder (F : StarObj.{u} 𝕜 G ⥤ AddCommGrpCat.{w})
    (hF : HomotopyInvariant F)
    (he : Exact (image F (includeCone f)) (image F (quotient f))) :
    Exact (image F (proj f)) (image F f) := by
  have h := he.retract (image F (project f)) (image F (sectionObj f)) (image F f)
    (const_project f F) (project_eq f F hF)
  rw [include_project] at h
  exact h

theorem cone_exact [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (j : ℤ) :
    Exact (image (functor μ j) (proj f)) (image (functor μ j) f) := by
  let F := functor.{u,v} (𝕜 := 𝕜) μ j
  have he := exact_linear μ (X := obj f) (Y := cylinderObj f) (Z := Y) (includeCone f)
    (quotient f) (includeCone_injective f) (quotient_kernel f) (liftSection f) (fun _ => rfl) j
  have h := exact_of_cylinder f F (homotopyInvariant μ j) he
  exact h

end Bost.Criterion.Haar
