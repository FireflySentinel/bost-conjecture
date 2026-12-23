module

public import Bost.Spec.Structure

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

def suspend (p : Loops 𝕜 G X ι N) : Loops 𝕜 G X (Next 𝕜 ι) (N ⊕ B 𝕜) := by
  refine ⟨⟨fun x => structureMap (p (fun i => x (.inl i))) (expand 1 (fun i => x (.inr i))),
    structure_cont (p.val.continuous.comp (continuous_pi fun i => continuous_apply _))
      (cont_expand continuous_const (continuous_pi fun i => continuous_apply _))⟩,?_⟩
  rintro x ⟨i,hi⟩
  change structureMap (p (fun i => x (.inl i))) (expand 1 (fun i => x (.inr i))) = _
  cases i with
  | inl i =>
    rw [show p (fun i => x (.inl i)) = origin _ _ _ _ from p.property _ ⟨i,hi⟩]
    exact structure_origin _
  | inr i => exact structure_outer _ (expand_boundary zero_le_one ⟨i,hi⟩)

def split (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (N : Type) :
    Euclid (N ⊕ B 𝕜) ≃ₜ Euclid N × BR 𝕜 :=
  Homeomorph.sumArrowHomeomorphProdArrow.trans ((Homeomorph.refl _).prodCongr (coord 𝕜))

theorem structure_encode (y : Idems 𝕜 G X ι) (v : Euclid (B 𝕜)) :
    structureMap y (expand 1 (encode v)) = structureMap y v := by
  rcases le_total ‖v‖ 1 with hv|hv
  · rw [expand_encode _ hv, one_smul]
  · rw [structure_outer _ hv,structure_outer _ (expand_boundary zero_le_one (encode_boundary hv))]

def oldPart (v : Euclid (N ⊕ B 𝕜)) : Euclid N := fun i => v (.inl i)
def newPart (v : Euclid (N ⊕ B 𝕜)) : Euclid (B 𝕜) := fun i => v (.inr i)
omit [Fintype N] in
@[fun_prop] theorem cont_old : Continuous (oldPart (N := N) (𝕜 := 𝕜)) :=
  continuous_pi fun _ => continuous_apply _
omit [Fintype N] in
@[fun_prop] theorem cont_new : Continuous (newPart (N := N) (𝕜 := 𝕜)) :=
  continuous_pi fun _ => continuous_apply _

omit [Fintype N] in
theorem suspend_encode (p : Loops 𝕜 G X ι N) (v : Euclid (N ⊕ B 𝕜)) :
    suspend p (encode v) = structureMap (p (encode (oldPart v))) (newPart v) :=
  structure_encode _ _

def suspFam (p : Loops 𝕜 G X ι N) :
    Fam 𝕜 G X (Euclid (N ⊕ B 𝕜)) (Next 𝕜 ι ⊕ Next 𝕜 ι) :=
  (normPair (fromLoop p).f.bott).comap (split 𝕜 N) (split 𝕜 N).isProperMap

theorem suspFam_p (p : Loops 𝕜 G X ι N) (v : Euclid (N ⊕ B 𝕜)) :
    (suspFam p).p v = tensor (p (encode (oldPart v))) (newPart v) := rfl

theorem suspFam_q (p : Loops 𝕜 G X ι N) (v : Euclid (N ⊕ B 𝕜)) :
    (suspFam p).q v = base (Next 𝕜 ι) _ := normPair_q (fromLoop p).f.bott (split 𝕜 N v)

theorem suspFam_lab (p : Loops 𝕜 G X ι N) (v : Euclid (N ⊕ B 𝕜)) (i : Next 𝕜 ι ⊕ Next 𝕜 ι) :
    (suspFam p).lab i v = (p (encode (oldPart v))).val.1 (rootIdx i) := by cases i <;> rfl

end Bost.Spec
