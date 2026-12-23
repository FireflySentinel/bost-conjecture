module

public import Bost.Criterion.Haar.ModelChange
public import Bost.Criterion.Haar.StageCutoff

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

open Set
open scoped Pointwise ZeroAtInfty

variable {T : Type u} [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MulAction G T] [ContinuousSMul G T]
    {R : Type u} [TopologicalSpace R] [T2Space R] [LocallyCompactSpace R]
    [SecondCountableTopology R] [MulAction G R] [ContinuousSMul G R]
    {Y : CocompactSubspace G S} {Z : CocompactSubspace G T}
    {W : CocompactSubspace G R}

variable [ProperSMul G S] [ProperSMul G T]

open TopSide MeasureTheory MeasureTheory.Measure TopK LocallyCompact.HaarCrossedProduct
open scoped Classical

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

theorem assemble_changeModel (hT : IsEGModel G T) (x : space S A) :
    (family μ T).assemble A (changeModel S hT A x) = (family μ S).assemble A x := by
  refine Top.induction (P := fun z =>
    (family μ T).assemble A (changeModel S hT A z) = (family μ S).assemble A z) ?_ x
  intro Y y
  obtain ⟨Z,⟨f⟩⟩ := StageMap.exists_map Y hT
  rw [changeModel_map hT f, Family.assemble_stage, Family.assemble_stage,Functor.map_comp]
  exact congrArg ((lift μ 0).map y) f.pullPoint

theorem assemble_bijective_iff (hS : IsEGModel G S) (hT : IsEGModel G T) (A : Obj.{u} 𝕜 G) :
    Function.Bijective ((family μ S).assemble A) ↔
    Function.Bijective ((family μ T).assemble A) := by
  have he : ⇑((family μ S).assemble A) =
      ⇑((family μ T).assemble A) ∘ ⇑(modelEquiv hS hT A) :=
    funext fun x => (assemble_changeModel hT x).symm
  rw [he]
  exact Function.Bijective.of_comp_iff _ (modelEquiv hS hT A).bijective

omit [ProperSMul G S] [MeasurableSpace G] [BorelSpace G] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem terminal_bijective (Y : CocompactSubspace G S) (hY : ∀ W, W ≤ Y) (A : Obj.{u} 𝕜 G) :
    Function.Bijective (stage Y A) := by
  let φ (W : CocompactSubspace G S) : (spaceObj 𝕜 W ⟶ A) →+ (spaceObj 𝕜 Y ⟶ A) :=
    AddMonoidHom.mk' (fun x => ofHom (restrict (hY W)) ≫ x) (fun _ _ => by rw [Preadditive.comp_add])
  have hp : ∀ {W W'} (h : W ≤ W') (x : spaceObj 𝕜 W ⟶ A),
      φ W' (ofHom (restrict h) ≫ x) = φ W x := by
    intro W W' h x
    change ofHom (restrict (hY W')) ≫ ofHom (restrict h) ≫ x = ofHom (restrict (hY W)) ≫ x
    rw [← Category.assoc,← ofHom_comp]
    rfl
  constructor
  · have hi : Function.LeftInverse (fromStages φ hp) (stage Y A) := by
      intro x
      change 𝟙 (spaceObj 𝕜 Y) ≫ x = x
      exact Category.id_comp x
    exact hi.injective
  · intro x
    refine Top.induction (P := fun t => ∃ y, stage Y A y = t) ?_ x
    exact fun W y => ⟨_,(step (hY W) y).symm⟩

omit [ProperSMul G S] [MeasurableSpace G] [BorelSpace G] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem terminal_assembly_iff {F : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{max u v}} [F.Additive] (e : Family S F)
    (Y : CocompactSubspace G S) (hY : ∀ W, W ≤ Y) (A : Obj.{u} 𝕜 G) :
    Function.Bijective (e.assemble A) ↔
      Function.Bijective (fun x : spaceObj 𝕜 Y ⟶ A => F.map x (e.point Y)) := by
  have he : (fun x : spaceObj 𝕜 Y ⟶ A => F.map x (e.point Y)) =
      ⇑(e.assemble A) ∘ ⇑(stage Y A) := funext fun x => (e.assemble_stage x).symm
  rw [he]
  exact (Function.Bijective.of_comp_iff _ (terminal_bijective Y hY A)).symm

end Bost.Criterion.Haar.Top
