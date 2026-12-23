module

public import Bost.Criterion.Simplicial.InducedBijectiveShift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
  MeasureTheory MeasureTheory.Measure
open scoped Classical ZeroAtInfty BoundedContinuousFunction

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction Criterion.Haar

universe u v

attribute [local instance] Top.group

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (H : Subgroup G) [hH : IsClosed (H : Set G)]

attribute [local instance] inducedBijectiveLocallyCompact inducedBijectiveSecondCountable
  inducedBijectiveVertices inducedBijectiveSpace inducedBijectiveModel inducedBijectiveSuspension inducedBijectiveSuspensionSubgroup

variable {V : Type} [MulAction G V] (E : Ambient G V) [TopologicalSpace V] [DiscreteTopology V]
  [Countable V] [ContinuousSMul G V]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  [hc : CompactSpace H]

variable [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsHaarMeasure μ]
  (B : Obj.{max u v} ℂ H)

omit [IsTopologicalGroup G] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem exists_complex_support [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
    [ContinuousSMul G V]
    (W : Total E (S := S)) : ∃ K : Complex G V, ∀ w ∈ W, support E w.2 ∈ K.faces := by
  obtain ⟨K,_,hK⟩ := exists_subcomplex E W
  refine ⟨K,fun w hw => ?_⟩
  obtain ⟨_,t,ht,ho,_⟩ := hK ⟨w,hw⟩
  refine K.down t ht _ (fun v hv => ?_) (support_nonempty E w.2)
  by_contra h
  exact (mem_support E w.2 v).mp hv (ho v h)

theorem inducedTop_prod_injective
    (htotal : ∀ K : Complex G V,
      Function.Injective (levelMap.{u,v} H E μ (S := S) (Φ := (faceType K).restrict H) (Ψ := faceType K)
        (fun _ => Iff.rfl) (coefficient B 0))) :
    Function.Injective (inducedTop.{u,v} H μ B (S := S × E.Space)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x => ?_
  refine Top.induction
    (P := fun y => inducedTop.{u,v} H μ B (S := S × E.Space) y = 0 → y = 0) ?_ x
  intro X x₀ hx
  obtain ⟨Z₀,h₀⟩ := exists_orbitStage (G := G) H X
  rw [inducedTop_stage.{u,v} H μ B X Z₀ h₀] at hx
  obtain ⟨Z,k,hk⟩ := exists_le_of_stage_eq_zero Z₀ _ hx
  obtain ⟨K,hK⟩ := exists_complex_support E Z
  have h (g : G) (y : X) : g • (y : S × E.Space) ∈ Z := k (h₀ g y)
  have hXZ : ∀ w ∈ X, support E w.2 ∈ K.faces := fun w hw => by
    have m := h 1 ⟨w,hw⟩
    rw [one_smul] at m
    exact hK w m
  have hz : ofHom (inducedPull H X Z h) ≫ (ClosedInduction.indFunctor H μ).map x₀ = 0 := by
    rw [← inducedPull_restrict H X Z₀ h₀ Z k h,ofHom_comp]
    exact (Category.assoc _ _ _).trans hk
  let Φ := (faceType K).restrict H
  have h₂ : X ≤ skeletonPart (E.restrict H) Φ K.down X := fun w hw => ⟨hw,hXZ w hw⟩
  have h₃ : Z ≤ skeletonPart E (faceType K) K.down Z := fun w hw => ⟨hw,hK w hw⟩
  let e : EquivHom (obj (E.restrict H) X Φ) (spaceObj (G := H) ℂ X) :=
    (fromSkeletonPart (E.restrict H) Φ K.down X).comp (Criterion.Haar.restrict (𝕜 := ℂ) h₂)
  let y : obj (E.restrict H) X Φ ⟶ B := ofHom e ≫ x₀
  let w : (system (E.restrict H) (S := S) Φ).obj X ⟶ coefficient B 0 :=
    stab.map y ≫ (shiftFunctorZero (Stabilized (G := H)) ℤ).inv.app (stab.obj B)
  let cl : (system (E.restrict H) (S := S) Φ).Colim (coefficient B 0) :=
    AddCommGroup.DirectLimit.of
      (fun l => ((system (E.restrict H) (S := S) Φ).obj l ⟶ coefficient B 0))
      ((system (E.restrict H) Φ).precompose (coefficient B 0)) X w
  have hy : stab.preimage (w ≫ (shiftFunctorZero (Stabilized (G := H)) ℤ).hom.app
      (stab.obj B)) = y := by
    apply stab.map_injective
    rw [stab.map_preimage]
    refine (Category.assoc _ _ _).trans ?_
    rw [Iso.inv_hom_id_app]
    exact Category.comp_id _
  have hx' : cellToTop (E.restrict H) B Φ K.down cl = Top.stage X B x₀ := by
    refine (cellToTop_of (E.restrict H) B Φ K.down X w).trans ?_
    change Top.stage (skeletonPart (E.restrict H) Φ K.down X) B
      (ofHom (toSkeletonPart (E.restrict H) Φ K.down X) ≫ stab.preimage
        (w ≫ (shiftFunctorZero (Stabilized (G := H)) ℤ).hom.app (stab.obj B))) = _
    have m : (toSkeletonPart (E.restrict H) Φ K.down X).comp e =
        Criterion.Haar.restrict (𝕜 := ℂ) h₂ :=
      EquivHom.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl
    rw [hy]
    refine (congrArg (Top.stage (skeletonPart (E.restrict H) Φ K.down X) B)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x₀)
        ((ofHom_comp _ _).symm.trans (congrArg ofHom m))))).trans ?_
    exact (Top.step h₂ x₀).symm
  have h' : ∀ (g : G), ∀ p ∈ stageSet E H X, g • p ∈ Z := fun g p hp => h g ⟨p,hp⟩
  have hlevel : levelHom.{u,v} H E μ (Φ := Φ) (Ψ := faceType K) (fun _ => Iff.rfl) (coefficient B 0)
      X Z h' w = 0 := by
    let α : EquivHom (obj E Z (faceType K)) (spaceObj (G := G) ℂ Z) :=
      (fromSkeletonPart E (faceType K) K.down Z).comp (Criterion.Haar.restrict (𝕜 := ℂ) h₃)
    have l : (piecePull E H Φ (faceType K) (fun _ => Iff.rfl) X Z h').comp
          (ClosedInduction.indHom H e) = α.comp (inducedPull H X Z h) :=
      EquivHom.ext fun _ => Subtype.ext (BoundedContinuousFunction.ext fun _ =>
        ZeroAtInftyContinuousMap.ext fun _ => rfl)
    have m : ofHom (piecePull E H Φ (faceType K) (fun _ => Iff.rfl) X Z h') ≫
        (ClosedInduction.indFunctor H μ).map y = 0 := by
      have d : (ClosedInduction.indFunctor H μ).map y =
          ofHom (ClosedInduction.indHom H e) ≫ (ClosedInduction.indFunctor H μ).map x₀ :=
        ((ClosedInduction.indFunctor H μ).map_comp _ _).trans
          (congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x₀)
            (ClosedInduction.indFunctor_ofHom H μ e))
      refine (congrArg (_ ≫ ·) d).trans ((Category.assoc _ _ _).symm.trans ?_)
      refine (congrArg (· ≫ (ClosedInduction.indFunctor H μ).map x₀)
        ((ofHom_comp _ _).symm.trans ((congrArg ofHom l).trans (ofHom_comp _ _)))).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (ofHom α ≫ ·) hz).trans comp_zero)
    have n : (indStab.{u,v} H μ).map w =
        stab.map ((ClosedInduction.indFunctor H μ).map y) ≫
          (shiftFunctorZero (Stabilized (G := G)) ℤ).inv.app (stab.obj (B.ind.{u,v} H)) :=
      ((indStab.{u,v} H μ).map_comp _ _).trans
        ((congrArg (· ≫ _) (indStab_stab H μ y)).trans
          (congrArg (_ ≫ ·) (indStab_shiftFunctorZero_inv H μ B)))
    change stab.map (ofHom (piecePull E H Φ (faceType K) (fun _ => Iff.rfl) X Z h')) ≫
      (indStab.{u,v} H μ).map w = 0
    refine (congrArg (_ ≫ ·) n).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) ((stab.map_comp _ _).symm.trans
      ((congrArg stab.map m).trans (stab.map_zero _ _)))).trans zero_comp
  have hθ : levelMap.{u,v} H E μ (S := S) (Φ := Φ) (Ψ := faceType K) (fun _ => Iff.rfl)
      (coefficient B 0) cl = 0 := by
    refine (AddCommGroup.DirectLimit.lift_of _ _ _ _ _).trans ?_
    refine (levelStage_eq.{u,v} H E μ (Φ := Φ) (Ψ := faceType K) (fun _ => Iff.rfl) (coefficient B 0)
      X Z h' w).trans ?_
    rw [hlevel]
    exact map_zero _
  have hcl : cl = 0 := htotal K (hθ.trans (map_zero _).symm)
  exact hx'.symm.trans ((congrArg _ hcl).trans (map_zero _))

end Bost.Simplicial
