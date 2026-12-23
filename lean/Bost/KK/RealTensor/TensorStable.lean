module

public import Bost.KK.RealTensor.StableFinal
public import Bost.Criterion.Universal

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.RealTensor

open Analytic Statement Criterion Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

theorem stabilizationCorner_mul_star (V : GHilbertSpace ℝ PUnit.{1})
    (X : StarObj.{u} ℝ PUnit.{1}) (hV : ∀ g, V.U g V.unit = V.unit)
    (a b : (X : Obj.{u} ℝ PUnit.{1}).alg.carrier) :
    (stabilizationCorner V X hV).toHom (a * star b) =
      tensorRank V (X : Obj.{u} ℝ PUnit.{1}) V.unit V.unit a b := by
  have : Fact (IsCStar ℝ (X : Obj.{u} ℝ PUnit.{1}).alg.carrier) :=
    ⟨(X : Obj.{u} ℝ PUnit.{1}).admissible.2.1⟩
  let D := stabilizationData V (X : Obj.{u} ℝ PUnit.{1}) hV
  refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun x => ?_))
  change D.create (a * star b * D.annihilate x) =
    D.E.hilbert.rankOne (D.create a) (D.create b) x
  rw [D.E.hilbert.rankOne_apply, D.adjoint, D.create_right, mul_assoc]

theorem functor_stable : Criterion.Stable (functor A) := by
  refine ⟨fun V X hV => ?_, fun V W X f hf => ?_⟩
  · exact functor_moritaStable A (X : Obj.{u} ℝ PUnit.{1})
      (stabilizationData V (X : Obj.{u} ℝ PUnit.{1}) hV)
  · obtain ⟨i, hiU, hi⟩ := hf
    have hV (g : PUnit.{1}) : V.U g V.unit = V.unit := by
      rw [Subsingleton.elim g 1, map_one]
      rfl
    let W' : GHilbertSpace ℝ PUnit.{1} :=
      { H := W.H
        U := W.U
        isUnitary := W.isUnitary
        continuous := W.continuous
        unit := i V.unit
        norm_unit := (i.norm_map _).trans V.norm_unit }
    have hW (g : PUnit.{1}) : W'.U g W'.unit = W'.unit :=
      (hiU g V.unit).symm.trans (congrArg i (hV g))
    let X' : StarObj.{u} ℝ PUnit.{1} := X
    let f' : stabilization V X' ⟶ stabilization W' X' := f
    let cV : X' ⟶ stabilization V X' := stabilizationCorner V X' hV
    let cW : X' ⟶ stabilization W' X' := stabilizationCorner W' X' hW
    have h : cV ≫ f' = cW := by
      refine EquivHom.ext fun b => ?_
      change f.toHom ((stabilizationCorner V X' hV).toHom b) =
        (stabilizationCorner W' X' hW).toHom b
      let F : X.alg.carrier →L[ℝ] (stabilization W' X' : Obj.{u} ℝ PUnit.{1}).alg.carrier :=
        LinearMap.mkContinuous
          { toFun := fun b => f.toHom ((stabilizationCorner V X' hV).toHom b)
            map_add' := fun x y => by
              rw [show (stabilizationCorner V X' hV).toHom (x + y) =
                (stabilizationCorner V X' hV).toHom x + (stabilizationCorner V X' hV).toHom y from
                  map_add (stabilizationCorner V X' hV).toHom x y]
              exact map_add f.toHom _ _
            map_smul' := fun r x => by
              rw [show (stabilizationCorner V X' hV).toHom (r • x) =
                r • (stabilizationCorner V X' hV).toHom x from
                  map_smul (stabilizationCorner V X' hV).toHom r x]
              exact map_smul f.toHom _ _ }
          1 fun x => by
            rw [one_mul]
            exact (f.norm_le _).trans ((stabilizationCorner V X' hV).norm_le x)
      let H : X.alg.carrier →L[ℝ] (stabilization W' X' : Obj.{u} ℝ PUnit.{1}).alg.carrier :=
        LinearMap.mkContinuous
          { toFun := fun b => (stabilizationCorner W' X' hW).toHom b
            map_add' := fun x y => map_add (stabilizationCorner W' X' hW).toHom x y
            map_smul' := fun r x => map_smul (stabilizationCorner W' X' hW).toHom r x }
          1 fun x => by
            rw [one_mul]
            exact (stabilizationCorner W' X' hW).norm_le x
      change F b = H b
      have hspan : Submodule.span ℝ (Set.range fun p : X.alg.carrier × X.alg.carrier =>
          p.1 * star p.2) ≤ (F - H).toLinearMap.ker := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨a, c⟩, rfl⟩
        refine sub_eq_zero.2 ?_
        change f.toHom ((stabilizationCorner V X' hV).toHom (a * star c)) =
          (stabilizationCorner W' X' hW).toHom (a * star c)
        rw [stabilizationCorner_mul_star, stabilizationCorner_mul_star]
        exact hi V.unit V.unit a c
      exact sub_eq_zero.1 (closure_minimal (s := (Submodule.span ℝ (Set.range fun p :
          X.alg.carrier × X.alg.carrier => p.1 * star p.2) : Set X.alg.carrier)) hspan
        (F - H).isClosed_ker (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b))
    have h₁ : IsIso ((functor A).map cV) :=
      functor_moritaStable A X (stabilizationData V X hV)
    have h₂ : IsIso ((functor A).map cW) :=
      functor_moritaStable A X (stabilizationData W' X hW)
    have h₃ : (functor A).map cV ≫ (functor A).map f' = (functor A).map cW :=
      ((functor A).map_comp cV f').symm.trans (congrArg (functor A).map h)
    exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ h₁ h₂ h₃

end Bost.KK.RealTensor
