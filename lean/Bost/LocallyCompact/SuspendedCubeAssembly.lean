module

public import Bost.LocallyCompact.SuspendedCube

@[expose] public section

noncomputable section
open scoped ZeroAtInfty Matrix.Norms.Operator
open Set Topology WithLp Bost.TopK Bost.Spec Bost.Analytic

namespace Bost.LocallyCompact.CellBoundary

variable {𝕜 : Type} {A X : Type*} [RCLike 𝕜] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [Nonempty X]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {U : Set X} (hU : IsOpen U) {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "R" => BanachUnitization 𝕜 (C₀(U,A))
local notation "D" => BanachUnitization 𝕜 A

private theorem reference_ideal_snd (i j : ι ⊕ ι) :
    (ofLp ((reference D ι).val i j)).snd = 0 := by
  have hr : onProj (scalarSection 𝕜 (I := A)) (reference 𝕜 ι) = reference D ι := onProj_ref _
  exact (congrArg (fun q : Proj D ι => (ofLp (q.val i j)).snd) hr).symm

def projectionEntry (p : C(X,Proj D ι)) (i j : ι ⊕ ι) : C(X,A) :=
  ⟨fun x => (ofLp ((p x).val i j)).snd,
    ((unitCoords (𝕜 := 𝕜) A).continuous.snd).comp (p.continuous.subtype_val.matrix_elem i j)⟩

omit [T2Space X] [CompactSpace X] [Nonempty X] in
theorem projectionEntry_offInterior (p : C(X,Proj D ι)) (hB : ∀ x ∉ U, p x = reference D ι)
    (i j : ι ⊕ ι) (x : X) (hx : x ∉ U) : projectionEntry p i j x = 0 := by
  change (ofLp ((p x).val i j)).snd = 0
  rw [hB x hx]
  exact reference_ideal_snd i j

def assembleProjectionMatrix (p : C(X,Proj D ι)) (hB : ∀ x ∉ U, p x = reference D ι) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fun i j => unitizedSection ((reference 𝕜 ι).val i j)
    (projectionEntry p i j) (projectionEntry_offInterior p hB i j)

omit [Nonempty X] in
theorem evaluate_assembleProjectionMatrix (p : C(X,Proj D ι))
    (hP : ∀ x, onProj (scalarQuotient 𝕜 (I := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ U, p x = reference D ι) (x : X) :
    onMatrix (cellEvaluation hU x) (assembleProjectionMatrix p hB) = (p x).val := by
  apply Matrix.ext
  intro i j
  have hs : (ofLp ((p x).val i j)).fst = (reference 𝕜 ι).val i j :=
    congrArg (fun q : Proj 𝕜 ι => q.val i j) (hP x)
  change evaluateUnitizedInterior hU x (unitizedSection ((reference 𝕜 ι).val i j)
    (projectionEntry p i j) (projectionEntry_offInterior p hB i j)) = (p x).val i j
  rw [evaluateUnitizedInterior_unitizedSection]
  apply ofLp_injective 1
  exact Unitization.ext hs.symm rfl

include hU in
theorem assembleProjectionMatrix_idem (p : C(X,Proj D ι))
    (hP : ∀ x, onProj (scalarQuotient 𝕜 (I := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ U, p x = reference D ι) :
    assembleProjectionMatrix p hB * assembleProjectionMatrix p hB =
      assembleProjectionMatrix p hB := by
  apply Matrix.ext
  intro i j
  apply evaluateUnitizedInterior_injective (𝕜 := 𝕜) (A := A) hU
  funext x
  have he := evaluate_assembleProjectionMatrix hU p hP hB x
  have h : onMatrix (A := R) («D» := D) (cellEvaluation hU x)
      (assembleProjectionMatrix p hB * assembleProjectionMatrix p hB) =
      onMatrix (A := R) («D» := D) (cellEvaluation hU x) (assembleProjectionMatrix p hB) := by
    rw [map_mul, he]
    exact (p x).property
  exact congrFun (congrFun h i) j

def assembleProjection (p : C(X,Proj D ι))
    (hP : ∀ x, onProj (scalarQuotient 𝕜 (I := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ U, p x = reference D ι) : Proj R ι :=
  ⟨assembleProjectionMatrix p hB, assembleProjectionMatrix_idem hU p hP hB⟩

theorem evalProj_assembleProjection (p : C(X,Proj D ι))
    (hP : ∀ x, onProj (scalarQuotient 𝕜 (I := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ U, p x = reference D ι) (x : X) :
    onProj (A := R) («D» := D) (cellEvaluation hU x) (assembleProjection hU p hP hB) = p x := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  have hs : (ofLp ((p x).val i j)).fst = (reference 𝕜 ι).val i j :=
    congrArg (fun q : Proj 𝕜 ι => q.val i j) (hP x)
  change evaluateUnitizedInterior hU x (unitizedSection ((reference 𝕜 ι).val i j)
    (projectionEntry p i j) (projectionEntry_offInterior p hB i j)) = (p x).val i j
  rw [evaluateUnitizedInterior_unitizedSection]
  apply ofLp_injective 1
  exact Unitization.ext hs.symm rfl

omit [CompactSpace X] in
theorem evalProj_injective : Function.Injective
    (fun q : Proj R ι => fun x => onProj (cellEvaluation hU x) q) := by
  intro q r h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply evaluateUnitizedInterior_injective (𝕜 := 𝕜) (A := A) hU
  funext x
  exact congrArg (fun v : Proj D ι => v.val i j) (congrFun h x)

theorem assembleProjection_normalized (p : C(X,Proj D ι))
    (hP : ∀ x, onProj (scalarQuotient 𝕜 (I := A)) (p x) = reference 𝕜 ι)
    (hB : ∀ x ∉ U, p x = reference D ι) :
    onProj (scalarQuotient 𝕜 (I := C₀(U,A))) (assembleProjection hU p hP hB) = reference 𝕜 ι := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  rfl

theorem assembleProjection_reference :
    assembleProjection hU (ContinuousMap.const X (reference D ι))
      (fun _ => onProj_ref _) (fun _ _ => rfl) = reference R ι := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  apply evaluateUnitizedInterior_injective (𝕜 := 𝕜) (A := A) hU
  funext x
  have he := evaluate_assembleProjectionMatrix hU (ContinuousMap.const X (reference D ι))
    (fun _ => onProj_ref _) (fun _ _ => rfl) x
  have hr := onBase (ι := ι) (A := R) («D» := D) (cellEvaluation hU x)
  exact congrFun (congrFun (he.trans hr.symm) i) j

theorem continuous_assembleProjection {Z : Type*} [TopologicalSpace Z] (F : Z → C(X,Proj D ι))
    (hF : Continuous F)
    (hScalar : ∀ z x, onProj (scalarQuotient 𝕜 (I := A)) (F z x) = reference 𝕜 ι)
    (hBoundary : ∀ z x, x ∉ U → F z x = reference D ι) :
    Continuous (fun z => assembleProjection hU (F z) (hScalar z) (hBoundary z)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  let e : C(Proj D ι,A) := ⟨fun q => (ofLp (q.val i j)).snd,
    (unitCoords (𝕜 := 𝕜) A).continuous.snd.comp (continuous_subtype_val.matrix_elem i j)⟩
  have he : Continuous (fun z => projectionEntry (F z) i j) :=
    (ContinuousMap.continuous_postcomp e).comp hF
  have hW : Continuous (fun z => (⟨projectionEntry (F z) i j,
    projectionEntry_offInterior (F z) (hBoundary z) i j⟩ : {f : C(X,A) // ∀ x ∉ U, f x = 0})) :=
    he.subtype_mk _
  exact (continuous_unitizedSection (𝕜 := 𝕜) (U := U)).comp (continuous_const.prodMk hW)

end Bost.LocallyCompact.CellBoundary
