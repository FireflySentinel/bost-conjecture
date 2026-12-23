module

public import Bost.KTheory.UncurryingZero

@[expose] public section

noncomputable section
open scoped Classical unitInterval ZeroAtInfty Topology
open Bost.Analytic Bost.Spec Bost.TopK Bost.Statement
open Bost.LocallyCompact Bost.LocallyCompact.CellBoundary
open Bost.Period (changeAxes)

namespace Bost.KTheory

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜]
  [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {P Q : Type*} [NonUnitalNormedRing P] [NormedSpace 𝕜 P]
  [IsScalarTower 𝕜 P P] [SMulCommClass 𝕜 P P]
  [NonUnitalNormedRing Q] [NormedSpace 𝕜 Q] [IsScalarTower 𝕜 Q Q] [SMulCommClass 𝕜 Q Q]
  {j : ℤ} (f : P →ₙₐ[𝕜] C₀(cubeInterior (Fin (degreeDim 𝕜 j)),Q)) (hf : Continuous f)

local notation "dim" => degreeDim 𝕜 j
local notation "U" => cubeInterior (Fin dim)
local notation "O" => isOpen_cubeInterior (Fin dim)
local notation "V" => BanachUnitization 𝕜 P
local notation "W" => BanachUnitization 𝕜 Q
local notation "F" => unitizedComparisonContinuous f hf

def EvaluationRelation {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (p : Cubes V κ (axis 𝕜 0 (a+1))) (q : Cubes W κ (axis 𝕜 j (a+1))) : Prop :=
  ∀ t s, (q (axisJoin 𝕜 j t (a+1) s)).val =
    (p s).val.map (unitizedComparison ((evaluateInterior (𝕜 := 𝕜) O t).comp f))

def RepresentsEvaluation {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    (k : NonUnitalK 𝕜 («I» := P) 0 →+ NonUnitalK 𝕜 («I» := Q) j)
    (p : Cubes V κ (axis 𝕜 0 (a+1))) (q : Cubes W κ (axis 𝕜 j (a+1))) : Prop :=
  ∀ x, classAt a p = x.val → (k x).val = classAt a q

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem evaluationRelation_normalized {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {p : Cubes V κ (axis 𝕜 0 (a+1))} {q : Cubes W κ (axis 𝕜 j (a+1))}
    (hj : 0 < dim) (h : EvaluationRelation f p q) :
    IsNormalized (scalarQuotient 𝕜 («I» := P)) p := by
  intro s
  let t : Fin dim → I := fun _ => 0
  let i : Fin dim := ⟨0,hj⟩
  let z := axisJoin 𝕜 j t (a+1) s
  have hz : z ∈ Cube.boundary (axis 𝕜 j (a+1)) :=
    ⟨uncurryingAxes 𝕜 j (a+1) (.inl i),
      Or.inl (congrFun (axisJoin_uncurryingAxes 𝕜 j (a+1) t s) (.inl i))⟩
  let g := (evaluateInterior (𝕜 := 𝕜) O t).comp f
  have hh : (reference W κ).val = (p s).val.map (unitizedComparison g) :=
    (congrArg (fun k : Proj W κ => k.val) (q.property z hz)).symm.trans (h t s)
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  exact (unitizedComparison_square g ((p s).val i k)).symm.trans
    ((congrArg (fun M : Matrix (κ ⊕ κ) (κ ⊕ κ) W => scalarQuotient 𝕜 («I» := Q) (M i k)) hh).symm.trans
      (congrArg (fun v : Proj 𝕜 κ => v.val i k) (onProj_ref (scalarQuotient 𝕜 («I» := Q)))))

omit [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem degreeEv_of_relation {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {p : Cubes V κ (axis 𝕜 0 (a+1))} {q : Cubes W κ (axis 𝕜 j (a+1))}
    (h : EvaluationRelation f p q)
    (hn : IsNormalized (scalarQuotient 𝕜 («I» := C₀(U,Q))) (onCubes F p)) :
    degreeEv j (onCubes F p) hn = q := by
  apply GenLoop.ext
  intro z
  obtain ⟨t,s,rfl⟩ := axisJoin_surjective 𝕜 j (a+1) z
  change ev dim (onCubes F p) hn (axisJoin 𝕜 j t (a+1) s ∘ uncurryingAxes 𝕜 j (a+1)) = _
  rw [axisJoin_uncurryingAxes,ev_apply]
  apply Subtype.ext
  apply Matrix.ext
  intro i k
  refine Eq.trans ?_ (congrArg (fun M => M i k) (h t s)).symm
  apply WithLp.ofLp_injective 1
  change WithLp.ofLp (unitizedComparison (evaluateInterior O t) (unitizedComparison f ((p s).val i k))) =
    WithLp.ofLp (unitizedComparison ((evaluateInterior O t).comp f) ((p s).val i k))
  simp only [unitizedComparison_apply]
  rfl

theorem evaluationKMap_apply_of_relation {a : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]
    {p : Cubes V κ (axis 𝕜 0 (a+1))} {q : Cubes W κ (axis 𝕜 j (a+1))}
    (h : EvaluationRelation f p q) : RepresentsEvaluation (evaluationKMap j f hf) p q := by
  intro x hx
  by_cases hj : j = 0
  · subst j
    let t : Fin (degreeDim 𝕜 0) → I := fun _ => 0
    let g := (evaluateInterior (𝕜 := 𝕜) (isOpen_cubeInterior (Fin (degreeDim 𝕜 0))) t).comp f
    have hg : Continuous g := (continuous_degreeZeroEval (A := Q) t).comp hf
    have hq : q = onCubes (unitizedComparisonContinuous g hg) p := by
      apply GenLoop.ext
      intro s
      exact Subtype.ext ((congrArg (fun z => (q z).val) (axisJoin_degree_zero t _ s)).symm.trans (h t s))
    have hk := evaluationKMap_zero t f hf g hg rfl
    rw [hk]
    exact (congrArg (TopK.map (unitizedComparisonContinuous g hg) 0) hx).symm.trans
      ((map_classAt _ a p).trans (congrArg (classAt a) hq.symm))
  · have hp := evaluationRelation_normalized f (degreeDim_pos hj) h
    have hn : IsNormalized (scalarQuotient 𝕜 («I» := C₀(U,Q))) (onCubes F p) := by
      intro z
      apply Subtype.ext
      apply Matrix.ext
      intro i k
      exact (unitizedComparison_square f ((p z).val i k)).trans
        (congrArg (fun w : Proj 𝕜 κ => w.val i k) (hp z))
    exact (evaluationKMap_apply j f hf p x hx hn).trans (congrArg (classAt a) (degreeEv_of_relation f hf h hn))

end Bost.KTheory
