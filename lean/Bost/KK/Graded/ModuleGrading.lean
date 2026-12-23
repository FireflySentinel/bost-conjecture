module

public import Bost.KK.Graded.Correspondence
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public noncomputable section

open ContinuousLinearMap Filter TopologicalSpace
open scoped Topology

namespace Bost.Analytic

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
  {β : IsometricAction ℂ G B} (ι : CoefficientGrading β)
  (E : EquivariantHilbertModule β)

structure GradedModuleData where
  grading : E.hilbert.V →ₗᵢ[ℂ] E.hilbert.V
  grading_square (x : E.hilbert.V) : grading (grading x)=x
  grading_right (x : E.hilbert.V) (b : B) : grading (E.hilbert.right b x)=
    E.hilbert.right (ι.grade b) (grading x)
  grading_inner (x y : E.hilbert.V) : E.hilbert.inner (grading x) (grading y)=
    ι.grade (E.hilbert.inner x y)
  grading_equivariant (g : G) (x : E.hilbert.V) : grading (E.act g x)=E.act g (grading x)

namespace GradedKasparovCycle

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  {κ : CoefficientGrading α} {ι : CoefficientGrading β}

def moduleGrading (c : GradedKasparovCycle κ ι) : GradedModuleData ι c.E where
  grading := c.grading
  grading_square := c.grading_square
  grading_right := c.grading_right
  grading_inner := c.grading_inner
  grading_equivariant := c.grading_equivariant

end GradedKasparovCycle

namespace GradedModuleData

variable {ι E} (c : GradedModuleData ι E)

local notation "M" => E.hilbert
local notation "D" => E.hilbert.adjointable
local notation "J" => c.grading
local notation "L" => c.grading.toContinuousLinearMap

omit [TopologicalSpace G] in
theorem gradeConj_isAdjoint (S : D) :
    (M).IsAdjoint ((L).comp (S.val.comp (L))) ((L).comp ((star S).val.comp (L))) := by
    intro x y
    change (M).inner ((J) (S.val ((J) x))) y=(M).inner x ((J) ((star S).val ((J) y)))
    calc
      _ = (M).inner ((J) (S.val ((J) x))) ((J) ((J) y)) :=
        congrArg ((M).inner _) (c.grading_square y).symm
      _ = ι.grade ((M).inner (S.val ((J) x)) ((J) y)) := c.grading_inner _ _
      _ = ι.grade ((M).inner ((J) x) ((star S).val ((J) y))) :=
        congrArg ι.grade ((M).isAdjoint_star S _ _)
      _ = (M).inner ((J) ((J) x)) ((J) ((star S).val ((J) y))) := (c.grading_inner _ _).symm
      _ = _ := congrArg (fun z => (M).inner z _) (c.grading_square x)

def gradeConj (S : D) : D :=
  ⟨(L).comp (S.val.comp (L)),(L).comp ((star S).val.comp (L)),c.gradeConj_isAdjoint S⟩

omit [TopologicalSpace G] in
theorem gradeConj_apply (S : D) (x : (M).V) : (c.gradeConj S).val x=(J) (S.val ((J) x)) := rfl

omit [TopologicalSpace G] in
theorem gradeConj_square (S : D) : c.gradeConj (c.gradeConj S)=S := by
  apply Subtype.ext
  ext x
  rw [gradeConj_apply,gradeConj_apply,c.grading_square,c.grading_square]

def gradeConjHom : D →⋆ₐ[ℂ] D where
  toFun := c.gradeConj
  map_zero' := by apply Subtype.ext; ext x; rw [gradeConj_apply]; simp
  map_one' := by apply Subtype.ext; ext x; exact c.grading_square x
  map_add' S T := by
    apply Subtype.ext
    ext x
    change (J) (S.val ((J) x)+T.val ((J) x))=(J) (S.val ((J) x))+(J) (T.val ((J) x))
    exact map_add (J) _ _
  map_mul' S T := by
    apply Subtype.ext
    ext x
    change (J) (S.val (T.val ((J) x)))=(J) (S.val ((J) ((J) (T.val ((J) x)))))
    rw [c.grading_square]
  commutes' r := by
    apply Subtype.ext
    ext x
    change (J) (r • (J) x)=r • x
    rw [map_smul,c.grading_square]
  map_star' S := Subtype.ext (((M).isAdjoint_star (c.gradeConj S)).unique
    (c.gradeConj_isAdjoint S)).symm


omit [TopologicalSpace G] in
theorem gradeConj_rankOne (x y : (M).V) :
    c.gradeConj ((M).adjointableRankOne x y)=(M).adjointableRankOne ((J) x) ((J) y) := by
  apply Subtype.ext
  ext z
  change (J) ((M).right ((M).inner y ((J) z)) x)=(M).right ((M).inner ((J) y) z) ((J) x)
  rw [c.grading_right,← c.grading_inner,c.grading_square]

omit [TopologicalSpace G] in
theorem gradeConj_mem_compact (S : D) (hS : S.val ∈ (M).compactOperators) :
    (c.gradeConj S).val ∈ (M).compactOperators := by
  let f : ((M).V →L[ℂ] (M).V) →L[ℂ] ((M).V →L[ℂ] (M).V) :=
    (ContinuousLinearMap.mul ℂ _ (L)).comp ((ContinuousLinearMap.mul ℂ _).flip (L))
  have h (x y : (M).V) : f ((M).rankOne x y) ∈ (M).compactOperators := by
    change (c.gradeConj ((M).adjointableRankOne x y)).val ∈ (M).compactOperators
    rw [c.gradeConj_rankOne]
    exact (M).rankOne_mem_compact _ _
  exact (M).mapsTo_compact (M) f h hS

def evenVector (x : (M).V) : (M).V := (1/2 : ℂ) • (x+(J) x)

def oddVector (x : (M).V) : (M).V := (1/2 : ℂ) • (x-(J) x)

omit [TopologicalSpace G] in
theorem evenVector_grade (x : (M).V) : (J) (c.evenVector x)=c.evenVector x := by
  unfold evenVector
  rw [map_smul,map_add,c.grading_square,add_comm]

omit [TopologicalSpace G] in
theorem oddVector_grade (x : (M).V) : (J) (c.oddVector x)=-c.oddVector x := by
  unfold oddVector
  rw [map_smul,map_sub,c.grading_square,← smul_neg,neg_sub]

omit [TopologicalSpace G] in
theorem evenVector_add_oddVector (x : (M).V) : c.evenVector x+c.oddVector x=x := by
  unfold evenVector oddVector
  rw [← smul_add,show x+(J) x+(x-(J) x)=x+x by abel,smul_add,← add_smul]
  norm_num

omit [TopologicalSpace G] in
theorem rankOne_even_odd (x : (M).V) :
    (M).adjointableRankOne (c.evenVector x) (c.evenVector x)+
      (M).adjointableRankOne (c.oddVector x) (c.oddVector x)=
      (1/2 : ℂ) • ((M).adjointableRankOne x x + (M).adjointableRankOne ((J) x) ((J) x)) := by
  apply Subtype.ext
  ext z
  change (M).right ((M).inner (c.evenVector x) z) (c.evenVector x)+
    (M).right ((M).inner (c.oddVector x) z) (c.oddVector x) =
    (1/2:ℂ) • ((M).right ((M).inner x z) x+(M).right ((M).inner ((J) x) z) ((J) x))
  unfold evenVector oddVector
  rw [(M).inner_smul_left,(M).inner_smul_left,show star (1/2:ℂ)=1/2 by norm_num]
  rw [(M).inner_add_left,show (M).inner (x-(J) x) z=(M).inner x z-(M).inner ((J) x) z by
    rw [← (M).inner_star,(M).inner_sub_right,star_sub,(M).inner_star,(M).inner_star]]
  simp only [map_smul,map_add,map_sub,smul_apply,add_apply,
    sub_apply,smul_smul,smul_add,smul_sub]
  module

end GradedModuleData

end Bost.Analytic
