module

public import Bost.KK.Coproduct.Generation
public import Bost.KK.Coproduct.Projection
public import Bost.KK.Coproduct.Action
public import Bost.KK.Homomorphism
public import Bost.KK.RealCStar.Adjointable
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Data.Matrix.Basic

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped Classical BigOperators

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]

local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := B)

local instance scalarSelfStar : StarRing (M).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable M

local instance scalarSelfStarModule : StarModule 𝕜 (M).adjointable :=
  HilbertModule.instStarModuleSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable_bost M

def selfAdj (b : B) : (M).adjointable :=
  ⟨selfLeft b,selfLeft (star b),selfLeft_isAdjoint b⟩

def selfAdjHom : B →⋆ₙₐ[𝕜] (M).adjointable where
  toFun := selfAdj B
  map_zero' := Subtype.ext (map_zero selfLeft)
  map_add' a b := Subtype.ext (map_add selfLeft a b)
  map_mul' a b := Subtype.ext (map_mul selfLeft a b)
  map_smul' r a := Subtype.ext (map_smul selfLeft r a)
  map_star' a := Subtype.ext (((M).isAdjoint_star (selfAdj B a)).unique (selfLeft_isAdjoint a)).symm

def unitizedAdj : Unitization 𝕜 B →⋆ₐ[𝕜] (M).adjointable :=
  Unitization.starLift (selfAdjHom B)

omit [Fact (IsCStar 𝕜 B)] in
theorem unitizedAdj_apply (a : Unitization 𝕜 B) (x : B) :
    (unitizedAdj B a).val x = a.fst • x + a.snd*x := rfl

variable (ι : Type) [Fintype ι]

abbrev copies := fun _ : ι => M

abbrev freeModule := Coproduct.moduleSum (copies (𝕜 := 𝕜) B ι)

local notation "E" => copies (𝕜 := 𝕜) B ι
local notation "H" => freeModule (𝕜 := 𝕜) B ι

def matrixEntryCLM (i j : ι) (a : Unitization 𝕜 B) : (H).V →L[𝕜] (H).V :=
  (Coproduct.inj E i).comp ((unitizedAdj B a).val.comp (Coproduct.proj E j))

omit [Fintype ι] in
theorem matrixEntry_adjoint (i j : ι) (a : Unitization 𝕜 B) :
    (H).IsAdjoint (matrixEntryCLM B ι i j a) (matrixEntryCLM B ι j i (star a)) := by
  intro x y
  change (H).inner (Coproduct.inj E i ((unitizedAdj B a).val (Coproduct.proj E j x))) y =
    (H).inner x (Coproduct.inj E j ((unitizedAdj B (star a)).val (Coproduct.proj E i y)))
  rw [Coproduct.inner_inj]
  have h' (z : B) : (H).inner x (Coproduct.inj E j z) = (M).inner (Coproduct.proj E j x) z := by
    rw [← (H).inner_star (Coproduct.inj E j z) x,Coproduct.inner_inj,(M).inner_star]
  rw [h',map_star]
  exact (M).isAdjoint_star (unitizedAdj B a) _ _

def matrixEntryAdj (i j : ι) (a : Unitization 𝕜 B) : (H).adjointable :=
  ⟨matrixEntryCLM B ι i j a,matrixEntryCLM B ι j i (star a),matrixEntry_adjoint B ι i j a⟩

omit [Fintype ι] in
theorem matrixEntryAdj_star (i j : ι) (a : Unitization 𝕜 B) :
    star (matrixEntryAdj B ι i j a) = matrixEntryAdj B ι j i (star a) :=
  Subtype.ext (((H).isAdjoint_star (matrixEntryAdj B ι i j a)).unique (matrixEntry_adjoint B ι i j a))

def matrixAdj (m : Matrix ι ι (Unitization 𝕜 B)) : (H).adjointable :=
  ∑ i : ι,∑ j : ι, matrixEntryAdj B ι i j (m i j)

theorem matrixAdj_apply (m : Matrix ι ι (Unitization 𝕜 B)) (x : (H).V) :
    (matrixAdj B ι m).val x = ∑ i : ι, ∑ j : ι,
      Coproduct.inj E i ((unitizedAdj B (m i j)).val (Coproduct.proj E j x)) := by
  change ((∑ i : ι,∑ j : ι, matrixEntryAdj B ι i j (m i j)).val) x = _
  let val := ((H).adjointable.val).toAddMonoidHom
  change val (∑ i : ι,∑ j : ι,matrixEntryAdj B ι i j (m i j)) x = _
  simp only [map_sum,_root_.sum_apply]
  rfl

theorem matrixAdj_inj (m : Matrix ι ι (Unitization 𝕜 B)) (k : ι) (x : B) :
    (matrixAdj B ι m).val (Coproduct.inj E k x) =
      ∑ i : ι, Coproduct.inj E i ((unitizedAdj B (m i k)).val x) := by
  rw [matrixAdj_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [Coproduct.proj_inj]
  · intro j _ hj
    rw [Coproduct.proj_inj_ne E hj,map_zero,map_zero]

theorem matrixAdj_mul (m n : Matrix ι ι (Unitization 𝕜 B)) :
    matrixAdj B ι (m*n) = matrixAdj B ι m * matrixAdj B ι n := by
  apply Subtype.ext
  apply Coproduct.ext E
  intro k x
  change (matrixAdj B ι (m*n)).val (Coproduct.inj E k x) =
    (matrixAdj B ι m).val ((matrixAdj B ι n).val (Coproduct.inj E k x))
  rw [matrixAdj_inj]
  rw [matrixAdj_inj,map_sum]
  simp only [Matrix.mul_apply]
  have hleft (i : ι) : Coproduct.inj E i ((unitizedAdj B (∑ j : ι,m i j*n j k)).val x) =
      ∑ j : ι, Coproduct.inj E i ((unitizedAdj B (m i j)).val ((unitizedAdj B (n j k)).val x)) := by
    let v := ((M).adjointable.val).toAddMonoidHom
    change Coproduct.inj E i (v (unitizedAdj B (∑ j : ι,m i j*n j k)) x) = _
    simp only [map_sum,map_mul,_root_.sum_apply]
    rfl
  simp only [hleft]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (matrixAdj_inj B ι m j ((unitizedAdj B (n j k)).val x)).symm

theorem matrixAdj_one : matrixAdj B ι (1 : Matrix ι ι (Unitization 𝕜 B)) = 1 := by
  apply Subtype.ext
  apply Coproduct.ext E
  intro k x
  rw [matrixAdj_inj,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · simp only [Matrix.one_apply_eq,map_one]
    rfl
  · intro i _ hi
    rw [Matrix.one_apply_ne hi,map_zero]
    simp

theorem matrixAdj_star (m : Matrix ι ι (Unitization 𝕜 B)) :
    matrixAdj B ι (star m) = star (matrixAdj B ι m) := by
  simp only [matrixAdj,star_sum,matrixEntryAdj_star,Matrix.star_apply]
  rw [Finset.sum_comm]

def matrixAdjHom : Matrix ι ι (Unitization 𝕜 B) →+* (H).adjointable where
  toFun := matrixAdj B ι
  map_zero' := by
    apply Subtype.ext
    apply Coproduct.ext E
    intro i x
    rw [matrixAdj_inj]
    simp
  map_add' a b := by
    apply Subtype.ext
    apply Coproduct.ext E
    intro i x
    change (matrixAdj B ι (a+b)).val (Coproduct.inj E i x) =
      (matrixAdj B ι a).val (Coproduct.inj E i x) + (matrixAdj B ι b).val (Coproduct.inj E i x)
    rw [matrixAdj_inj B ι (a+b) i x,matrixAdj_inj B ι a i x,matrixAdj_inj B ι b i x,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.add_apply,map_add]
    change Coproduct.inj E j (((unitizedAdj B (a j i)).val + (unitizedAdj B (b j i)).val) x) = _
    rw [add_apply,map_add]
  map_mul' := matrixAdj_mul B ι
  map_one' := matrixAdj_one B ι

end Bost.KK.ScalarIndex
