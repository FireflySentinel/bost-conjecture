module

public import Bost.Amenable.Asymptotic.CycleDefect
public import Bost.Amenable.HigsonKasparovOddSuspensionOperator
public import Bost.KK.Group.Diagonal
public import Bost.KK.Category
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

section Diagonal

variable {B : Obj.{u} ℂ G} (E : HilbertObj B) {A : Obj.{u} ℂ G}
  (π : A.alg.carrier →⋆ₙₐ[ℂ] E.module.hilbert.adjointable)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert
local notation "D" => sumModule E.module.hilbert E.module.hilbert
local notation "U" => sumEquivariant E.module E.module

def doubleRep : A.alg.carrier →ₙₐ[ℂ] ((D).V →L[ℂ] (D).V) :=
  ((diagAlgHom M M).toNonUnitalAlgHom).comp
    { toFun := fun a => ((π a).val, (π a).val)
      map_zero' := Prod.ext (by rw [map_zero]; rfl) (by rw [map_zero]; rfl)
      map_mul' a b := Prod.ext (by rw [map_mul]; rfl) (by rw [map_mul]; rfl)
      map_add' a b := Prod.ext (by rw [map_add]; rfl) (by rw [map_add]; rfl)
      map_smul' r a := Prod.ext (by rw [map_smul]; rfl) (by rw [map_smul]; rfl) }

theorem doubleRep_adjoint (a : A.alg.carrier) :
    (D).IsAdjoint (doubleRep E π a) (doubleRep E π (star a)) := by
  have h : (M).IsAdjoint (π a).val (π (star a)).val := by
    rw [map_star]
    exact (M).isAdjoint_star (π a)
  exact diagOp_isAdjoint M M h h

theorem doubleRep_norm (a : A.alg.carrier) : ‖doubleRep E π a‖ ≤ ‖a‖ := by
  change ‖diagAdj M M (π a, π a)‖ ≤ ‖a‖
  exact norm_diagAdj_le M M (π a, π a) (NonUnitalStarAlgHom.norm_apply_le π a)
    (NonUnitalStarAlgHom.norm_apply_le π a)

theorem doubleRep_grade (a : A.alg.carrier) :
    (pairGrade M).val * doubleRep E π a = doubleRep E π a * (pairGrade M).val := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · rfl
  · change -((π a).val z.2) = (π a).val (-z.2)
    rw [map_neg]

theorem doubleRep_translate
    (hπ : ∀ (g : G) (a : A.alg.carrier), E.module.translate g (π a) = π (A.alg.action g a))
    (g : G) (a : A.alg.carrier) :
    (U).translateMap g (doubleRep E π a) = doubleRep E π (A.alg.action g a) := by
  change (U).translateMap g (diagOp M M (π a).val (π a).val) = _
  rw [sumEquivariant_translateMap_diagOp]
  have h : E.module.translateMap g (π a).val = (π (A.alg.action g a)).val :=
    congrArg Subtype.val (hπ g a)
  rw [h]
  rfl

theorem pairGrade_equivariant (g : G) : (U).translate g (pairGrade M) = pairGrade M := by
  apply Subtype.ext
  change (U).translateMap g (diagOp M M 1 (-1)) = diagOp M M 1 (-1)
  rw [sumEquivariant_translateMap_diagOp]
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · exact E.module.act_inv g z.1
  · change E.module.act g (-(E.module.act g⁻¹ z.2)) = -z.2
    rw [map_neg, E.module.act_inv]

theorem sum_stronglyContinuous : (U).StronglyContinuous where
  continuous_orbit z :=
    (sumCoordL M M).symm.continuous.comp
      ((E.continuous.continuous_orbit z.1).prodMk (E.continuous.continuous_orbit z.2))

theorem countablyGenerated_target : (M).CountablyGenerated := by
  let : PartialOrder B.alg.carrier := CStarAlgebra.spectralOrder B.alg.carrier
  let : StarOrderedRing B.alg.carrier := CStarAlgebra.spectralOrderedRing B.alg.carrier
  have : SeparableSpace (M).V := E.separable
  exact (M).countablyGenerated_of_separableSpace

theorem sum_countablyGenerated_double : (D).CountablyGenerated :=
  sum_countablyGenerated (countablyGenerated_target E) (countablyGenerated_target E)

end Diagonal

namespace EvenCycle

variable {A B : Obj.{u} ℂ G} (c : EvenCycle A B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => c.target.module.hilbert
local notation "D" => sumModule c.target.module.hilbert c.target.module.hilbert
local notation "U" => sumEquivariant c.target.module c.target.module
local notation "π" => c.representation
local notation "F" => c.operator

def pairOperator : (D).adjointable := diagAdj M M (star F, F) * swapAdj M

theorem pairOperator_apply (z : (D).V) :
    (c.pairOperator).val z = sumMk M M ((star F).val z.2) ((F).val z.1) := rfl

theorem pairOperator_star : star c.pairOperator = c.pairOperator := by
  have h : swapAdj M * diagAdj M M (F, star F) = diagAdj M M (star F, F) * swapAdj M := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hs : star (diagAdj M M (star F, F)) = diagAdj M M (F, star F) := by
    rw [← map_star]
    exact congrArg (diagAdj M M) (Prod.ext (star_star F) rfl)
  rw [pairOperator, star_mul, swapAdj_star, hs, h]

theorem pairOperator_odd :
    pairGrade M * c.pairOperator = -(c.pairOperator * pairGrade M) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · change (star F).val z.2 = -((star F).val (-z.2))
    rw [map_neg, neg_neg]
  · rfl

theorem isometry_right_mem (a : A.alg.carrier) :
    ((star F * F - 1) * π a).val ∈ (M).compactOperators := by
  have h : (star F * F - 1) * π a = star (π (star a) * (star F * F - 1)) := by
    rw [star_mul, star_sub, star_mul, star_star, star_one, ← map_star π, star_star]
  rw [h]
  exact KK.Uniqueness.star_val_mem_compact M (c.compact_isometry (star a))

theorem coisometry_right_mem (a : A.alg.carrier) :
    ((F * star F - 1) * π a).val ∈ (M).compactOperators := by
  have h : (F * star F - 1) * π a = star (π (star a) * (F * star F - 1)) := by
    rw [star_mul, star_sub, star_mul, star_star, star_one, ← map_star π, star_star]
  rw [h]
  exact KK.Uniqueness.star_val_mem_compact M (c.compact_coisometry (star a))

theorem pair_square (a : A.alg.carrier) :
    ((c.pairOperator).val * (c.pairOperator).val - 1) * doubleRep c.target π a ∈
      (D).compactOperators := by
  have h : ((c.pairOperator).val * (c.pairOperator).val - 1) * doubleRep c.target π a =
      diagOp M M (((star F * F - 1) * π a).val) (((F * star F - 1) * π a).val) :=
    ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl
  rw [h]
  exact diagOp_mem_compact M M (c.isometry_right_mem a) (c.coisometry_right_mem a)

def antidiagonal (S T : (M).V →L[ℂ] (M).V) : (D).V →L[ℂ] (D).V :=
  (show (D).V →L[ℂ] (D).V from diagOp M M S T) * (swapAdj M).val

theorem antidiagonal_mem {S T : (M).V →L[ℂ] (M).V} (hS : S ∈ (M).compactOperators)
    (hT : T ∈ (M).compactOperators) : c.antidiagonal S T ∈ (D).compactOperators :=
  (D).mul_adjointable_mem_compact (swapAdj M) (diagOp_mem_compact M M hS hT)

theorem pair_commutator (a : A.alg.carrier) :
    (c.pairOperator).val * doubleRep c.target π a -
        doubleRep c.target π a * (c.pairOperator).val ∈ (D).compactOperators := by
  have h : (c.pairOperator).val * doubleRep c.target π a -
        doubleRep c.target π a * (c.pairOperator).val =
      c.antidiagonal (-(π a * star F - star F * π a).val) (-(π a * F - F * π a).val) := by
    apply ContinuousLinearMap.ext
    intro z
    apply SumSpace.ext
    · change (star F).val ((π a).val z.2) - (π a).val ((star F).val z.2) =
        -((π a).val ((star F).val z.2) - (star F).val ((π a).val z.2))
      rw [neg_sub]
    · change (F).val ((π a).val z.1) - (π a).val ((F).val z.1) =
        -((π a).val ((F).val z.1) - (F).val ((π a).val z.1))
      rw [neg_sub]
  rw [h]
  exact c.antidiagonal_mem ((M).compactOperators.neg_mem
      (c.target.commutator_star_mem π F c.compact_commutator a))
    ((M).compactOperators.neg_mem (c.compact_commutator a))

def pairDefect (g : G) (a : A.alg.carrier) : (D).V →L[ℂ] (D).V :=
  c.antidiagonal (((c.target.module.translate g (star F) - star F) * π a).val)
    (((c.target.module.translate g F - F) * π a).val)

theorem pairOperator_translate (g : G) :
    (U).translateMap g (c.pairOperator).val =
      c.antidiagonal (c.target.module.translateMap g (star F).val)
        (c.target.module.translateMap g (F).val) := by
  apply ContinuousLinearMap.ext
  intro z
  apply SumSpace.ext
  · rfl
  · rfl

theorem pair_equivariance_defect (g : G) (a : A.alg.carrier) :
    ((U).translateMap g (c.pairOperator).val - (c.pairOperator).val) *
      doubleRep c.target π a = c.pairDefect g a := by
  rw [c.pairOperator_translate]
  exact ContinuousLinearMap.ext fun _ => SumSpace.ext rfl rfl

theorem pairDefect_mem (g : G) (a : A.alg.carrier) : c.pairDefect g a ∈ (D).compactOperators :=
  c.antidiagonal_mem
    (c.target.translate_star_defect_mem π F c.compact_translate g a)
    (c.target.translate_defect_mem π c.representation_equivariant F c.compact_commutator
      c.compact_translate g a)

theorem continuous_pairDefect [IsTopologicalGroup G] (a : A.alg.carrier) :
    Continuous fun g : G => c.pairDefect g a := by
  have h1 : Continuous fun g : G => ((c.target.module.translate g (star F) - star F) * π a).val :=
    continuous_subtype_val.comp
      (c.target.continuous_translate_star_defect π F c.continuous_translate a)
  have h2 : Continuous fun g : G => ((c.target.module.translate g F - F) * π a).val :=
    continuous_subtype_val.comp
      (c.target.continuous_translate_defect π c.representation_equivariant F c.compact_commutator
        c.continuous_translate a)
  have h : Continuous fun g : G => (show (D).V →L[ℂ] (D).V from diagOpCLM M M
      (((c.target.module.translate g (star F) - star F) * π a).val,
        ((c.target.module.translate g F - F) * π a).val)) :=
    (diagOpCLM M M).continuous.comp (h1.prodMk h2)
  exact h.mul continuous_const

def pairCycle [IsTopologicalGroup G] : A.Cycle B where
  E := U
  countablyGenerated := sum_countablyGenerated_double c.target
  grading := pairGrade M
  grading_star := pairGrade_star M
  grading_square := pairGrade_square M
  grading_equivariant := pairGrade_equivariant c.target
  representation := doubleRep c.target π
  representation_star := doubleRep_adjoint c.target π
  representation_bound := doubleRep_norm c.target π
  representation_even := doubleRep_grade c.target π
  representation_equivariant := doubleRep_translate c.target π c.representation_equivariant
  operator := c.pairOperator
  operator_odd := c.pairOperator_odd
  compact_commutator := c.pair_commutator
  compact_square := c.pair_square
  compact_adjoint a := by
    rw [c.pairOperator_star, sub_self, zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [c.pair_equivariance_defect]
    exact c.pairDefect_mem g a
  continuous_domain := A.continuous
  continuous_codomain := B.continuous
  continuous_module := sum_stronglyContinuous c.target
  continuous_equivariance_defect a := by
    simp only [c.pair_equivariance_defect]
    exact c.continuous_pairDefect a

end EvenCycle

section Homotopy

variable {A B : Obj.{u} ℂ G} {P : HilbertObj B.path} {t : I} {E : HilbertObj B}
  (f : ModuleFiber P t E)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩
local instance : Fact (IsCStar ℂ B.path.alg.carrier) := ⟨B.path.admissible.2.1⟩

def doubleMap : (sumModule P.module.hilbert P.module.hilbert).V →L[ℂ]
    (sumModule E.module.hilbert E.module.hilbert).V :=
  (prodToSum E.module.hilbert E.module.hilbert).comp
    ((f.map.prodMap f.map).comp (sumToProd P.module.hilbert P.module.hilbert))

theorem denseRange_doubleMap : DenseRange (doubleMap f) := by
  have h : DenseRange (f.map.prodMap f.map) := f.dense.prodMap f.dense
  have h1 : DenseRange (sumToProd P.module.hilbert P.module.hilbert) :=
    Function.Surjective.denseRange fun z =>
      ⟨sumMk P.module.hilbert P.module.hilbert z.1 z.2, rfl⟩
  have h2 : DenseRange (prodToSum E.module.hilbert E.module.hilbert) :=
    Function.Surjective.denseRange fun z => ⟨(z.1, z.2), rfl⟩
  exact h2.comp (h.comp h1 (f.map.prodMap f.map).continuous)
    (prodToSum E.module.hilbert E.module.hilbert).continuous

end Homotopy

namespace EvenHomotopy

variable [IsTopologicalGroup G] {A B : Obj.{u} ℂ G} {c d : EvenCycle A B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩
local instance : Fact (IsCStar ℂ B.path.alg.carrier) := ⟨B.path.admissible.2.1⟩

def fiber (p : EvenCycle A B.path) (t : I) (c : EvenCycle A B) (f : ModuleFiber p.target t c.target)
    (hr : ∀ (a : A.alg.carrier) (x : p.target.module.hilbert.V),
      (c.representation a).val (f.map x) = f.map ((p.representation a).val x))
    (ho : ∀ x, c.operator.val (f.map x) = f.map (p.operator.val x)) :
    KasparovFiberEvaluation (𝕜 := ℂ) (α := A.alg.action) (β := B.alg.action)
      p.pairCycle.toKasparovCycle t c.pairCycle.toKasparovCycle where
  map := doubleMap f
  dense := denseRange_doubleMap f
  right x b := SumSpace.ext (f.right x.1 b) (f.right x.2 b)
  inner x y := by
    change c.target.module.hilbert.inner (f.map x.1) (f.map y.1) +
      c.target.module.hilbert.inner (f.map x.2) (f.map y.2) = _
    rw [f.inner, f.inner]
    rfl
  action g x := SumSpace.ext (f.action g x.1) (f.action g x.2)
  grading x := SumSpace.ext rfl (map_neg f.map x.2)
  representation a x := SumSpace.ext (hr a x.1).symm (hr a x.2).symm
  operator x := SumSpace.ext (f.map_star _ _ ho x.2).symm (ho x.1).symm

def kasparov (H : EvenHomotopy c d) :
    ContinuousKasparovHomotopy c.pairCycle d.pairCycle where
  pathCycle := H.path.pairCycle
  start := fiber H.path 0 c H.start H.start_representation H.start_operator
  finish := fiber H.path 1 d H.finish H.finish_representation H.finish_operator

end EvenHomotopy

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B : Obj.{u} ℂ G}

def evenClass : EvenClasses A B → (A ⟶ B) :=
  Quotient.lift (fun c => cls c.pairCycle) fun c d h => by
    induction h with
    | rel x y hxy => exact Quotient.sound (Relation.EqvGen.rel _ _ (hxy.map EvenHomotopy.kasparov))
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem evenClass_mk (c : EvenCycle A B) :
    evenClass (Quotient.mk (evenHomotopySetoid A B) c) = cls c.pairCycle := rfl

end Bost.Asymptotic
