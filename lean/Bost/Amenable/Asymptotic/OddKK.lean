module

public import Bost.Amenable.Asymptotic.EvenKK
public import Bost.Amenable.HigsonKasparovOddSuspensionCycle
public import Bost.KK.SuspensionCycle
public import Bost.KK.Suspension

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

namespace OddCycle

variable {A B : Obj.{u} ℂ G} (c : OddCycle A B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => c.target.module.hilbert
local notation "π" => c.representation
local notation "P" => c.operator

def symmetry : (M).adjointable := P + star P - 1

theorem symmetry_star : star c.symmetry = c.symmetry := by
  rw [symmetry, star_sub, star_add, star_star, star_one, add_comm]

theorem symmetry_commutator (a : A.alg.carrier) :
    (π a * c.symmetry - c.symmetry * π a).val ∈ (M).compactOperators := by
  have h : π a * c.symmetry - c.symmetry * π a =
      (π a * P - P * π a) + (π a * star P - star P * π a) := by
    rw [symmetry]
    noncomm_ring
  rw [h]
  exact (M).compactOperators.add_mem (c.compact_commutator a)
    (c.target.commutator_star_mem π P c.compact_commutator a)

theorem symmetry_square (a : A.alg.carrier) :
    ((c.symmetry * c.symmetry - 1) * π a).val ∈ (M).compactOperators := by
  have hF : π a * c.symmetry - c.symmetry * π a ∈ compact c.target.module :=
    c.symmetry_commutator a
  have hQ : π a * (star P - P) ∈ compact c.target.module := c.compact_adjoint a
  have hP : π a * (P * P - P) ∈ compact c.target.module := c.compact_square a
  have hC : π a * P - P * π a ∈ compact c.target.module := c.compact_commutator a
  have hr (T : (M).adjointable) {S : (M).adjointable} (hS : S ∈ compact c.target.module) :
      S * T ∈ compact c.target.module := (M).mul_adjointable_mem_compact T hS
  have hl (T : (M).adjointable) {S : (M).adjointable} (hS : S ∈ compact c.target.module) :
      T * S ∈ compact c.target.module := (M).adjointable_mul_mem_compact T hS
  have h₁ : π a * (c.symmetry * c.symmetry - 1) ∈ compact c.target.module := by
    have h : π a * (c.symmetry * c.symmetry - 1) =
        4 • (π a * (P * P - P)) +
          (2 • (π a * P - P * π a) * (star P - P) +
            (2 • P - 1) * (π a * (star P - P))) +
          π a * (star P - P) * c.symmetry := by
      rw [symmetry]
      noncomm_ring
    rw [h]
    exact add_mem (add_mem (nsmul_mem hP 4)
      (add_mem (hr _ (nsmul_mem hC 2)) (hl _ hQ))) (hr _ hQ)
  have h₂ : (c.symmetry * c.symmetry - 1) * π a =
      π a * (c.symmetry * c.symmetry - 1) -
        ((π a * c.symmetry - c.symmetry * π a) * c.symmetry +
          c.symmetry * (π a * c.symmetry - c.symmetry * π a)) := by
    noncomm_ring
  change (c.symmetry * c.symmetry - 1) * π a ∈ compact c.target.module
  rw [h₂]
  exact sub_mem h₁ (add_mem (hr _ hF) (hl _ hF))

theorem symmetry_defect (g : G) (a : A.alg.carrier) :
    (c.target.module.translate g c.symmetry - c.symmetry) * π a =
      (c.target.module.translate g P - P) * π a +
        (c.target.module.translate g (star P) - star P) * π a := by
  have h : c.target.module.translate g c.symmetry =
      c.target.module.translate g P + c.target.module.translate g (star P) - 1 := by
    change multiplierAction c.target.module g (P + star P - 1) = _
    rw [map_sub, map_add, map_one]
    rfl
  rw [h, symmetry]
  noncomm_ring

theorem symmetry_translate_mem (g : G) (a : A.alg.carrier) :
    ((c.target.module.translate g c.symmetry - c.symmetry) * π a).val ∈ (M).compactOperators := by
  rw [c.symmetry_defect]
  exact (M).compactOperators.add_mem
    (c.target.translate_defect_mem π c.representation_equivariant P c.compact_commutator
      c.compact_translate g a)
    (c.target.translate_star_defect_mem π P c.compact_translate g a)

theorem continuous_symmetry_translate [IsTopologicalGroup G] (a : A.alg.carrier) :
    Continuous fun g : G => (c.target.module.translate g c.symmetry - c.symmetry) * π a := by
  simp only [c.symmetry_defect]
  exact (c.target.continuous_translate_defect π c.representation_equivariant P c.compact_commutator
    c.continuous_translate a).add
    (c.target.continuous_translate_star_defect π P c.continuous_translate a)

def toSymmetric [IsTopologicalGroup G] :
    Amenable.HigsonKasparov.OddSuspension.OddCycle A.alg.action B.alg.action where
  E := c.target.module
  countablyGenerated := countablyGenerated_target c.target
  representation := ((M).adjointable.val.toNonUnitalAlgHom).comp
    (NonUnitalStarAlgHom.toNonUnitalAlgHom π)
  representation_star a := by
    change (M).IsAdjoint (π a).val (π (star a)).val
    rw [map_star]
    exact (M).isAdjoint_star (π a)
  representation_bound a := NonUnitalStarAlgHom.norm_apply_le π a
  representation_equivariant g a := congrArg Subtype.val (c.representation_equivariant g a)
  operator := c.symmetry
  operator_star := c.symmetry_star
  compact_commutator a := by
    have h := (M).compactOperators.neg_mem (c.symmetry_commutator a)
    have e : (c.symmetry * π a - π a * c.symmetry).val =
        -(π a * c.symmetry - c.symmetry * π a).val :=
      congrArg Subtype.val (neg_sub (π a * c.symmetry) (c.symmetry * π a)).symm
    change (c.symmetry * π a - π a * c.symmetry).val ∈ (M).compactOperators
    rw [e]
    exact h
  compact_square := c.symmetry_square
  compact_equivariance := c.symmetry_translate_mem
  continuous_domain := A.continuous
  continuous_codomain := B.continuous
  continuous_module := c.target.continuous
  continuous_equivariance_defect a :=
    continuous_subtype_val.comp (c.continuous_symmetry_translate a)

def suspensionCycle [IsTopologicalGroup G] : A.Cycle B.susp :=
  toSuspensionCycle c.toSymmetric

end OddCycle

namespace OddHomotopy

variable [IsTopologicalGroup G] {A B : Obj.{u} ℂ G} {c d : OddCycle A B}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩
local instance : Fact (IsCStar ℂ B.path.alg.carrier) := ⟨B.path.admissible.2.1⟩

def pathCycle (p : OddCycle A B.path) :
    ContinuousKasparovCycle.{v, 0, u, u, u} A.alg.action
      (sectionAction (J := unitInterval) (suspensionAction B.alg.action 1)) :=
  ContinuousKasparovCycle.changeCoefficients (pathsStarEquiv 1)
    (β := suspensionAction (sectionAction (J := unitInterval) B.alg.action) 1)
    (δ := sectionAction (J := unitInterval) (suspensionAction B.alg.action 1))
    (fun _ _ => ContinuousMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
    (toSuspensionCycle p.toSymmetric)

def fiber (p : OddCycle A B.path) (t : I) (c : OddCycle A B) (f : ModuleFiber p.target t c.target)
    (hr : ∀ (a : A.alg.carrier) (x : p.target.module.hilbert.V),
      (c.representation a).val (f.map x) = f.map ((p.representation a).val x))
    (ho : ∀ x, c.operator.val (f.map x) = f.map (p.operator.val x)) :
    KasparovFiberEvaluation (𝕜 := ℂ) (α := A.alg.action) (β := suspensionAction B.alg.action 1)
      (pathCycle p).toKasparovCycle t c.suspensionCycle.toKasparovCycle where
  map := constField (doubleMap f)
  dense := by
    change DenseRange (constField (Y := openCube 1) (doubleMap f))
    have hd := dense_weighted (𝕜 := ℂ) (Y := openCube 1) (denseRange_doubleMap f)
    refine hd.mono fun x hx => ?_
    have hle : Submodule.span ℂ {q : C₀(openCube 1,
          (sumModule c.target.module.hilbert c.target.module.hilbert).V) |
          ∃ v ∈ Set.range (doubleMap f), ∃ g h : C₀(openCube 1, ℂ), weighted (g * star h) v = q} ≤
        LinearMap.range (constField (Y := openCube 1) (doubleMap f)).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨v, rfl⟩, g, h, rfl⟩
      exact LinearMap.mem_range.mpr ⟨weighted (g * star h) v,
        ZeroAtInftyContinuousMap.ext fun _ => map_smul (doubleMap f) _ _⟩
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp (hle hx)
    exact ⟨y, hy⟩
  right x b := ZeroAtInftyContinuousMap.ext fun z =>
    SumSpace.ext (f.right _ _) (f.right _ _)
  inner x y := ZeroAtInftyContinuousMap.ext fun z =>
    congrArg₂ (· + ·) (f.inner _ _) (f.inner _ _)
  action g x := ZeroAtInftyContinuousMap.ext fun z =>
    SumSpace.ext (f.action g _) (f.action g _)
  grading x := ZeroAtInftyContinuousMap.ext fun z => SumSpace.ext rfl (map_neg f.map _)
  representation a x := ZeroAtInftyContinuousMap.ext fun z =>
    SumSpace.ext (hr a _).symm (hr a _).symm
  operator x := ZeroAtInftyContinuousMap.ext fun z => by
    have hF (y : p.target.module.hilbert.V) :
        c.symmetry.val (f.map y) = f.map (p.symmetry.val y) := by
      have hs := f.map_star _ _ ho y
      change c.operator.val (f.map y) + (star c.operator).val (f.map y) - f.map y =
        f.map (p.operator.val y + (star p.operator).val y - y)
      rw [ho, hs, map_sub, map_add]
    change doubleMap f ((suspendedOperatorAt p.target.module.hilbert p.symmetry z).val
        ((show C₀(openCube 1, _) from x) z)) =
      (suspendedOperatorAt c.target.module.hilbert c.symmetry z).val
        (doubleMap f ((show C₀(openCube 1, _) from x) z))
    generalize (show C₀(openCube 1, (sumModule p.target.module.hilbert
      p.target.module.hilbert).V) from x) z = w
    change doubleMap f (cosineWeight z • (pairReal p.target.module.hilbert p.symmetry).val w +
          sineWeight z • (pairImag p.target.module.hilbert).val w) =
        cosineWeight z • (pairReal c.target.module.hilbert c.symmetry).val (doubleMap f w) +
          sineWeight z • (pairImag c.target.module.hilbert).val (doubleMap f w)
    rw [map_add, map_smul, map_smul]
    have h1 : doubleMap f ((pairReal p.target.module.hilbert p.symmetry).val w) =
        (pairReal c.target.module.hilbert c.symmetry).val (doubleMap f w) :=
      SumSpace.ext (hF w.2).symm (hF w.1).symm
    have h2 : doubleMap f ((pairImag p.target.module.hilbert).val w) =
        (pairImag c.target.module.hilbert).val (doubleMap f w) := by
      refine SumSpace.ext (map_smul f.map Complex.I w.2) ?_
      change f.map (Complex.I • (-w.1)) = Complex.I • (-f.map w.1)
      rw [map_smul, map_neg]
    rw [h1, h2]

def kasparov (H : OddHomotopy c d) :
    ContinuousKasparovHomotopy c.suspensionCycle d.suspensionCycle where
  pathCycle := pathCycle H.path
  start := fiber H.path 0 c H.start H.start_representation H.start_operator
  finish := fiber H.path 1 d H.finish H.finish_representation H.finish_operator

end OddHomotopy

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {A B : Obj.{u} ℂ G}

def oddClass : OddClasses A B → (A ⟶ B.susp) :=
  Quotient.lift (fun c => cls c.suspensionCycle) fun c d h => by
    induction h with
    | rel x y hxy => exact Quotient.sound (Relation.EqvGen.rel _ _ (hxy.map OddHomotopy.kasparov))
    | refl => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem oddClass_mk (c : OddCycle A B) :
    oddClass (Quotient.mk (oddHomotopySetoid A B) c) = cls c.suspensionCycle := rfl

end Bost.Asymptotic
