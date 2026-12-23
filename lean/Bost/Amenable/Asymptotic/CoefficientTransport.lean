module

public import Bost.Amenable.Asymptotic.RhoModule
public import Bost.Amenable.Asymptotic.MatrixFamily
public import Bost.Amenable.HigsonKasparovOddSuspensionCycle
public import Bost.Amenable.HigsonKasparovFieldExtension
public import Bost.KK.Descent.Push
public import Bost.KK.Descent.Factorization.PushProduct
public import Bost.Amenable.HigsonKasparovRestriction

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension Amenable.HigsonKasparov.ContinuousField KK.Suspension

universe u v

variable {G : Type v} [Group G]

structure Transport {B B' : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
    {β : IsometricAction ℂ G B} {β' : IsometricAction ℂ G B'} (θ : B →⋆ₙₐ[ℂ] B')
    (E : EquivariantHilbertModule.{u} β) (E' : EquivariantHilbertModule.{u} β') where
  map : E.hilbert.V ≃ₗ[ℂ] E'.hilbert.V
  inner (x y : E.hilbert.V) : E'.hilbert.inner (map x) (map y) = θ (E.hilbert.inner x y)
  right (b : B) (x : E.hilbert.V) : map (E.hilbert.right b x) = E'.hilbert.right (θ b) (map x)
  action (g : G) (x : E.hilbert.V) : map (E.act g x) = E'.act g (map x)

namespace Transport

section Basic

variable {B B' : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
  {β : IsometricAction ℂ G B} {β' : IsometricAction ℂ G B'} {θ : B →⋆ₙₐ[ℂ] B'}
  {E F : EquivariantHilbertModule.{u} β} {E' F' : EquivariantHilbertModule.{u} β'}
  (t : Transport θ E E')

def Intertwines (T : E.hilbert.adjointable) (T' : E'.hilbert.adjointable) : Prop :=
  ∀ x, t.map (T.val x) = T'.val (t.map x)

theorem norm_map (hθ : Isometry θ) (x : E.hilbert.V) : ‖t.map x‖ = ‖x‖ := by
  have h : ‖t.map x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← E'.hilbert.inner_norm, ← E.hilbert.inner_norm, t.inner]
    exact hθ.norm_map_of_map_zero (map_zero θ) _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

def isometry (hθ : Isometry θ) : E.hilbert.V ≃ₗᵢ[ℂ] E'.hilbert.V :=
  ⟨t.map, t.norm_map hθ⟩

theorem isometry_apply (hθ : Isometry θ) (x : E.hilbert.V) : t.isometry hθ x = t.map x := rfl

theorem intertwines_star {T : E.hilbert.adjointable} {T' : E'.hilbert.adjointable}
    (h : t.Intertwines T T') : t.Intertwines (star T) (star T') := by
  intro x
  refine E'.hilbert.eq_of_inner_eq fun z => ?_
  obtain ⟨y, rfl⟩ := t.map.surjective z
  have h₁ : E'.hilbert.inner (t.map y) ((star T').val (t.map x)) =
      E'.hilbert.inner (T'.val (t.map y)) (t.map x) :=
    (E'.hilbert.isAdjoint_star T' (t.map y) (t.map x)).symm
  have h₂ : E.hilbert.inner y ((star T).val x) = E.hilbert.inner (T.val y) x :=
    (E.hilbert.isAdjoint_star T y x).symm
  rw [h₁, ← h y, t.inner, t.inner, h₂]

theorem intertwines_add {T S : E.hilbert.adjointable} {T' S' : E'.hilbert.adjointable}
    (h : t.Intertwines T T') (k : t.Intertwines S S') : t.Intertwines (T + S) (T' + S') :=
  fun x => by
    change t.map (T.val x + S.val x) = T'.val (t.map x) + S'.val (t.map x)
    rw [map_add, h x, k x]

theorem intertwines_sub {T S : E.hilbert.adjointable} {T' S' : E'.hilbert.adjointable}
    (h : t.Intertwines T T') (k : t.Intertwines S S') : t.Intertwines (T - S) (T' - S') :=
  fun x => by
    change t.map (T.val x - S.val x) = T'.val (t.map x) - S'.val (t.map x)
    rw [map_sub, h x, k x]

theorem intertwines_one : t.Intertwines 1 1 := fun _ => rfl

theorem intertwines_smul (c : ℂ) {T : E.hilbert.adjointable} {T' : E'.hilbert.adjointable}
    (h : t.Intertwines T T') : t.Intertwines (c • T) (c • T') := fun x => by
  change t.map (c • T.val x) = c • T'.val (t.map x)
  rw [map_smul, h x]

def sum [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ B')] (s : Transport θ F F') : Transport θ (sumEquivariant E F) (sumEquivariant E' F') where
  map :=
    { toFun := fun z => sumMk E'.hilbert F'.hilbert (t.map z.1) (s.map z.2)
      map_add' := fun z w => SumSpace.ext (map_add t.map z.1 w.1) (map_add s.map z.2 w.2)
      map_smul' := fun c z => SumSpace.ext (map_smul t.map c z.1) (map_smul s.map c z.2)
      invFun := fun z => sumMk E.hilbert F.hilbert (t.map.symm z.1) (s.map.symm z.2)
      left_inv := fun z => SumSpace.ext (t.map.symm_apply_apply z.1) (s.map.symm_apply_apply z.2)
      right_inv := fun z => SumSpace.ext (t.map.apply_symm_apply z.1)
        (s.map.apply_symm_apply z.2) }
  inner x y := by
    change E'.hilbert.inner (t.map x.1) (t.map y.1) + F'.hilbert.inner (s.map x.2) (s.map y.2) =
      θ (E.hilbert.inner x.1 y.1 + F.hilbert.inner x.2 y.2)
    rw [t.inner, s.inner, map_add]
  right b x := SumSpace.ext (t.right b x.1) (s.right b x.2)
  action g x := SumSpace.ext (t.action g x.1) (s.action g x.2)

theorem sum_fst [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ B')] (s : Transport θ F F') (z : (sumEquivariant E F).hilbert.V) :
    ((t.sum s).map z).1 = t.map z.1 := rfl

theorem sum_snd [Fact (IsCStar ℂ B)] [Fact (IsCStar ℂ B')] (s : Transport θ F F') (z : (sumEquivariant E F).hilbert.V) :
    ((t.sum s).map z).2 = s.map z.2 := rfl

end Basic

section Family

variable {B B' : Type u} [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra B']
  {β : IsometricAction ℂ G B} {β' : IsometricAction ℂ G B'} {θ : B →⋆ₙₐ[ℂ] B'}
  {E : EquivariantHilbertModule.{u} β} {E' : EquivariantHilbertModule.{u} β'}
  (t : Transport θ E E') {Y : Type} [TopologicalSpace Y] [T2Space Y]
  (hθ : Isometry θ) (hB : IsCStar ℂ B) (hB' : IsCStar ℂ B')
  (γ : IsometricAction ℂ G C₀(Y, B)) (γ' : IsometricAction ℂ G C₀(Y, B'))
  (hγ : ∀ g f y, γ g f y = β g (f y)) (hγ' : ∀ g f y, γ' g f y = β' g (f y))

local instance transportOrder : PartialOrder B := CStarAlgebra.spectralOrder _
local instance transportStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _
local instance transportOrder' : PartialOrder B' := CStarAlgebra.spectralOrder _
local instance transportStarOrder' : StarOrderedRing B' := CStarAlgebra.spectralOrderedRing _

def post {M N : Type u} [NormedAddCommGroup M] [NormedSpace ℂ M] [NormedAddCommGroup N]
    [NormedSpace ℂ N] (L : M ≃ₗᵢ[ℂ] N) (z : C₀(Y, M)) : C₀(Y, N) :=
  ⟨⟨fun y => L (z y), L.continuous.comp z.continuous⟩, by
    have h := L.continuous.tendsto 0
    rw [map_zero] at h
    exact h.comp (zero_at_infty z)⟩

def family : Transport (c0Isometry (X := Y) θ hθ) (c0Equivariant hB E Y γ hγ)
    (c0Equivariant hB' E' Y γ' hγ') where
  map :=
    { toFun := fun (z : C₀(Y, E.hilbert.V)) => post (t.isometry hθ) z
      map_add' := fun z w => ZeroAtInftyContinuousMap.ext fun y => map_add t.map (z y) (w y)
      map_smul' := fun c z => ZeroAtInftyContinuousMap.ext fun y => map_smul t.map c (z y)
      invFun := fun (z : C₀(Y, E'.hilbert.V)) => post (t.isometry hθ).symm z
      left_inv := fun z => ZeroAtInftyContinuousMap.ext fun y => t.map.symm_apply_apply (z y)
      right_inv := fun z => ZeroAtInftyContinuousMap.ext fun y => t.map.apply_symm_apply (z y) }
  inner x y := ZeroAtInftyContinuousMap.ext fun z => t.inner (x z) (y z)
  right b x := ZeroAtInftyContinuousMap.ext fun z => t.right (b z) (x z)
  action g x := ZeroAtInftyContinuousMap.ext fun z => t.action g (x z)

theorem family_apply (z : (c0Equivariant hB E Y γ hγ).hilbert.V) (y : Y) :
    (show C₀(Y, E'.hilbert.V) from (t.family hθ hB hB' γ γ' hγ hγ').map z) y =
      t.map ((show C₀(Y, E.hilbert.V) from z) y) := rfl

end Family

end Transport

variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_comp_ofHom_of_transport {X Y Y' : Obj.{u} ℂ G} (p : X.Cycle Y) (z : X.Cycle Y')
    (f : EquivHom Y Y') (t : Transport (β := Y.alg.action) (β' := Y'.alg.action)
      (show Y.alg.carrier →⋆ₙₐ[ℂ] Y'.alg.carrier from f.toHom) p.E z.E)
    (hrep : ∀ a x, t.map (p.representation a x) = z.representation a (t.map x))
    (hgrade : ∀ x, t.map (p.grading.val x) = z.grading.val (t.map x))
    (hop : ∀ x, t.map (p.operator.val x) = z.operator.val (t.map x))
    (hp : star p.operator = p.operator) (hz : star z.operator = z.operator)
    (hθ : Isometry (show Y.alg.carrier →⋆ₙₐ[ℂ] Y'.alg.carrier from f.toHom)) :
    cls p ≫ ofHom f = cls z := by
  have : Fact (IsCStar ℂ X.alg.carrier) := ⟨X.admissible.2.1⟩
  have : Fact (IsCStar ℂ Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar ℂ Y'.alg.carrier) := ⟨Y'.admissible.2.1⟩
  let T : p.E.hilbert.V →L[ℂ] (Y'.alg.carrier →L[ℂ] z.E.hilbert.V) :=
    LinearMap.mkContinuous₂
      (LinearMap.mk₂ ℂ (fun e c => z.E.hilbert.right c (t.map e))
        (fun e e' c => by rw [map_add, map_add])
        (fun r e c => by rw [map_smul, map_smul])
        (fun e c c' => by rw [map_add, add_apply])
        (fun r e c => by rw [map_smul, smul_apply])) 1 fun e c => by
      refine (z.E.hilbert.right_bound c (t.map e)).trans_eq ?_
      rw [t.norm_map hθ, one_mul, mul_comm]
  have hT (e c) : T e c = z.E.hilbert.right c (t.map e) := rfl
  have w : KasparovCycle.PushWitness p.toKasparovCycle f.toHom z.toKasparovCycle :=
    { T := T
      inner := fun e e' c c' => by
        rw [hT, hT, z.E.hilbert.inner_right, z.E.hilbert.inner_right_left, t.inner, mul_assoc]
      right := fun e c c' => z.E.hilbert.right_mul c c' (t.map e)
      dense := by
        refine Metric.dense_iff.mpr fun x r hr => ?_
        obtain ⟨b, hb⟩ := exists_right_near Y' z.E.hilbert x r hr
        refine ⟨z.E.hilbert.right b x, ?_, Submodule.subset_span ⟨(t.map.symm x, b), ?_⟩⟩
        · rw [Metric.mem_ball, dist_comm, dist_eq_norm]
          exact hb
        · change z.E.hilbert.right b (t.map (t.map.symm x)) = _
          rw [t.map.apply_symm_apply]
      rep := fun a e c => by
        rw [hT, hT, hrep]
        exact Amenable.HigsonKasparov.ProperExtension.adjointable_right z.E.hilbert
          ⟨z.representation a, z.representation (star a), z.representation_star a⟩ c (t.map e)
      grading := fun e c => by
        rw [hT, hT, hgrade]
        exact Amenable.HigsonKasparov.ProperExtension.adjointable_right z.E.hilbert z.grading c
          (t.map e)
      act := fun g e c => by
        rw [hT, hT, z.E.act_right, t.action]
      operator := fun e c => by
        rw [hT, hT, hop]
        exact Amenable.HigsonKasparov.ProperExtension.adjointable_right z.E.hilbert z.operator c
          (t.map e) }
  have h := Factorization.pushWitnessProduct p.toKasparovCycle f.toHom f.norm_le f.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike Y'.admissible.2.1) z.toKasparovCycle hp hz w
  have e := comp_eq_of_isKasparovProduct p (selfHomCycle f) z h
  rwa [← ofHom_eq_cls_selfHomCycle] at e

end Bost.Asymptotic
