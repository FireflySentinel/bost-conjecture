module

public import Bost.Amenable.Asymptotic.CoefficientTransport
public import Bost.Amenable.Asymptotic.RhoTwo
public import Bost.Criterion.Universal.SelfCompact

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap CategoryTheory
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension Amenable.HigsonKasparov.ContinuousField KK.Suspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B B' : Obj.{u} ℂ G}
  (θ : EquivHom B B') (hθ : Isometry θ.toHom)

local instance rhoTransportCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance rhoTransportCoefficient' : Fact (IsCStar ℂ B'.alg.carrier) := ⟨B'.admissible.2.1⟩

def suspendedHom : EquivHom B.susp.susp B'.susp.susp where
  toHom := c0Isometry (X := openCube 1) (c0Isometry (X := openCube 1) θ.toHom hθ)
    (isometry_c0Isometry θ.toHom hθ)
  equivariant g a := ZeroAtInftyContinuousMap.ext fun x => ZeroAtInftyContinuousMap.ext fun y =>
    θ.equivariant g ((show C₀(openCube 1, C₀(openCube 1, B.alg.carrier)) from a) x y)

theorem isometry_suspendedHom : Isometry (suspendedHom θ hθ).toHom :=
  isometry_c0Isometry _ (isometry_c0Isometry θ.toHom hθ)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)
  (c' : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B')
  (t : Transport θ.toHom c.target.module c'.target.module)
  (h : ∀ s a, t.Intertwines (c.target.compactsInclusion (c.morphism.map s a))
    (c'.target.compactsInclusion (c'.morphism.map s a)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include h in
theorem rhoEntry_transport (a : C₀(openCube 1, C₀(openCube 1, ℂ))) (x : openCube 1) :
    t.Intertwines (rhoEntry c a x) (rhoEntry c' a x) := by
  intro y
  change t.map ((c.target.compactsInclusion (rhoWeight x •
      c.morphism.map (rhoTime x) (unitSectionHomTwo a))).val y) =
    (c'.target.compactsInclusion (rhoWeight x •
      c'.morphism.map (rhoTime x) (unitSectionHomTwo a))).val (t.map y)
  rw [c.target.compactsInclusion_real_smul, c'.target.compactsInclusion_real_smul]
  rw [map_smul, h]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
include h in
theorem rhoProjection_transport (en : Fin 2 → Fin 2 → Susp 1 (Susp 1 ℂ)) (x : openCube 1) :
    (t.sum t).Intertwines (rhoProjection c en x) (rhoProjection c' en x) := by
  intro y
  rw [rhoProjection_apply, rhoProjection_apply, matrixOp_apply, matrixOp_apply]
  have e := rhoEntry_transport θ c c' t h
  refine SumSpace.ext ?_ ?_
  · change t.map ((rhoEntry c (en 0 0) x).val y.1 + (rhoEntry c (en 0 1) x).val y.2) =
      (rhoEntry c' (en 0 0) x).val (t.map y.1) + (rhoEntry c' (en 0 1) x).val (t.map y.2)
    rw [map_add, e, e]
  · change t.map ((rhoEntry c (en 1 0) x).val y.1 +
        (y.2 + (rhoEntry c (en 1 1) x).val y.2)) =
      (rhoEntry c' (en 1 0) x).val (t.map y.1) +
        (t.map y.2 + (rhoEntry c' (en 1 1) x).val (t.map y.2))
    rw [map_add, map_add, e, e]

include h in
theorem rhoTwo_comp_suspendedHom :
    rhoTwo (B := B) (Quotient.mk (moduleHomotopySetoid _ _) c) ≫ ofHom (suspendedHom θ hθ) =
      rhoTwo (B := B') (Quotient.mk (moduleHomotopySetoid _ _) c') := by
  rw [rhoTwo_mk, rhoTwo_mk]
  let θ₁ := c0Isometry (X := openCube 1) θ.toHom hθ
  have hθ₁ : Isometry θ₁ := isometry_c0Isometry _ _
  have : Fact (IsCStar ℂ B.susp.alg.carrier) := ⟨B.susp.admissible.2.1⟩
  have : Fact (IsCStar ℂ B'.susp.alg.carrier) := ⟨B'.susp.admissible.2.1⟩
  have : Fact (IsCStar ℂ C₀(openCube 1, B.alg.carrier)) := ⟨B.susp.admissible.2.1⟩
  have : Fact (IsCStar ℂ C₀(openCube 1, B'.alg.carrier)) := ⟨B'.susp.admissible.2.1⟩
  let t₁ := (t.sum t).family (Y := openCube 1) hθ B.admissible.2.1 B'.admissible.2.1
    B.susp.alg.action B'.susp.alg.action (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  let t₂ := (t₁.sum t₁).family (Y := openCube 1) hθ₁ B.susp.admissible.2.1
    B'.susp.admissible.2.1 (suspensionAction B.susp.alg.action 1)
    (suspensionAction B'.susp.alg.action 1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hV : t₁.Intertwines (rhoOddCycle c).operator (rhoOddCycle c').operator := by
    intro y
    refine ZeroAtInftyContinuousMap.ext fun x => ?_
    exact rhoProjection_transport θ c c' t h bottEntry x _
  have hF : t₁.Intertwines (rhoOddCycle c).symmetry (rhoOddCycle c').symmetry :=
    t₁.intertwines_sub (t₁.intertwines_add hV (t₁.intertwines_star hV)) t₁.intertwines_one
  refine cls_comp_ofHom_of_transport (rhoOddCycle c).suspensionCycle
    (rhoOddCycle c').suspensionCycle (suspendedHom θ hθ) t₂ (fun a y => ?_) (fun y => ?_)
    (fun y => ?_) (suspendedOperator_selfAdjoint (rhoOddCycle c).toSymmetric)
    (suspendedOperator_selfAdjoint (rhoOddCycle c').toSymmetric)
    (isometry_suspendedHom θ hθ)
  · refine ZeroAtInftyContinuousMap.ext fun s => SumSpace.ext ?_ ?_
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      exact map_smul (t.sum t).map _ _
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      exact map_smul (t.sum t).map _ _
  · refine ZeroAtInftyContinuousMap.ext fun s => SumSpace.ext ?_ ?_
    · rfl
    · exact map_neg t₁.map _
  · have hR : (t₁.sum t₁).Intertwines
        (pairReal (rhoOddCycle c).target.module.hilbert (rhoOddCycle c).symmetry)
        (pairReal (rhoOddCycle c').target.module.hilbert (rhoOddCycle c').symmetry) :=
      fun z => SumSpace.ext (hF z.2) (hF z.1)
    have hI : (t₁.sum t₁).Intertwines (pairImag (rhoOddCycle c).target.module.hilbert)
        (pairImag (rhoOddCycle c').target.module.hilbert) := fun z => by
      refine SumSpace.ext ?_ ?_
      · exact map_smul t₁.map Complex.I z.2
      · change t₁.map (Complex.I • -z.1) = Complex.I • -t₁.map z.1
        rw [map_smul, map_neg]
    refine ZeroAtInftyContinuousMap.ext fun s => ?_
    exact (t₁.sum t₁).intertwines_add ((t₁.sum t₁).intertwines_smul (cosineWeight s) hR)
      ((t₁.sum t₁).intertwines_smul (sineWeight s) hI) _

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

variable (B) in
def selfObj : HilbertObj B where
  module := selfEquivariantModule B.alg.action
  continuous := selfEquivariantContinuous B
  separable := B.admissible.2.2

def selfTransport (hb : Function.Bijective θ.toHom) :
    Transport θ.toHom (selfObj B).module (selfObj B').module where
  map := LinearEquiv.ofBijective
    { toFun := fun a : B.alg.carrier => θ.toHom a
      map_add' := map_add θ.toHom
      map_smul' := map_smul θ.toHom } hb
  inner (x y : B.alg.carrier) := by
    change star (θ.toHom x) * θ.toHom y = θ.toHom (star x * y)
    rw [map_mul, map_star]
  right (b x : B.alg.carrier) := by
    change θ.toHom (x * b) = θ.toHom x * θ.toHom b
    exact map_mul θ.toHom x b
  action g (x : B.alg.carrier) := θ.equivariant g x

theorem selfTransport_intertwines (hb : Function.Bijective θ.toHom) (b : B.alg.carrier) :
    (selfTransport θ hb).Intertwines
      ((selfObj B).compactsInclusion ((selfCompactHom B).toHom b))
      ((selfObj B').compactsInclusion ((selfCompactHom B').toHom (θ.toHom b))) :=
  fun x : B.alg.carrier => map_mul θ.toHom b x

end Bost.Asymptotic
