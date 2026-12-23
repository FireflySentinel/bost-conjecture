module

public import Bost.Analytic.HilbertModuleUnitization
public import Bost.Analytic.HilbertModuleComplete
public import Bost.LocallyCompact.KasparovCycle
public import Bost.LocallyCompact.CStarUnitizationAction
public import Mathlib.Analysis.CStarAlgebra.Hom

@[expose] public section

noncomputable section
open scoped CStarAlgebra

namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] (E : EquivariantHilbertModule β)

def cstarUnitizedModule : EquivariantHilbertModule β.cstarUnitization where
  hilbert := E.hilbert.unitizedHilbertModule
  act := E.act
  act_one := E.act_one
  act_mul := E.act_mul
  act_right g x b := by
    let x₀ : E.hilbert.V := x
    change E.act g (b.fst • x₀ + E.hilbert.right b.snd x₀) =
      (β.cstarUnitization g b).fst • E.act g x₀ +
        E.hilbert.right (β.cstarUnitization g b).snd (E.act g x₀)
    rw [map_add,map_smul,E.act_right,β.cstarUnitization_apply]
  act_inner g x y := by
    let x₀ : E.hilbert.V := x
    let y₀ : E.hilbert.V := y
    change (E.hilbert.inner (E.act g x₀) (E.act g y₀) : Unitization ℂ B) =
      Unitization.starMap (β.starHom g) (E.hilbert.inner x₀ y₀ : Unitization ℂ B)
    exact (congrArg (fun b : B => (b : Unitization ℂ B)) (E.act_inner g x₀ y₀)).trans
      (Unitization.starMap_inr (β.starHom g) (E.hilbert.inner x₀ y₀)).symm

instance [TopologicalSpace G] [E.StronglyContinuous] : E.cstarUnitizedModule.StronglyContinuous :=
  ⟨StronglyContinuous.continuous_orbit (E := E)⟩

end Bost.Analytic.EquivariantHilbertModule

namespace Bost.Analytic.KasparovCycle

variable {G A B : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} (c : KasparovCycle α β)

def adjointableRepresentation : A →⋆ₙₐ[ℂ] c.E.hilbert.adjointable where
  toFun a := ⟨c.representation a,c.representation (star a),c.representation_star a⟩
  map_add' a b := Subtype.ext (map_add c.representation a b)
  map_zero' := Subtype.ext (map_zero c.representation)
  map_mul' a b := Subtype.ext (map_mul c.representation a b)
  map_smul' z a := Subtype.ext (map_smul c.representation z a)
  map_star' a := Subtype.ext ((c.E.hilbert.isAdjoint_star _).unique (c.representation_star a)).symm

def cstarUnitizedRepresentation : Unitization ℂ A →⋆ₐ[ℂ] c.E.hilbert.adjointable :=
  Unitization.starLift c.adjointableRepresentation

theorem cstarUnitizedRepresentation_inr (a : A) :
    (c.cstarUnitizedRepresentation (a : Unitization ℂ A)).val = c.representation a := by
  have h := congrArg (fun f : A →⋆ₙₐ[ℂ] c.E.hilbert.adjointable => (f a).val)
    (Unitization.starLift.symm_apply_apply c.adjointableRepresentation)
  exact h

theorem cstarUnitizedRepresentation_apply (a : Unitization ℂ A) :
    (c.cstarUnitizedRepresentation a).val = a.fst • 1 + c.representation a.snd := by
  change (Unitization.starLift c.adjointableRepresentation a).val = _
  rw [Unitization.starLift_apply]
  rfl

theorem cstarUnitizedRepresentation_equivariant [α.PreservesStar] (g : G) (a : Unitization ℂ A) :
    c.E.translate g (c.cstarUnitizedRepresentation a) =
      c.cstarUnitizedRepresentation (α.cstarUnitization g a) := by
  apply Subtype.ext
  change c.E.translateMap g (c.cstarUnitizedRepresentation a).val = _
  rw [c.cstarUnitizedRepresentation_apply,c.cstarUnitizedRepresentation_apply,
    α.cstarUnitization_apply,map_add,map_smul,c.representation_equivariant]
  have h : c.E.translateMap g (1 : c.E.hilbert.V →L[ℂ] c.E.hilbert.V) = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [c.E.translateMap_apply,_root_.one_apply_eq_self,c.E.act_inv] ; rfl
  rw [h]

end Bost.Analytic.KasparovCycle
