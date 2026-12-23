module

public import Bost.Criterion.Haar.Basis
public import Bost.Criterion.Haar.Inner

@[expose] public noncomputable section
open CategoryTheory
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic

universe u v

open Universal ContinuousLinearMap

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (V : GHilbertSpace 𝕜 G) (X : Obj.{u} 𝕜 G)

set_option backward.isDefEq.respectTransparency false

local notation "B" => X.alg.carrier
local notation "M" => hilb (𝕜 := 𝕜) B V.H
local notation "E" => stabilizationModule V X
local notation "K" => compact (E)

local notation "H₁" => {z : V.H // ‖z‖ = 1}
local notation "T" => tmul (𝕜 := 𝕜) B V.H

open scoped InnerProductSpace

variable {ι : Type*} (b : HilbertBasis ι 𝕜 V.H)

local notation "R" => unitaryCLM V X
local notation "P" => actionCLM (trivialV V) X
local notation "S" => actionCLM V X
local notation "d" => annihilate V X

variable (hV : ∀ g, V.U g V.unit = V.unit)

include hV in
theorem fixed_contract (g : G) (x : (M).V) : (d) ((R) g x) = (d) x := by
  have h (y : (M).V) : (d) ((S) g y) = X.alg.action g ((d) y) :=
    annihilate_equivariant V X hV g y
  have ht : (d) ((P) g⁻¹ x) = X.alg.action g⁻¹ ((d) x) :=
    annihilate_equivariant (trivialV V) X (fun _ => rfl) g⁻¹ x
  rw [unitaryCLM, mul_apply_eq_comp,h,ht,← X.alg.action.mul_apply,mul_inv_cancel,X.alg.action.one_apply]

def basePoint : H₁ := ⟨V.unit,V.norm_unit⟩

abbrev cornerHom (hV : ∀ g, V.U g V.unit = V.unit) : EquivHom X (@Universal.compactObj 𝕜 _ G _ _ X (stabilizationModule V X)
    (moduleContinuous V X) (moduleSeparable V X)) := (stabilizationData V X hV).corner

theorem corner_apply (a : B) (x : (M).V) :
    ((cornerHom V X hV).toHom a).val.val x = create V X (a * (d) x) := rfl

variable [IsTopologicalGroup G]

theorem inner_corner (g : G) (a : B) :
    (innerUntwisting V X).transform g ((cornerHom V X hV).toHom a) =
      elementary V X (basePoint V) (basePoint V) a := by
  apply Subtype.ext
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change ((cornerHom V X hV).toHom a).val.val ((R) g x) = create V X (a * (d) x)
  rw [corner_apply, fixed_contract V X hV]

theorem basis_corner (p : ι) (hp : b p = V.unit) (g : G) (a : B) :
    (innerUntwisting V X).transform g ((cornerHom V X hV).toHom a) =
      (basisFamily V X b).includeEntry p p a := by
  have he : dir V b p = basePoint V := Subtype.ext hp
  have h := (inner_corner V X hV g a).trans (congrArg (fun z => elementary V X z z a) he.symm)
  exact h

end Bost.Criterion.Haar
