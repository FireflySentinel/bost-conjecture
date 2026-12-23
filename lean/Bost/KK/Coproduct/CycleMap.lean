module

public import Bost.KK.Coproduct.Map

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact Gluing

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)


variable {Z : Obj.{u} 𝕜 G} [Fact (IsCStar 𝕜 Z.alg.carrier)] (d : ∀ i, (X i).Cycle Z)
  {f : EquivHom Y Z} (L : ∀ i, CycleMap f (c i) (d i))
local notation "N" => carriers d
local notation "V" => moduleSum N
local notation "D" => equivariant (modules d)
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

variable (hc : ∀ i, ‖(c i).operator‖ ≤ 1) (hd : ∀ i, ‖(d i).operator‖ ≤ 1)

local notation "U" => summed c d L

def cycleMap : CycleMap f (cycle c zero_le_one hc) (cycle d zero_le_one hd) where
  map := U
  right b x := by
    have he : (U).comp ((H).right b) = ((V).right (f.toHom b)).comp U := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, right_inj,
        summed_inj, summed_inj, right_inj, (L i).right]
    exact DFunLike.congr_fun he x
  inner := summed_inner c d L
  action g x := by
    have he : (U).comp (actionMap (modules c) g) = (actionMap (modules d) g).comp U := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, actionMap_inj,
        summed_inj, summed_inj, actionMap_inj]
      exact congrArg (inj N i) ((L i).action g y)
    exact DFunLike.congr_fun he x
  grading x := by
    have he : (U).comp (grade c).val = (grade d).val.comp U := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, grade_inj,
        summed_inj, summed_inj, grade_inj, (L i).grading]
    exact DFunLike.congr_fun he x
  rep a x := by
    have he : (U).comp (representation c a) = (representation d a).comp U := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, representation_inj,
        summed_inj, summed_inj, representation_inj, (L i).rep]
    exact DFunLike.congr_fun he x
  operator x := by
    have he : (U).comp (op c zero_le_one hc).val = (op d zero_le_one hd).val.comp U := by
      apply ext M
      intro i y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, op_inj,
        summed_inj, summed_inj, op_inj, (L i).operator]
    exact DFunLike.congr_fun he x

end Bost.KK.Coproduct
