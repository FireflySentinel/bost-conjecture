module

public import Bost.KK.Complexify.Module

@[expose] public noncomputable section

open scoped Classical unitInterval
open Set Topology TopologicalSpace

namespace Bost.KK.Complexify

open Analytic

universe u v w


variable {B C : Type*}
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace ℝ C]
  {B' C' : Type*} [NonUnitalCStarAlgebra B'] [NonUnitalCStarAlgebra C']
  (D : CplxData B B') (F : CplxData C C')
  {M : HilbertModule ℝ B} {N : HilbertModule ℝ C} (T : M.V →L[ℝ] N.V)

local notation "s" => htoProdL (D := D) (M := M)
local notation "t" => htoProdL (D := F) (M := N)

def moduleMap : (hilbert D M).V →L[ℂ] (hilbert F N).V where
  toFun u := hmk (D := F) (T (hre u)) (T (him u))
  map_add' _ _ := hext (by simp) (by simp)
  map_smul' _ _ := hext (by simp) (by simp)
  cont := (t).symm.continuous.comp ((T.prodMap T).continuous.comp (s).continuous)

@[simp] theorem hre_moduleMap (u : (hilbert D M).V) :
    hre (moduleMap D F T u) = T (hre u) := rfl

@[simp] theorem him_moduleMap (u : (hilbert D M).V) :
    him (moduleMap D F T u) = T (him u) := rfl

theorem denseRange_moduleMap (h : DenseRange T) :
    DenseRange (moduleMap D F T) := by
  have hr : DenseRange (Prod.map T T) := h.prodMap h
  have hb := hr.comp (s).surjective.denseRange ((T.prodMap T).continuous)
  exact (t).symm.surjective.denseRange.comp hb (t).symm.continuous

end Bost.KK.Complexify
