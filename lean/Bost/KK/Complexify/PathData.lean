module

public import Bost.KK.Complexify.Data
public import Bost.KK.Existence.RealForm
public import Bost.Analytic.KasparovPathAction
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap

@[expose] public noncomputable section

open scoped Classical unitInterval
open Set Topology TopologicalSpace

namespace Bost.KK.Complexify

open Analytic Existence

universe u v w


variable {G : Type v} [Group G]
  {B : Type u} [NonUnitalNormedRing B] [StarRing B] [NormedSpace ℝ B]
  {B' : Type u} [NonUnitalCStarAlgebra B']
  (R : RealForm B B')

def asData : CplxData B B' where
  j := AddMonoidHom.mk' R.ι (map_add R.ι)
  re := R.re.toLinearMap.toAddMonoidHom
  im := R.im.toLinearMap.toAddMonoidHom
  j_smul := R.ι_smul
  j_mul := map_mul R.ι
  j_star := map_star R.ι
  re_mk := R.re_mk
  im_mk := R.im_mk
  mk_re_im := R.decompose
  norm_j := R.norm_ι
  norm_conj x := by
    change ‖R.ι (R.re x) - Complex.I • R.ι (R.im x)‖ = ‖x‖
    simpa only [map_neg, smul_neg, sub_eq_add_neg] using R.norm_conj x

def along {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : E →+ F) (hf : Continuous f) : C(I,E) →+ C(I,F) :=
  AddMonoidHom.mk' (fun p => ⟨fun t => f (p t),hf.comp p.continuous⟩)
    (fun p q => ContinuousMap.ext fun t => map_add f (p t) (q t))

theorem norm_path {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {p : C(I,E)} {q : C(I,F)} (h : ∀ t, ‖p t‖ = ‖q t‖) : ‖p‖ = ‖q‖ := by
  exact le_antisymm ((p.norm_le (norm_nonneg q)).mpr fun t => (h t).trans_le (q.norm_coe_le_norm t))
    ((q.norm_le (norm_nonneg p)).mpr fun t => (h t).symm.trans_le (p.norm_coe_le_norm t))

variable [ContinuousStar B]

def pathData : CplxData C(I,B) C(I,B') where
  j := along (asData R).j (AddMonoidHomClass.isometry_of_norm _ R.norm_ι).continuous
  re := along (asData R).re R.re.continuous
  im := along (asData R).im R.im.continuous
  j_smul r b := ContinuousMap.ext fun t => R.ι_smul r (b t)
  j_mul b c := ContinuousMap.ext fun t => map_mul R.ι (b t) (c t)
  j_star b := ContinuousMap.ext fun t => map_star R.ι (b t)
  re_mk a b := ContinuousMap.ext fun t => R.re_mk (a t) (b t)
  im_mk a b := ContinuousMap.ext fun t => R.im_mk (a t) (b t)
  mk_re_im z := ContinuousMap.ext fun t => R.decompose (z t)
  norm_j b := norm_path fun t => R.norm_ι (b t)
  norm_conj z := norm_path fun t => (asData R).norm_conj (z t)

end Bost.KK.Complexify
