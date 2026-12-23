module

public import Bost.Analytic.KasparovCoefficientEquiv
public import Mathlib.Analysis.CStarAlgebra.Spectrum

@[expose] public section

noncomputable section
open Bost.Analytic

namespace Bost.KK.External

def isometricStarEquivOfInverse {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] A) (hf : Function.LeftInverse g f) (hg : Function.RightInverse g f) :
    IsometricStarAlgebraEquiv ℂ A B where
  toLinearIsometryEquiv :=
    { toFun := f
      invFun := g
      left_inv := hf
      right_inv := hg
      map_add' := map_add f
      map_smul' := map_smul f
      norm_map' a := le_antisymm (NonUnitalStarAlgHom.norm_apply_le f a)
        ((congrArg norm (hf a)).ge.trans (NonUnitalStarAlgHom.norm_apply_le g (f a))) }
  map_mul := map_mul f
  map_star := map_star f

end Bost.KK.External
