module

public import Bost.LocallyCompact.HaarComplexification

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Complex

namespace Bost.Criterion.Haar

open LocallyCompact Analytic KTheory KK.Existence KK.Complexify


universe u

variable {G : Type*} {A B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℝ A] [StarRing A] [CompleteSpace A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℝ G A} {β : IsometricAction ℂ G B}
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  (R : RealForm A B)

local notation "X" => HaarCrossedProduct α μ
local notation "Y" => HaarCrossedProduct β μ
local notation "E" => HaarComplexification.equiv α β μ R

def haarRealInclude (a : X) : Y := (E).symm (Cplx.incl a)

theorem haarRealInclude_re (a : X) : (E (haarRealInclude (β := β) μ R a)).re = a := by
  rw [haarRealInclude,ContinuousLinearEquiv.apply_symm_apply,Cplx.incl_re]

theorem haarRealInclude_im (a : X) : (E (haarRealInclude (β := β) μ R a)).im = 0 := by
  rw [haarRealInclude,ContinuousLinearEquiv.apply_symm_apply,Cplx.incl_im]

theorem haarRealInclude_ae (a : X) : (haarRealInclude (β := β) μ R a : G → B) =ᵐ[μ] fun g => R.ι (a g) := by
  let b := haarRealInclude (β := β) μ R a
  have hr := HaarComplexification.re_ae (α := α) μ R b
  rw [haarRealInclude_re] at hr
  have hi := HaarComplexification.im_ae (α := α) μ R b
  rw [haarRealInclude_im] at hi
  filter_upwards [hr,hi,Lp.coeFn_zero A 1 μ] with g h₁ h₂ h₃
  have hRe : R.re (b g) = a g := h₁.symm
  have hIm : R.im (b g) = 0 := h₂.symm.trans h₃
  change b g = R.ι (a g)
  rw [← R.decompose (b g),hRe,hIm,map_zero,smul_zero,add_zero]

theorem haarRealInclude_decompose (b : Y) :
    haarRealInclude (β := β) μ R (E b).re + I • haarRealInclude (β := β) μ R (E b).im = b := by
  apply (E).injective
  rw [map_add,HaarComplexification.equiv_smul,haarRealInclude,ContinuousLinearEquiv.apply_symm_apply,
    haarRealInclude,ContinuousLinearEquiv.apply_symm_apply]
  exact Cplx.incl_add_I_smul (E b)

end Bost.Criterion.Haar
