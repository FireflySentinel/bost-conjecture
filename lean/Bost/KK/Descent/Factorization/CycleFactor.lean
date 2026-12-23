module

public import Bost.KK.Descent.Factorization.CycleFactorKernel
public import Bost.KK.Descent.Factorization.EndpointUnitary
public import Bost.KK.Descent.Factorization.ComparisonEndpoints
public import Bost.KK.Descent.Factorization.CycleAlgebraFull
public import Bost.KK.Descent.Factorization.CycleFactorRoof

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "Pj" => cycleCorner c hc
local notation "p" => cycleCornerQuotient c hc
local notation "σ" => cycleCornerSplit c hc
local notation "j" => CornerMultiplier.cornerInclusion (cycleCorner c hc)
local notation "ellCycle" => cls (comparisonCycle c hc)

local instance cycleFactorCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

set_option backward.isDefEq.respectTransparency true

include s in
theorem comparisonCycle_roof : IsRoof ellCycle := by
  have : IsIso (ofHom j) := (Pj).cornerInclusion_isIso (cycleCorner_full c hc s)
  have : IsIso (ofHom (s.cornerData.corner)) := s.cornerData.corner_isIso
  have hm : cls (s.cornerData.moritaCycle)=inv (ofHom (s.cornerData.corner)) :=
    (cancel_epi (ofHom (s.cornerData.corner))).mp
      (s.cornerData.morita_left_inverse.trans (IsIso.hom_inv_id _).symm)
  have h₀ : ofHom σ≫ofHom j≫ellCycle=0 := by
    calc
      _ = ofHom ((σ).comp j)≫ellCycle :=
        (Category.assoc _ _ _).symm.trans (congrArg (fun z => z≫ellCycle) (ofHom_comp σ j).symm)
      _ = ofHom (cycleDiag c hc 0)≫ellCycle :=
        congrArg (fun z => ofHom z≫ellCycle) (cycleDiag_zero c hc).symm
      _ = _ := comparisonZero_class c hc
  let i := Kernel.incl p
  let k := cycleKernelCompact c hc s
  have h₁ : ofHom i≫ofHom j≫ellCycle=ofHom k≫inv (ofHom (s.cornerData.corner)) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z≫ellCycle) (ofHom_comp i j).symm).trans
      ((comparisonKernel_class c hc s).trans (congrArg (fun z => ofHom k≫z) hm)))
  exact roof_of_split_hom p σ (cycleCornerQuotient_split c hc) j (cycleKernelCompact c hc s) s.cornerData.corner ellCycle h₀ h₁

include hc s in
theorem cls_roof_of_even_standard : IsRoof (cls c) := by
  have h : (ofHom (cycleDiag c hc 0)-ofHom (cycleDiag c hc 1)) ≫ ellCycle=cls c := by
    rw [Preadditive.sub_comp,comparisonZero_class c hc,comparisonOne_class c hc,zero_sub,neg_neg]
  rw [← h]
  exact roof_comp (roof_sub (roof_ofHom _) (roof_ofHom _)) (comparisonCycle_roof c hc s)

theorem cls_roof (x : X ⟶ Y) : IsRoof x := by
  obtain ⟨d,rfl⟩ := cls_surjective x
  let e := Uniqueness.saCycle d
  have hs : Uniqueness.IsSA e := Uniqueness.saCycle_isSA d
  have he : cls d=cls e :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy d⟩)
  rw [he,← addEvenStandard_class e]
  exact cls_roof_of_even_standard (addEvenStandard e) (addEvenStandard_SA e hs) (addedEvenStandard e)

end Bost.KK.Factorization
