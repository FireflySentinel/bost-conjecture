module

public import Bost.Analytic.KasparovVanishingPathModule
public import Bost.LocallyCompact.KasparovUnitization
public import Bost.LocallyCompact.KasparovZeroCycle

@[expose] public section


noncomputable section
open scoped unitInterval
open TopologicalSpace

namespace Bost.Analytic.ContinuousKasparovCycle

universe w

variable {G A B : Type*} [Group G] [TopologicalSpace G]
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    (c : ContinuousKasparovCycle α β) (hc : KasparovCycle.Degenerate c.toKasparovCycle)

local instance pathStarOrder : StarOrderedRing C(I,B) :=
  pathCoefficientsPointwiseStarOrdered

local notation "M" => c.E.hilbert
local notation "W" => Analytic.HilbertModule.vanishingPathHilbertModule M
local notation "E₁" => c.E.vanishingPathEquivariantModule
local notation "Φ" => Analytic.HilbertModule.vanishingPathAdjointableHom M
local notation "Γ" => (Φ) c.grading
local notation "F" => (Φ) c.operator


def vanishingPathRepresentation : A →⋆ₙₐ[ℂ] (W).adjointable :=
  (Φ).toNonUnitalStarAlgHom.comp c.toKasparovCycle.adjointableRepresentation

local notation "π" => c.vanishingPathRepresentation

include hc

omit [SeparableSpace B] in
theorem vanishingPath_commutes (a : A) :
    (F).val*((π) a).val=((π) a).val*(F).val := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  change c.operator.val (c.representation a (x.val t)) = c.representation a (c.operator.val (x.val t))
  exact DFunLike.congr_fun (hc.1 a) (x.val t)

omit [SeparableSpace B] in
theorem vanishingPath_square (a : A) :
    ((F).val*(F).val-1)*((π) a).val=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact DFunLike.congr_fun (hc.2.1 a) (x.val t)

omit [SeparableSpace B] in
theorem vanishingPath_adjoint (a : A) :
    ((F).val-(star (F)).val)*((π) a).val=0 := by
  rw [← map_star (Φ)]
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact DFunLike.congr_fun (hc.2.2.1 a) (x.val t)

omit [SeparableSpace B] in
theorem vanishingPath_equivariance (g : G) (a : A) :
    ((E₁).translateMap g (F).val-(F).val)*((π) a).val=0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  exact DFunLike.congr_fun (hc.2.2.2 g a) (x.val t)

def degenerateVanishingPath : ContinuousKasparovCycle α (sectionAction (J := I) β) where
  toKasparovCycle :=
    { E := (E₁)
      countablyGenerated := (M).vanishingPath_countablyGenerated c.countablyGenerated
      grading := (Γ)
      grading_star := (map_star (Φ) c.grading).symm.trans (congrArg (Φ) c.grading_star)
      grading_square := (map_mul (Φ) c.grading c.grading).symm.trans
        ((congrArg (Φ) c.grading_square).trans (map_one (Φ)))
      grading_equivariant := fun g => by
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        exact DFunLike.congr_fun (congrArg Subtype.val (c.grading_equivariant g)) (x.val t)
      representation := (W).adjointable.val.toNonUnitalAlgHom.comp (π).toNonUnitalAlgHom
      representation_star := fun a => by
        change (W).IsAdjoint ((π) a).val ((π) (star a)).val
        rw [map_star]
        exact (W).isAdjoint_star ((π) a)
      representation_bound := NonUnitalStarAlgHom.norm_apply_le (π)
      representation_even := fun a => by
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        exact DFunLike.congr_fun (c.representation_even a) (x.val t)
      representation_equivariant := fun g a => by
        apply ContinuousLinearMap.ext
        intro x
        apply Subtype.ext
        apply ContinuousMap.ext
        intro t
        exact DFunLike.congr_fun (c.representation_equivariant g a) (x.val t)
      operator := (F)
      operator_odd := by rw [← map_mul (Φ),c.operator_odd,map_neg,map_mul]
      compact_commutator := fun a => by
        change (F).val*((π) a).val-((π) a).val*(F).val ∈ (W).compactOperators
        rw [c.vanishingPath_commutes hc a,sub_self]
        exact (W).compactOperators.zero_mem
      compact_square := fun a => (c.vanishingPath_square hc a).symm ▸ (W).compactOperators.zero_mem
      compact_adjoint := fun a => (c.vanishingPath_adjoint hc a).symm ▸ (W).compactOperators.zero_mem
      compact_equivariance := fun g a => (c.vanishingPath_equivariance hc g a).symm ▸ (W).compactOperators.zero_mem }
  continuous_domain := c.continuous_domain
  continuous_codomain := by
    let : β.StronglyContinuous := c.continuous_codomain
    constructor
    intro b
    let f : C(G × I,B) := ⟨fun p => β p.1 (b p.2),
      β.continuous_uncurry.comp (continuous_fst.prodMk (b.continuous.comp continuous_snd))⟩
    exact f.curry.continuous
  continuous_module := by
    let : c.E.StronglyContinuous := c.continuous_module
    exact inferInstanceAs (E₁).StronglyContinuous
  continuous_equivariance_defect a := continuous_const.congr (fun g => (c.vanishingPath_equivariance hc g a).symm)

def degenerateVanishingPathStart :
    KasparovFiberEvaluation (c.degenerateVanishingPath hc).toKasparovCycle 0 c.toKasparovCycle where
  map := (M).vanishingPathEvaluation
  dense := (M).vanishingPathEvaluation_surjective.denseRange
  right _ _ := rfl
  inner _ _ := rfl
  action _ _ := rfl
  grading _ := rfl
  representation _ _ := rfl
  operator _ := rfl

def degenerateVanishingPathFinish :
    KasparovFiberEvaluation (c.degenerateVanishingPath hc).toKasparovCycle 1
      (KasparovCycle.zeroCycle α β) where
  map := 0
  dense := fun y => subset_closure ⟨0,@Subsingleton.elim PUnit inferInstance _ y⟩
  right _ _ := @Subsingleton.elim PUnit inferInstance _ _
  inner x y := by
    change 0=(M).inner (x.val 1) (y.val 1)
    rw [((M).mem_vanishingPathVectors _).1 x.property,(M).inner_zero_left]
  action _ _ := @Subsingleton.elim PUnit inferInstance _ _
  grading _ := @Subsingleton.elim PUnit inferInstance _ _
  representation _ _ := @Subsingleton.elim PUnit inferInstance _ _
  operator _ := @Subsingleton.elim PUnit inferInstance _ _

def degenerateHomotopyZero [α.StronglyContinuous] [β.StronglyContinuous] :
    ContinuousKasparovHomotopy c (ContinuousKasparovCycle.zeroCycle α β) :=
  ⟨c.degenerateVanishingPath hc,c.degenerateVanishingPathStart hc,c.degenerateVanishingPathFinish hc⟩

end Bost.Analytic.ContinuousKasparovCycle
