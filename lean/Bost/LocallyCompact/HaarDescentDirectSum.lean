module

public import Bost.LocallyCompact.HaarRegularMeasure

public import Bost.LocallyCompact.HaarDirectSumPairing
public import Bost.LocallyCompact.HaarCanonicalDescentFormulas
public import Bost.Analytic.DenseHilbertModuleIntertwines
public import Bost.LocallyCompact.KasparovCycleEquiv

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.ContinuousKasparovCycle

open LocallyCompact EquivariantHilbertModule

variable {G A B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}
    [α.PreservesStar] [α.StronglyContinuous] [β.PreservesStar] [β.StronglyContinuous]
    (c d : ContinuousKasparovCycle α β)
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local instance : μ.Regular := Bost.LocallyCompact.haarRegularOfSecondCountable μ


attribute [local instance] cstarRing_starSubalgebra

local notation "E" => c.E
local notation "F" => d.E
local notation "S" => c.diagonalCycle d
local notation "D" => ContinuousKasparovCycle.E (S)
local notation "X" => HilbertModule.V c.E.hilbert
local notation "Y" => HilbertModule.V d.E.hilbert
local notation "Z" => HilbertModule.V (EquivariantHilbertModule.hilbert (D))
local notation "C" => WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := X × Y)
local notation "P₁" => haarDirectSumFirst (E) (F) μ
local notation "P₂" => haarDirectSumSecond (E) (F) μ

local instance directSumLeftStronglyContinuous : (E).StronglyContinuous := c.continuous_module
local instance directSumRightStronglyContinuous : (F).StronglyContinuous := d.continuous_module
local instance directSumStronglyContinuous : (D).StronglyContinuous := (S).continuous_module
local instance realDirectSumFirst : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance realDirectSumSecond : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
local instance realDirectSum : NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z
local instance scalarDirectSumFirst : IsScalarTower ℝ ℂ X :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance scalarDirectSumSecond : IsScalarTower ℝ ℂ Y :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance scalarDirectSum : IsScalarTower ℝ ℂ Z :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem haarL1Left_diagonalFirst (a : HaarCrossedProduct α μ) (x : Lp Z 1 μ) :
    (P₁) ((S).haarL1Left μ a x)=c.haarL1Left μ a ((P₁) x) := by
  let L := (ContinuousLinearMap.fst ℂ X Y).comp (C).toContinuousLinearMap
  apply Lp.ext
  filter_upwards [(E).haarDirectSumFirst_ae (F) μ ((S).haarL1Left μ a x),
    (S).haarL1Left_ae μ a x,c.haarL1Left_ae μ a ((P₁) x),
    ((S).integrable_haarLeftKernel μ a.integrable (L1.integrable_coeFn x)).prod_left_ae]
    with k h₁ h₂ h₃ hInt
  rw [h₁,h₂,h₃]
  change L (∫ g, (S).haarLeftKernel a x (g,k) ∂μ)=
    ∫ g, c.haarLeftKernel a ((P₁) x) (g,k) ∂μ
  rw [← L.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [((quasiMeasurePreserving_mul_right μ k).comp (quasiMeasurePreserving_inv μ)).ae
    ((E).haarDirectSumFirst_ae (F) μ x)] with g hg
  change c.representation (a g) ((E).act g (((C) (x (g⁻¹*k))).1)) =
    c.representation (a g) ((E).act g ((P₁) x (g⁻¹*k)))
  rw [hg]

theorem haarL1Left_diagonalSecond (a : HaarCrossedProduct α μ) (x : Lp Z 1 μ) :
    (P₂) ((S).haarL1Left μ a x)=d.haarL1Left μ a ((P₂) x) := by
  let L := (ContinuousLinearMap.snd ℂ X Y).comp (C).toContinuousLinearMap
  apply Lp.ext
  filter_upwards [(E).haarDirectSumSecond_ae (F) μ ((S).haarL1Left μ a x),
    (S).haarL1Left_ae μ a x,d.haarL1Left_ae μ a ((P₂) x),
    ((S).integrable_haarLeftKernel μ a.integrable (L1.integrable_coeFn x)).prod_left_ae]
    with k h₁ h₂ h₃ hInt
  rw [h₁,h₂,h₃]
  change L (∫ g, (S).haarLeftKernel a x (g,k) ∂μ)=
    ∫ g, d.haarLeftKernel a ((P₂) x) (g,k) ∂μ
  rw [← L.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [((quasiMeasurePreserving_mul_right μ k).comp (quasiMeasurePreserving_inv μ)).ae
    ((E).haarDirectSumSecond_ae (F) μ x)] with g hg
  change d.representation (a g) ((F).act g (((C) (x (g⁻¹*k))).2)) =
    d.representation (a g) ((F).act g ((P₂) x (g⁻¹*k)))
  rw [hg]

theorem averageOperatorL1_diagonal (w : Lp ℝ 1 μ) (T : X →L[ℂ] X) (R : Y →L[ℂ] Y) :
    (D).averageOperatorL1 μ ((E).hilbert.diagonalOperator (F).hilbert T R) w=
      (E).hilbert.diagonalOperator (F).hilbert ((E).averageOperatorL1 μ T w)
        ((F).averageOperatorL1 μ R w) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (C).injective
  apply Prod.ext
  · let P := ((ContinuousLinearMap.fst ℂ X Y).comp (C).toContinuousLinearMap).restrictScalars ℝ
    change P (∫ g, w g • (D).translateMap g ((E).hilbert.diagonalOperator (F).hilbert T R) x ∂μ)=
      ∫ g, w g • (E).translateMap g T ((C) x).1 ∂μ
    rw [← P.integral_comp_comm ((D).integrable_weighted_orbit μ _ (L1.integrable_coeFn w) x)]
    apply integral_congr_ae
    refine ae_of_all _ fun g => ?_
    rw [P.map_smul]
    change w g • ((C) ((D).translateMap g ((E).hilbert.diagonalOperator (F).hilbert T R) x)).1=
      w g • (E).translateMap g T ((C) x).1
    have he := (E).translateMap_diagonalOperator (F) g T R
    exact congrArg (fun L : Z →L[ℂ] Z => w g • ((C) (L x)).1) he
  · let P := ((ContinuousLinearMap.snd ℂ X Y).comp (C).toContinuousLinearMap).restrictScalars ℝ
    change P (∫ g, w g • (D).translateMap g ((E).hilbert.diagonalOperator (F).hilbert T R) x ∂μ)=
      ∫ g, w g • (F).translateMap g R ((C) x).2 ∂μ
    rw [← P.integral_comp_comm ((D).integrable_weighted_orbit μ _ (L1.integrable_coeFn w) x)]
    apply integral_congr_ae
    refine ae_of_all _ fun g => ?_
    rw [P.map_smul]
    change w g • ((C) ((D).translateMap g ((E).hilbert.diagonalOperator (F).hilbert T R) x)).2=
      w g • (F).translateMap g R ((C) x).2
    have he := (E).translateMap_diagonalOperator (F) g T R
    exact congrArg (fun L : Z →L[ℂ] Z => w g • ((C) (L x)).2) he

theorem haarSmoothedCycle_diagonal_operator (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    ((S).haarSmoothedCycle μ w hw).operator.val=
      (E).hilbert.diagonalOperator (F).hilbert (c.haarSmoothedCycle μ w hw).operator.val
        (d.haarSmoothedCycle μ w hw).operator.val :=
  c.averageOperatorL1_diagonal d μ w c.operator.val d.operator.val

private theorem eq_of_cycleData (u v : ContinuousKasparovCycle α β)
    (hE : u.E=v.E) (hG : HEq u.grading v.grading)
    (hR : HEq u.representation v.representation) (hF : HEq u.operator v.operator) : u=v := by
  rcases u with ⟨u,hu₁,hu₂,hu₃,hu₄⟩
  rcases v with ⟨v,hv₁,hv₂,hv₃,hv₄⟩
  have h : u=v := by
    cases u
    cases v
    dsimp at hE hG hR hF
    cases hE
    cases eq_of_heq hG
    cases eq_of_heq hR
    cases eq_of_heq hF
    rfl
  subst v
  rfl

theorem haarSmoothedCycle_diagonal (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    (S).haarSmoothedCycle μ w hw=
      (c.haarSmoothedCycle μ w hw).diagonalCycle (d.haarSmoothedCycle μ w hw) := by
  apply eq_of_cycleData _ _ rfl (heq_of_eq rfl) (heq_of_eq rfl)
  exact heq_of_eq (Subtype.ext (c.haarSmoothedCycle_diagonal_operator d μ w hw))


    (hc : Continuous fun g : G => (E).translate g c.operator)
    (hd : Continuous fun g : G => (F).translate g d.operator)
    (hs : Continuous fun g : G => (D).translate g (S).operator)

local notation "Aᵣ" => UniversalReducedHaarCrossedProduct α μ
local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local notation "C₀" => c.haarUniversalOrdinaryKasparovCycle μ hc
local notation "C₁" => d.haarUniversalOrdinaryKasparovCycle μ hd
local notation "C₂" => haarUniversalOrdinaryKasparovCycle (S) μ hs
local notation "Dᵣ" => haarCanonicalRectangularModule (D) μ
local notation "Eᵣ" => haarCanonicalRectangularModule (E) μ
local notation "Fᵣ" => haarCanonicalRectangularModule (F) μ
local notation "J" => haarCanonicalRectangularVector (D) μ
local notation "J₀" => haarCanonicalRectangularVector (E) μ
local notation "J₁" => haarCanonicalRectangularVector (F) μ
local notation "U" => haarReducedDirectSumEquiv (E) (F) μ

local instance reducedACStar : NonUnitalCStarAlgebra ↥(Aᵣ) := universalReducedHaarCStarAlgebra α μ
local instance reducedBCStar : NonUnitalCStarAlgebra ↥(Bᵣ) := universalReducedHaarCStarAlgebra β μ
local instance reducedOrder : PartialOrder ↥(Bᵣ) := CStarAlgebra.spectralOrder _
local instance reducedStarOrder : StarOrderedRing ↥(Bᵣ) := CStarAlgebra.spectralOrderedRing _

private theorem haarReducedDirectSum_intertwines
    (p : (Dᵣ).V →L[ℂ] (Dᵣ).V) (q : (Eᵣ).V →L[ℂ] (Eᵣ).V) (r : (Fᵣ).V →L[ℂ] (Fᵣ).V)
    (p₁ : Lp Z 1 μ → Lp Z 1 μ) (q₁ : Lp X 1 μ → Lp X 1 μ) (r₁ : Lp Y 1 μ → Lp Y 1 μ)
    (hp : ∀ x, p ((J) x)=(J) (p₁ x)) (hq : ∀ x, q ((J₀) x)=(J₀) (q₁ x))
    (hr : ∀ x, r ((J₁) x)=(J₁) (r₁ x))
    (h₀ : ∀ x, (P₁) (p₁ x)=q₁ ((P₁) x)) (h₁ : ∀ x, (P₂) (p₁ x)=r₁ ((P₂) x))
    (x : (Dᵣ).V) :
    (U) (p x)=(Eᵣ).diagonalOperator (Fᵣ) q r ((U) x) := by
  refine intertwines_of_denseRange (J) ((D).denseRange_haarCanonicalRectangularVector μ)
    (U).toLinearIsometry.toContinuousLinearMap p ((Eᵣ).diagonalOperator (Fᵣ) q r) ?_ x
  intro y
  change (U) (p ((J) y))=(Eᵣ).diagonalOperator (Fᵣ) q r ((U) ((J) y))
  rw [hp,(E).haarReducedDirectSumEquiv_apply (F) μ,(E).haarReducedDirectSumEquiv_apply (F) μ]
  apply ((Eᵣ).directSumCoordinates (Fᵣ)).injective
  change ((J₀) ((P₁) (p₁ y)),(J₁) ((P₂) (p₁ y)))=
    (q ((J₀) ((P₁) y)),r ((J₁) ((P₂) y)))
  rw [h₀,h₁,hq,hr]

theorem haarOrdinaryDescent_diagonal_operator (x : (Dᵣ).V) :
    (U) ((C₂).operator.val x) =
      (Eᵣ).diagonalOperator (Fᵣ) (C₀).operator.val (C₁).operator.val ((U) x) :=
  haarReducedDirectSum_intertwines c d μ _ _ _ _ _ _
    ((S).haarUniversalOrdinaryKasparovCycle_operator_haar μ hs)
    (c.haarUniversalOrdinaryKasparovCycle_operator_haar μ hc)
    (d.haarUniversalOrdinaryKasparovCycle_operator_haar μ hd)
    ((E).haarDirectSumFirst_diagonal (F) μ c.operator.val d.operator.val)
    ((E).haarDirectSumSecond_diagonal (F) μ c.operator.val d.operator.val) x

theorem haarOrdinaryDescent_diagonal_grading (x : (Dᵣ).V) :
    (U) ((C₂).grading.val x) =
      (Eᵣ).diagonalOperator (Fᵣ) (C₀).grading.val (C₁).grading.val ((U) x) :=
  haarReducedDirectSum_intertwines c d μ _ _ _ _ _ _
    ((S).haarUniversalOrdinaryKasparovCycle_grading_haar μ hs)
    (c.haarUniversalOrdinaryKasparovCycle_grading_haar μ hc)
    (d.haarUniversalOrdinaryKasparovCycle_grading_haar μ hd)
    ((E).haarDirectSumFirst_diagonal (F) μ c.grading.val d.grading.val)
    ((E).haarDirectSumSecond_diagonal (F) μ c.grading.val d.grading.val) x

theorem haarOrdinaryDescent_diagonal_representation (a : Aᵣ) (x : (Dᵣ).V) :
    (U) ((C₂).representation a x)=
      (Eᵣ).diagonalOperator (Fᵣ) ((C₀).representation a) ((C₁).representation a) ((U) x) := by
  have hC₀ : Continuous ((C₀).representation) := AddMonoidHomClass.continuous_of_bound _ 1
    (fun a => ((C₀).representation_bound a).trans_eq (one_mul _).symm)
  have hC₁ : Continuous ((C₁).representation) := AddMonoidHomClass.continuous_of_bound _ 1
    (fun a => ((C₁).representation_bound a).trans_eq (one_mul _).symm)
  have hC₂ : Continuous ((C₂).representation) := AddMonoidHomClass.continuous_of_bound _ 1
    (fun a => ((C₂).representation_bound a).trans_eq (one_mul _).symm)
  have hL : Continuous (fun a : Aᵣ => (U) ((C₂).representation a x)) :=
    (U).continuous.comp (hC₂.clm_apply continuous_const)
  have hD := ((Eᵣ).diagonalOperatorCLM (Fᵣ)).continuous.comp (hC₀.prodMk hC₁)
  have hR : Continuous fun a : Aᵣ =>
      (Eᵣ).diagonalOperator (Fᵣ) ((C₀).representation a) ((C₁).representation a) ((U) x) :=
    hD.clm_apply continuous_const
  refine (denseRange_universalRegularHaarComparison α μ).induction_on a (isClosed_eq hL hR) ?_
  intro f
  exact haarReducedDirectSum_intertwines c d μ _ _ _ _ _ _
    ((S).haarUniversalOrdinaryKasparovCycle_representation_haar μ hs f)
    (c.haarUniversalOrdinaryKasparovCycle_representation_haar μ hc f)
    (d.haarUniversalOrdinaryKasparovCycle_representation_haar μ hd f)
    (c.haarL1Left_diagonalFirst d μ f) (c.haarL1Left_diagonalSecond d μ f) x

def haarOrdinaryDescent_diagonal_equiv [SeparableSpace ↥(Bᵣ)] :
    KasparovCycleEquiv (C₂) ((C₀).diagonalCycle (C₁)) where
  map := (U).toContinuousLinearEquiv
  right := (E).haarReducedDirectSumEquiv_right (F) μ
  inner := (E).haarReducedDirectSumEquiv_inner (F) μ
  action g x := by
    have hg : g = 1 := Subsingleton.elim _ _
    rw [hg,(C₂).E.act_one,((C₀).diagonalCycle (C₁)).E.act_one]
  grading := c.haarOrdinaryDescent_diagonal_grading d μ hc hd hs
  representation := c.haarOrdinaryDescent_diagonal_representation d μ hc hd hs
  operator := c.haarOrdinaryDescent_diagonal_operator d μ hc hd hs

end Bost.Analytic.ContinuousKasparovCycle
