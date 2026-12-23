module

public import Bost.LocallyCompact.HaarCanonicalLinkingModule
public import Bost.LocallyCompact.KasparovDirectSum
public import Bost.Analytic.DenseHilbertModuleEvaluation

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure ContinuousLinearMap

namespace Bost.Analytic.HilbertModule

variable {B₀ : Type*} [NonUnitalCStarAlgebra B₀] [PartialOrder B₀] [StarOrderedRing B₀]
    (M N : HilbertModule ℂ B₀)

theorem fromCoordinatesCLM_surjective : Function.Surjective (M.fromCoordinatesCLM N) :=
  (M.directSumCoordinates N).symm.surjective

theorem directSum_inner_fromCoordinates (p q : M.V × N.V) :
    (M.directSum N).inner (M.fromCoordinatesCLM N p) (M.fromCoordinatesCLM N q) =
      M.inner p.1 q.1 + N.inner p.2 q.2 := rfl

end Bost.Analytic.HilbertModule

namespace Bost.Analytic.EquivariantHilbertModule

open LocallyCompact

variable {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {β : IsometricAction ℂ G B} [β.PreservesStar] [β.StronglyContinuous]
    (E F : EquivariantHilbertModule β) [E.StronglyContinuous] [F.StronglyContinuous]
    (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]

local notation "D" => HilbertModule.directSumEquivariant E F
local notation "X" => E.hilbert.V
local notation "Y" => F.hilbert.V
local notation "Z" => HilbertModule.V (EquivariantHilbertModule.hilbert (D))
local notation "C" => WithCStarModule.equivL ℂ (A := Bᵐᵒᵖ) (E := X × Y)
local notation "J" => EquivariantHilbertModule.haarCanonicalRectangularVector (D) μ

local instance realDirectSumFirst : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ ℂ X
local instance realDirectSumSecond : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ ℂ Y
local instance realDirectSum : NormedSpace ℝ Z := NormedSpace.restrictScalars ℝ ℂ Z
local instance scalarDirectSumFirst : IsScalarTower ℝ ℂ X :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance scalarDirectSumSecond : IsScalarTower ℝ ℂ Y :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
local instance scalarDirectSum : IsScalarTower ℝ ℂ Z :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

set_option backward.isDefEq.respectTransparency false

def haarDirectSumFirst : Lp Z 1 μ →L[ℂ] Lp X 1 μ :=
  ((ContinuousLinearMap.fst ℂ X Y).comp (E.hilbert.coordinatesCLM F.hilbert)).compLpL 1 μ

def haarDirectSumSecond : Lp Z 1 μ →L[ℂ] Lp Y 1 μ :=
  ((ContinuousLinearMap.snd ℂ X Y).comp (E.hilbert.coordinatesCLM F.hilbert)).compLpL 1 μ

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [β.PreservesStar] [β.StronglyContinuous]
    [E.StronglyContinuous] [F.StronglyContinuous] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem haarDirectSumFirst_ae (x : Lp Z 1 μ) :
    (E.haarDirectSumFirst F μ x : G → X) =ᵐ[μ] fun g => ((C) (x g)).1 := by
  filter_upwards [((ContinuousLinearMap.fst ℂ X Y).comp (E.hilbert.coordinatesCLM F.hilbert)).coeFn_compLpL x]
    with g h
  exact h

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace G] [BorelSpace G] [β.PreservesStar] [β.StronglyContinuous]
    [E.StronglyContinuous] [F.StronglyContinuous] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem haarDirectSumSecond_ae (x : Lp Z 1 μ) :
    (E.haarDirectSumSecond F μ x : G → Y) =ᵐ[μ] fun g => ((C) (x g)).2 := by
  filter_upwards [((ContinuousLinearMap.snd ℂ X Y).comp (E.hilbert.coordinatesCLM F.hilbert)).coeFn_compLpL x]
    with g h
  exact h

theorem haarDirectSumFirst_diagonal (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) (x : Lp Z 1 μ) :
    E.haarDirectSumFirst F μ ((E.hilbert.diagonalOperator F.hilbert T S).compLpL 1 μ x)=
      T.compLpL 1 μ (E.haarDirectSumFirst F μ x) := by
  let R := E.hilbert.diagonalOperator F.hilbert T S
  apply Lp.ext
  filter_upwards [E.haarDirectSumFirst_ae F μ (R.compLpL 1 μ x),R.coeFn_compLpL x,
    T.coeFn_compLpL (E.haarDirectSumFirst F μ x),E.haarDirectSumFirst_ae F μ x] with g h₁ h₂ h₃ h₄
  calc E.haarDirectSumFirst F μ (R.compLpL 1 μ x) g = ((C) (R.compLpL 1 μ x g)).1 := h₁
    _ = ((C) (R (x g))).1 := congrArg (fun z => ((C) z).1) h₂
    _ = T ((C) (x g)).1 := rfl
    _ = T (E.haarDirectSumFirst F μ x g) := congrArg T h₄.symm
    _ = T.compLpL 1 μ (E.haarDirectSumFirst F μ x) g := h₃.symm

theorem haarDirectSumSecond_diagonal (T : X →L[ℂ] X) (S : Y →L[ℂ] Y) (x : Lp Z 1 μ) :
    E.haarDirectSumSecond F μ ((E.hilbert.diagonalOperator F.hilbert T S).compLpL 1 μ x)=
      S.compLpL 1 μ (E.haarDirectSumSecond F μ x) := by
  let R := E.hilbert.diagonalOperator F.hilbert T S
  apply Lp.ext
  filter_upwards [E.haarDirectSumSecond_ae F μ (R.compLpL 1 μ x),R.coeFn_compLpL x,
    S.coeFn_compLpL (E.haarDirectSumSecond F μ x),E.haarDirectSumSecond_ae F μ x] with g h₁ h₂ h₃ h₄
  calc E.haarDirectSumSecond F μ (R.compLpL 1 μ x) g = ((C) (R.compLpL 1 μ x g)).2 := h₁
    _ = ((C) (R (x g))).2 := congrArg (fun z => ((C) z).2) h₂
    _ = S ((C) (x g)).2 := rfl
    _ = S (E.haarDirectSumSecond F μ x g) := congrArg S h₄.symm
    _ = S.compLpL 1 μ (E.haarDirectSumSecond F μ x) g := h₃.symm

theorem surjective_haarDirectSumCoordinates :
    Function.Surjective (fun x : Lp Z 1 μ => (E.haarDirectSumFirst F μ x,E.haarDirectSumSecond F μ x)) := by
  rintro ⟨x,y⟩
  let P := E.hilbert.fromCoordinatesCLM F.hilbert
  let L := P.comp (ContinuousLinearMap.inl ℂ X Y)
  let R := P.comp (ContinuousLinearMap.inr ℂ X Y)
  let z : Lp Z 1 μ := L.compLpL 1 μ x + R.compLpL 1 μ y
  have hz : (z : G → Z) =ᵐ[μ] fun g => (C).symm (x g,y g) := by
    filter_upwards [Lp.coeFn_add (L.compLpL 1 μ x) (R.compLpL 1 μ y),
      L.coeFn_compLpL x,R.coeFn_compLpL y] with g ha hL hR
    have e₁ : L.compLpL 1 μ x g + R.compLpL 1 μ y g = L (x g) + R (y g) := by rw [hL,hR]
    have e₂ : L (x g) + R (y g) = P ((x g,0) + (0,y g)) := (map_add P (x g,0) (0,y g)).symm
    have e₃ : P ((x g,0) + (0,y g)) = (C).symm (x g,y g) := by
      rw [Prod.mk_add_mk,add_zero,zero_add]
      rfl
    exact ha.trans (e₁.trans (e₂.trans e₃))
  refine ⟨z,Prod.ext (Lp.ext ?_) (Lp.ext ?_)⟩
  · filter_upwards [E.haarDirectSumFirst_ae F μ z,hz] with g h₁ h₂
    calc E.haarDirectSumFirst F μ z g = ((C) (z g)).1 := h₁
      _ = ((C) ((C).symm (x g,y g))).1 := congrArg (fun w => ((C) w).1) h₂
      _ = x g := by rw [ContinuousLinearEquiv.apply_symm_apply]
  · filter_upwards [E.haarDirectSumSecond_ae F μ z,hz] with g h₁ h₂
    calc E.haarDirectSumSecond F μ z g = ((C) (z g)).2 := h₁
      _ = ((C) ((C).symm (x g,y g))).2 := congrArg (fun w => ((C) w).2) h₂
      _ = y g := by rw [ContinuousLinearEquiv.apply_symm_apply]

theorem haarL1Pairing_directSum (x y : Lp Z 1 μ) :
    (D).haarL1Pairing μ x y =
      E.haarL1Pairing μ (E.haarDirectSumFirst F μ x) (E.haarDirectSumFirst F μ y) +
        F.haarL1Pairing μ (E.haarDirectSumSecond F μ x) (E.haarDirectSumSecond F μ y) := by
  let x₁ := E.haarDirectSumFirst F μ x
  let x₂ := E.haarDirectSumSecond F μ x
  let y₁ := E.haarDirectSumFirst F μ y
  let y₂ := E.haarDirectSumSecond F μ y
  let p₁ := E.haarL1Pairing μ x₁ y₁
  let p₂ := F.haarL1Pairing μ x₂ y₂
  apply HaarCrossedProduct.ext
  filter_upwards [(D).haarL1Pairing_ae μ x y,E.haarL1Pairing_ae μ x₁ y₁,
    F.haarL1Pairing_ae μ x₂ y₂,HaarCrossedProduct.coe_add p₁ p₂,
    (E.integrable_haarPairingKernel μ (L1.integrable_coeFn x₁) (L1.integrable_coeFn y₁)).prod_left_ae,
    (F.integrable_haarPairingKernel μ (L1.integrable_coeFn x₂) (L1.integrable_coeFn y₂)).prod_left_ae]
    with k h h₁ h₂ hAdd hInt₁ hInt₂
  change (D).haarL1Pairing μ x y k=(p₁+p₂ : HaarCrossedProduct β μ) k
  rw [h,hAdd]
  change (∫ g, (D).haarPairingKernel x y (g,k) ∂μ)=p₁ k+p₂ k
  rw [show p₁ k=∫ g, E.haarPairingKernel x₁ y₁ (g,k) ∂μ from h₁,
    show p₂ k=∫ g, F.haarPairingKernel x₂ y₂ (g,k) ∂μ from h₂,← integral_add hInt₁ hInt₂]
  apply integral_congr_ae
  filter_upwards [E.haarDirectSumFirst_ae F μ x,E.haarDirectSumSecond_ae F μ x,
    (quasiMeasurePreserving_mul_right μ k).ae (E.haarDirectSumFirst_ae F μ y),
    (quasiMeasurePreserving_mul_right μ k).ae (E.haarDirectSumSecond_ae F μ y)]
    with g hx₁ hx₂ hy₁ hy₂
  change β g⁻¹ (E.hilbert.inner ((C) (x g)).1 ((C) (y (g*k))).1 +
    F.hilbert.inner ((C) (x g)).2 ((C) (y (g*k))).2) =
    β g⁻¹ (E.hilbert.inner (x₁ g) (y₁ (g*k))) +
      β g⁻¹ (F.hilbert.inner (x₂ g) (y₂ (g*k)))
  rw [hx₁,hx₂,hy₁,hy₂,map_add]

local notation "Bᵣ" => UniversalReducedHaarCrossedProduct β μ
local instance reducedCStar : NonUnitalCStarAlgebra ↥(Bᵣ) := universalReducedHaarCStarAlgebra β μ
local instance reducedOrder : PartialOrder ↥(Bᵣ) := CStarAlgebra.spectralOrder _
local instance reducedStarOrder : StarOrderedRing ↥(Bᵣ) := CStarAlgebra.spectralOrderedRing _

local notation "Dᵣ" => EquivariantHilbertModule.haarCanonicalRectangularModule (D) μ
local notation "Eᵣ" => E.haarCanonicalRectangularModule μ
local notation "Fᵣ" => F.haarCanonicalRectangularModule μ
local notation "Sᵣ" => HilbertModule.directSum (Eᵣ) (Fᵣ)
local notation "J₁" => E.haarCanonicalRectangularVector μ
local notation "J₂" => F.haarCanonicalRectangularVector μ

def haarDirectSumDenseMap : Lp Z 1 μ →L[ℂ] (Sᵣ).V :=
  (HilbertModule.fromCoordinatesCLM (Eᵣ) (Fᵣ)).comp
    (((J₁).comp (E.haarDirectSumFirst F μ)).prod ((J₂).comp (E.haarDirectSumSecond F μ)))

theorem denseRange_haarDirectSumDenseMap : DenseRange (E.haarDirectSumDenseMap F μ) := by
  have hd₀ := (E.surjective_haarDirectSumCoordinates F μ).denseRange
  have hd₁ := (E.denseRange_haarCanonicalRectangularVector μ).prodMap
    (F.denseRange_haarCanonicalRectangularVector μ)
  have hc : Continuous (Prod.map (J₁) (J₂)) :=
    (((J₁).continuous).comp continuous_fst).prodMk (((J₂).continuous).comp continuous_snd)
  have h₂ := (HilbertModule.fromCoordinatesCLM_surjective (Eᵣ) (Fᵣ)).denseRange.comp (hd₁.comp hd₀ hc)
    (HilbertModule.fromCoordinatesCLM (Eᵣ) (Fᵣ)).continuous
  exact h₂

theorem haarDirectSumDenseMap_inner (x y : Lp Z 1 μ) :
    (Sᵣ).inner (E.haarDirectSumDenseMap F μ x) (E.haarDirectSumDenseMap F μ y)=
      (Dᵣ).inner ((J) x) ((J) y) := by
  have h₀ := HilbertModule.directSum_inner_fromCoordinates (Eᵣ) (Fᵣ)
    ((J₁) (E.haarDirectSumFirst F μ x),(J₂) (E.haarDirectSumSecond F μ x))
    ((J₁) (E.haarDirectSumFirst F μ y),(J₂) (E.haarDirectSumSecond F μ y))
  have h₁ := E.haarCanonicalRectangularVector_inner μ (E.haarDirectSumFirst F μ x)
    (E.haarDirectSumFirst F μ y)
  have h₂ := F.haarCanonicalRectangularVector_inner μ (E.haarDirectSumSecond F μ x)
    (E.haarDirectSumSecond F μ y)
  have h₃ := (D).haarCanonicalRectangularVector_inner μ x y
  have h₄ := congrArg (universalRegularHaarComparison β μ) (E.haarL1Pairing_directSum F μ x y)
  rw [map_add] at h₄
  exact h₀.trans ((congrArg₂ (· + ·) h₁ h₂).trans (h₄.symm.trans h₃.symm))

def haarDirectSumCompleteMap : (Dᵣ).V →L[ℂ] (Sᵣ).V :=
  HilbertModule.extendDenseEvaluation (J) (E.haarDirectSumDenseMap F μ)

theorem haarDirectSumCompleteMap_apply (x : Lp Z 1 μ) :
    E.haarDirectSumCompleteMap F μ ((J) x)=E.haarDirectSumDenseMap F μ x :=
  HilbertModule.extendDenseEvaluation_apply _ _ (q := id) (fun _ => le_rfl)
    ((D).denseRange_haarCanonicalRectangularVector μ) (E.haarDirectSumDenseMap_inner F μ) x

theorem haarDirectSumCompleteMap_inner (x y : (Dᵣ).V) :
    (Sᵣ).inner (E.haarDirectSumCompleteMap F μ x) (E.haarDirectSumCompleteMap F μ y)=(Dᵣ).inner x y :=
  HilbertModule.extendDenseEvaluation_inner _ _ (q := id) continuous_id (fun _ => le_rfl)
    ((D).denseRange_haarCanonicalRectangularVector μ) (E.haarDirectSumDenseMap_inner F μ) x y

theorem haarDirectSumCompleteMap_norm (x : (Dᵣ).V) : ‖E.haarDirectSumCompleteMap F μ x‖ = ‖x‖ := by
  have h₁ := (Sᵣ).inner_norm (E.haarDirectSumCompleteMap F μ x)
  have h₂ := (Dᵣ).inner_norm x
  have h₃ := E.haarDirectSumCompleteMap_inner F μ x x
  have h : ‖E.haarDirectSumCompleteMap F μ x‖^2=‖x‖^2 := h₁.symm.trans ((congrArg norm h₃).trans h₂)
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem surjective_haarDirectSumCompleteMap : Function.Surjective (E.haarDirectSumCompleteMap F μ) := by
  have hIso : Isometry (E.haarDirectSumCompleteMap F μ) :=
    AddMonoidHomClass.isometry_of_norm _ (E.haarDirectSumCompleteMap_norm F μ)
  have hDense : DenseRange (E.haarDirectSumCompleteMap F μ) := by
    refine (E.denseRange_haarDirectSumDenseMap F μ).mono ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(J) x,E.haarDirectSumCompleteMap_apply F μ x⟩
  intro y
  have hy := hDense y
  rw [hIso.isClosedEmbedding.isClosed_range.closure_eq] at hy
  exact hy

def haarReducedDirectSumEquiv : (Dᵣ).V ≃ₗᵢ[ℂ] (Sᵣ).V :=
  LinearIsometryEquiv.ofSurjective
    ⟨(E.haarDirectSumCompleteMap F μ).toLinearMap,E.haarDirectSumCompleteMap_norm F μ⟩
    (E.surjective_haarDirectSumCompleteMap F μ)

theorem haarReducedDirectSumEquiv_apply (x : Lp Z 1 μ) :
    E.haarReducedDirectSumEquiv F μ ((J) x)=E.haarDirectSumDenseMap F μ x :=
  E.haarDirectSumCompleteMap_apply F μ x

theorem haarReducedDirectSumEquiv_inner (x y : (Dᵣ).V) :
    (Sᵣ).inner (E.haarReducedDirectSumEquiv F μ x) (E.haarReducedDirectSumEquiv F μ y)=(Dᵣ).inner x y :=
  E.haarDirectSumCompleteMap_inner F μ x y

theorem haarReducedDirectSumEquiv_right (x : (Dᵣ).V) (b : Bᵣ) :
    E.haarReducedDirectSumEquiv F μ ((Dᵣ).right b x)=
      (Sᵣ).right b (E.haarReducedDirectSumEquiv F μ x) :=
  HilbertModule.rightLinear_of_dense_inner
    (E.haarReducedDirectSumEquiv F μ).toLinearIsometry.toContinuousLinearMap
    (E.haarReducedDirectSumEquiv F μ).surjective.denseRange
    (q := id) (fun _ _ => rfl) (E.haarReducedDirectSumEquiv_inner F μ) x b

end Bost.Analytic.EquivariantHilbertModule
