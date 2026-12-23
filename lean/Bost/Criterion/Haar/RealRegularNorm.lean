module

public import Bost.Criterion.Haar.HaarScalarIntertwining
public import Bost.Criterion.Haar.HaarComplexificationInclude
public import Bost.Criterion.Haar.RealReducedRepresentations
public import Bost.LocallyCompact.HaarRegularNormIndependence

@[expose] public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Complex ContinuousLinearMap

namespace Bost.Criterion.Haar

open LocallyCompact KTheory KK.Existence KK.Complexify RealHilbertComplexification


universe u

variable {G : Type*} {A B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A] [CompleteSpace A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [NonUnitalCStarAlgebra B]
  {α : IsometricAction ℝ G A} {β : IsometricAction ℂ G B}
  [α.StronglyContinuous] [β.StronglyContinuous] (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
  (R : RealForm A B) (hc : IsCompat (asData R) α β)

local notation "X" => HaarCrossedProduct α μ
local notation "Y" => HaarCrossedProduct β μ
local notation "E" => HaarComplexification.equiv α β μ R
local notation "ι" => haarRealInclude (β := β) μ R

section Extend

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ρ : A →⋆ₙₐ[ℝ] (H →L[ℝ] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

local notation "ρC" => complexRep R ρ
local notation "P" => haarRegularCovariant α μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) hρ
local notation "Q" => haarRegularCovariant β μ (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρC)) (NonUnitalStarAlgHom.norm_apply_le (ρC))
local notation "J" => LinearIsometry.toContinuousLinearMap (realEmbedding (H := H))
local notation "JL" => ContinuousLinearMap.compLpL 2 μ (J)
local notation "V" => HaarL2 (H := H) μ

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] [SFinite μ] [CompleteSpace H] in
theorem haarRealL2_norm_left (x y : V) : ‖x‖ ≤ ‖JL x + I • JL y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(J).coeFn_compLpL (p := 2) (μ := μ) x,(J).coeFn_compLpL (p := 2) (μ := μ) y,
    Lp.coeFn_add (JL x) (I • JL y),Lp.coeFn_smul I (JL y)] with g hx hy ha hs
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,hx,hy]
  exact norm_realEmbedding_add_I_left _ _

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] [SFinite μ] [CompleteSpace H] in
theorem haarRealL2_norm_right (x y : V) : ‖y‖ ≤ ‖JL x + I • JL y‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(J).coeFn_compLpL (p := 2) (μ := μ) x,(J).coeFn_compLpL (p := 2) (μ := μ) y,
    Lp.coeFn_add (JL x) (I • JL y),Lp.coeFn_smul I (JL y)] with g hx hy ha hs
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,hx,hy]
  exact norm_realEmbedding_add_I_right _ _

include hc in
theorem realRegular_intertwine (a : X) (v : V) :
    JL ((P).integratedHaarAlgHom μ a v) = (Q).integratedHaarAlgHom μ (ι a) (JL v) :=
  haarScalarIntertwine_integrated (α := α) (β := β) μ (NonUnitalStarAlgHom.toNonUnitalAlgHom ρ) (NonUnitalStarAlgHom.toNonUnitalAlgHom (ρC)) hρ
    (NonUnitalStarAlgHom.norm_apply_le (ρC)) R.ι (fun g a => (hc g a).symm) J (complexRep_intertwine R ρ)
    a (ι a) (haarRealInclude_ae μ R a) v

include hc in
theorem realRegular_decompose (b : Y) (v : V) :
    (Q).integratedHaarAlgHom μ b (JL v) =
    JL ((P).integratedHaarAlgHom μ (E b).re v) + I • JL ((P).integratedHaarAlgHom μ (E b).im v) := by
  have h := haarRealInclude_decompose (α := α) μ R b
  conv_lhs => rw [← h]
  rw [map_add,map_smul,_root_.add_apply,_root_.smul_apply,
    ← realRegular_intertwine μ R hc ρ hρ,← realRegular_intertwine μ R hc ρ hρ]

include hc in
theorem realRegular_norm_re (b : Y) :
    ‖(P).integratedHaarAlgHom μ (E b).re‖ ≤ ‖(Q).integratedHaarAlgHom μ b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := haarRealL2_norm_left μ ((P).integratedHaarAlgHom μ (E b).re v)
    ((P).integratedHaarAlgHom μ (E b).im v)
  rw [← realRegular_decompose μ R hc ρ hρ b v] at h
  exact h.trans ((Q).integratedHaarAlgHom μ b |>.le_opNorm (JL v) |>.trans_eq (by rw [haarIntertwiningLp_norm μ J (realEmbedding (H := H)).norm_map]))

include hc in
theorem realRegular_norm_im (b : Y) :
    ‖(P).integratedHaarAlgHom μ (E b).im‖ ≤ ‖(Q).integratedHaarAlgHom μ b‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := haarRealL2_norm_right μ ((P).integratedHaarAlgHom μ (E b).re v)
    ((P).integratedHaarAlgHom μ (E b).im v)
  rw [← realRegular_decompose μ R hc ρ hρ b v] at h
  exact h.trans ((Q).integratedHaarAlgHom μ b |>.le_opNorm (JL v) |>.trans_eq (by rw [haarIntertwiningLp_norm μ J (realEmbedding (H := H)).norm_map]))

end Extend

end Bost.Criterion.Haar
