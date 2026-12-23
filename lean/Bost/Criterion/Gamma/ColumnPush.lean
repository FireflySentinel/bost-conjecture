module

public import Bost.Criterion.Gamma.LeftEssential
public import Bost.Criterion.Gamma.Action
public import Bost.Criterion.Gamma.Commute
public import Bost.LocallyCompact.HaarReducedFunctoriality
public import Bost.LocallyCompact.HaarFunctoriality

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set Topology
open scoped ENNReal NNReal ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D D' : Obj.{u} ℂ G) (f : EquivHom D D')

local instance pushSourceOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance pushSourceStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance pushTargetOrder : PartialOrder D'.alg.carrier := CStarAlgebra.spectralOrder _
local instance pushTargetStarOrder : StarOrderedRing D'.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance pushSourceCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ
local instance pushTargetCStar : NonUnitalCStarAlgebra (reducedCarrier μ D') :=
  universalReducedHaarCStarAlgebra D'.alg.action μ

def coeffMapCLM : D.alg.carrier →L[ℂ] D'.alg.carrier :=
  LinearMap.mkContinuous
    { toFun := f.toHom
      map_add' := map_add f.toHom
      map_smul' := map_smul f.toHom } 1 fun x => (f.norm_le x).trans_eq (one_mul _).symm

def pushL2 : Lp D.alg.carrier 2 μ →L[ℂ] Lp D'.alg.carrier 2 μ := (coeffMapCLM D D' f).compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pushL2_ae (ζ : Lp D.alg.carrier 2 μ) :
    (pushL2 μ D D' f ζ : G → D'.alg.carrier) =ᵐ[μ] fun t => f.toHom (ζ t) :=
  (coeffMapCLM D D' f).coeFn_compLpL ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_columnIn_push (ζ η : Lp D.alg.carrier 2 μ) :
    pair μ D' (columnIn μ D' (pushL2 μ D D' f ζ)) (columnIn μ D' (pushL2 μ D D' f η)) =
      f.toHom (pair μ D (columnIn μ D ζ) (columnIn μ D η)) := by
  rw [pair_columnIn, pair_columnIn]
  change _ = coeffMapCLM D D' f (∫ t, star (ζ t) * η t ∂μ)
  rw [← (coeffMapCLM D D' f).integral_comp_comm (pairing_integrable μ D ζ η)]
  refine integral_congr_ae ?_
  filter_upwards [pushL2_ae μ D D' f ζ, pushL2_ae μ D D' f η] with t h₁ h₂
  change star (pushL2 μ D D' f ζ t) * pushL2 μ D D' f η t = f.toHom (star (ζ t) * η t)
  rw [h₁, h₂, map_mul, map_star]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem norm_columnIn_push (ζ : Lp D.alg.carrier 2 μ) :
    ‖columnIn μ D' (pushL2 μ D D' f ζ)‖ ≤ ‖columnIn μ D ζ‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h' : ‖pair μ D' (columnIn μ D' (pushL2 μ D D' f ζ)) (columnIn μ D' (pushL2 μ D D' f ζ))‖ =
      ‖columnIn μ D' (pushL2 μ D D' f ζ)‖ ^ 2 := (coeffModule μ D').inner_norm _
  have h : ‖pair μ D (columnIn μ D ζ) (columnIn μ D ζ)‖ = ‖columnIn μ D ζ‖ ^ 2 :=
    (coeffModule μ D).inner_norm _
  rw [← h', ← h, pair_columnIn_push]
  exact f.norm_le _

def push : Space μ D →L[ℂ] Space μ D' :=
  ((columnIn μ D' : Lp D'.alg.carrier 2 μ →ₗ[ℂ] Space μ D') ∘ₗ
    (pushL2 μ D D' f : Lp D.alg.carrier 2 μ →ₗ[ℂ] Lp D'.alg.carrier 2 μ)).extendOfNorm
      (columnIn μ D : Lp D.alg.carrier 2 μ →ₗ[ℂ] Space μ D)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem push_columnIn (ζ : Lp D.alg.carrier 2 μ) :
    push μ D D' f (columnIn μ D ζ) = columnIn μ D' (pushL2 μ D D' f ζ) :=
  LinearMap.extendOfNorm_eq (denseRange_columnIn μ D)
    ⟨1, fun η => (norm_columnIn_push μ D D' f η).trans_eq (one_mul _).symm⟩ ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_push (S S' : Space μ D) :
    pair μ D' (push μ D D' f S) (push μ D D' f S') = f.toHom (pair μ D S S') := by
  have hf : Continuous f.toHom := (coeffMapCLM D D' f).continuous
  have h (ζ : Lp D.alg.carrier 2 μ) : pair μ D' (push μ D D' f (columnIn μ D ζ)) (push μ D D' f S') =
      f.toHom (pair μ D (columnIn μ D ζ) S') := by
    refine columnIn_ext μ D
      (f := fun T => pair μ D' (push μ D D' f (columnIn μ D ζ)) (push μ D D' f T))
      (g := fun T => f.toHom (pair μ D (columnIn μ D ζ) T))
      ((continuous_pair μ D').comp (continuous_const.prodMk (push μ D D' f).continuous))
      (hf.comp ((continuous_pair μ D).comp (continuous_const.prodMk continuous_id)))
      (fun η => ?_) S'
    rw [push_columnIn, push_columnIn, pair_columnIn_push]
  exact columnIn_ext μ D (f := fun T => pair μ D' (push μ D D' f T) (push μ D D' f S'))
    (g := fun T => f.toHom (pair μ D T S'))
    ((continuous_pair μ D').comp ((push μ D D' f).continuous.prodMk continuous_const))
    (hf.comp ((continuous_pair μ D).comp (continuous_id.prodMk continuous_const))) h S

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem right_columnIn (b : D.alg.carrier) (ζ : Lp D.alg.carrier 2 μ) :
    right μ D b (columnIn μ D ζ) = columnIn μ D (rightCoeff μ D b ζ) := by
  refine val_injective μ D ?_
  rw [val_right, val_columnIn, val_columnIn, column_comp_rho]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_right (m : 𝓜(ℂ, D.alg.carrier)) (b : D.alg.carrier) (S : Space μ D) :
    multiplyOp μ D m (right μ D b S) = right μ D b (multiplyOp μ D m S) := by
  refine columnIn_ext μ D (f := fun T => multiplyOp μ D m (right μ D b T))
    (g := fun T => right μ D b (multiplyOp μ D m T))
    ((multiplyOp μ D m).continuous.comp (right μ D b).continuous)
    ((right μ D b).continuous.comp (multiplyOp μ D m).continuous) (fun ζ => ?_) S
  rw [right_columnIn, multiplyOp_columnIn, multiplyOp_columnIn, right_columnIn]
  congr 1
  apply Lp.ext
  filter_upwards [multiply_ae μ D m (rightCoeff μ D b ζ), rightCoeff_ae μ D b ζ,
    rightCoeff_ae μ D b (multiply μ D m ζ), multiply_ae μ D m ζ] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, multiplier_fst_mul]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem multiplyOp_push (m : 𝓜(ℂ, D.alg.carrier)) (m' : 𝓜(ℂ, D'.alg.carrier))
    (h : ∀ d, f.toHom (m.fst d) = m'.fst (f.toHom d)) (S : Space μ D) :
    multiplyOp μ D' m' (push μ D D' f S) = push μ D D' f (multiplyOp μ D m S) := by
  refine columnIn_ext μ D (f := fun T => multiplyOp μ D' m' (push μ D D' f T))
    (g := fun T => push μ D D' f (multiplyOp μ D m T))
    ((multiplyOp μ D' m').continuous.comp (push μ D D' f).continuous)
    ((push μ D D' f).continuous.comp (multiplyOp μ D m).continuous) (fun ζ => ?_) S
  rw [push_columnIn, multiplyOp_columnIn, multiplyOp_columnIn, push_columnIn]
  congr 1
  apply Lp.ext
  filter_upwards [multiply_ae μ D' m' (pushL2 μ D D' f ζ), pushL2_ae μ D D' f ζ,
    pushL2_ae μ D D' f (multiply μ D m ζ), multiply_ae μ D m ζ] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, h]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem diagonal_push (a : D.alg.carrier) (ζ : Lp D.alg.carrier 2 μ) :
    diagonal μ D' (f.toHom a) (pushL2 μ D D' f ζ) = pushL2 μ D D' f (diagonal μ D a ζ) := by
  rw [diagonal_apply, diagonal_apply]
  apply Lp.ext
  filter_upwards [diagonalValue_ae μ D' (f.toHom a) (pushL2 μ D D' f ζ), pushL2_ae μ D D' f ζ,
    pushL2_ae μ D D' f (diagonalValue μ D a ζ), diagonalValue_ae μ D a ζ] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_mul, f.equivariant]

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular]
    [SFinite μ] in
theorem shift_push (g : G) (ζ : Lp D.alg.carrier 2 μ) :
    shift μ D' g (pushL2 μ D D' f ζ) = pushL2 μ D D' f (shift μ D g ζ) := by
  apply Lp.ext
  filter_upwards [shift_ae μ D' g (pushL2 μ D D' f ζ), pushL2_ae μ D D' f (shift μ D g ζ),
    shift_ae μ D g ζ,
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (pushL2_ae μ D D' f ζ)]
    with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]

def reducedPush : reducedCarrier μ D →⋆ₙₐ[ℂ] reducedCarrier μ D' := by
  have : D.alg.action.PreservesStar := D.admissible.1
  have : D'.alg.action.PreservesStar := D'.admissible.1
  have : D.alg.action.StronglyContinuous := D.continuous
  have : D'.alg.action.StronglyContinuous := D'.continuous
  exact universalReducedHaarMap (α := D.alg.action) (β := D'.alg.action) μ f.toHom f.equivariant

theorem leftOp_push (x : reducedCarrier μ D) (S : Space μ D) :
    leftOp μ D' (reducedPush μ D D' f x) (push μ D D' f S) = push μ D D' f (leftOp μ D x S) := by
  have : D.alg.action.PreservesStar := D.admissible.1
  have : D'.alg.action.PreservesStar := D'.admissible.1
  have : D.alg.action.StronglyContinuous := D.continuous
  have : D'.alg.action.StronglyContinuous := D'.continuous
  have hρ : Continuous (reducedPush μ D D' f) :=
    AddMonoidHomClass.continuous_of_bound (reducedPush μ D D' f) 1 fun y => by
      rw [one_mul]
      exact NonUnitalStarAlgHom.norm_apply_le _ y
  refine isClosed_property (denseRange_universalRegularHaarComparison D.alg.action μ)
    (p := fun x => leftOp μ D' (reducedPush μ D D' f x) (push μ D D' f S) =
      push μ D D' f (leftOp μ D x S))
    (isClosed_eq ((continuous_leftOp μ D' _).comp hρ)
      ((push μ D D' f).continuous.comp (continuous_leftOp μ D S))) (fun c => ?_) x
  refine columnIn_ext μ D
    (f := fun T => leftOp μ D' (reducedPush μ D D' f
      (universalRegularHaarComparison D.alg.action μ c)) (push μ D D' f T))
    (g := fun T => push μ D D' f
      (leftOp μ D (universalRegularHaarComparison D.alg.action μ c) T))
    ((leftOp μ D' _).continuous.comp (push μ D D' f).continuous)
    ((push μ D D' f).continuous.comp (leftOp μ D _).continuous) (fun ζ => ?_) S
  let c' := HaarCrossedProduct.mapCoefficients (μ := μ) (α := D.alg.action) (β := D'.alg.action)
    f.toHom.toNonUnitalAlgHom (coeffMapCLM D D' f).continuous f.equivariant c
  have hc : reducedPush μ D D' f (universalRegularHaarComparison D.alg.action μ c) =
      universalRegularHaarComparison D'.alg.action μ c' :=
    universalReducedHaarMap_apply (α := D.alg.action) (β := D'.alg.action) μ f.toHom f.equivariant c
  have hi : Integrable (fun g => columnIn μ D (diagonal μ D
      ((show Lp D.alg.carrier 1 μ from c) g) (shift μ D g ζ))) μ :=
    integrable_columnIn_integrand μ D (show Lp D.alg.carrier 1 μ from c) ζ
  rw [hc, push_columnIn, leftOp_comparison_columnIn, leftOp_comparison_columnIn,
    ← (push μ D D' f).integral_comp_comm hi]
  refine integral_congr_ae ?_
  filter_upwards [HaarCrossedProduct.coe_mapCoefficients (μ := μ) (α := D.alg.action)
    (β := D'.alg.action) f.toHom.toNonUnitalAlgHom (coeffMapCLM D D' f).continuous
    f.equivariant c] with g hg
  change columnIn μ D' (diagonal μ D' ((show Lp D'.alg.carrier 1 μ from c') g)
    (shift μ D' g (pushL2 μ D D' f ζ))) = _
  rw [push_columnIn, ← diagonal_push, ← shift_push,
    show (show Lp D'.alg.carrier 1 μ from c') g =
      f.toHom ((show Lp D.alg.carrier 1 μ from c) g) from hg]

end Bost.Criterion.Gamma.Regular
