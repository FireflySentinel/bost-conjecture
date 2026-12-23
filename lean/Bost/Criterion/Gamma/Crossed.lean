module

public import Bost.Criterion.Gamma.Regular
public import Bost.Analytic.HilbertModule
public import Bost.Analytic.HilbertModuleComplete

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (D : Obj.{u} ℂ G)

local notation "B" => D.alg.carrier
local notation "α" => D.alg.action
local notation "H" => faithfulCoefficientHilbert D.alg.carrier
local notation "ρ" => faithfulCoefficientRepresentation D.alg.carrier
local notation "𝒱" => Lp (faithfulCoefficientHilbert D.alg.carrier) 2 μ
local notation "L2" => Lp D.alg.carrier 2 μ


local notation "R" => reducedCarrier μ D

local instance regularCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

local instance regularCoeffOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance regularCoeffStarOrder : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _

def shift (g : G) : L2 →ₗᵢ[ℂ] L2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun t => g⁻¹*t) (measurePreserving_mul_left μ g⁻¹)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular]
    [SFinite μ] in
theorem shift_ae (g : G) (ζ : L2) : (shift μ D g ζ : G → B) =ᵐ[μ] fun t => ζ (g⁻¹*t) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [μ.InnerRegular] [SFinite μ] in
theorem continuous_shift (ζ : L2) : Continuous fun g : G => shift μ D g ζ := by
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2,
    continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (2:ℝ≥0∞) ≠ ∞)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem diagonalMemLp (a : B) (ζ : L2) : MemLp (fun t => α t⁻¹ a * ζ t) 2 μ := by
  have hα : Continuous fun t : G => α t⁻¹ a :=
    (IsometricAction.StronglyContinuous.continuous_orbit a : Continuous fun g : G => α g a).comp
      continuous_inv
  refine MemLp.of_le_mul (c := ‖a‖) (Lp.memLp ζ)
    (hα.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ζ)) (Eventually.of_forall fun t => ?_)
  exact (norm_mul_le _ _).trans_eq (by rw [IsometricAction.norm_apply])

def diagonalValue (a : B) (ζ : L2) : L2 := (diagonalMemLp μ D a ζ).toLp _

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem diagonalValue_ae (a : B) (ζ : L2) :
    (diagonalValue μ D a ζ : G → B) =ᵐ[μ] fun t => α t⁻¹ a * ζ t :=
  MemLp.coeFn_toLp _

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem diagonalValue_norm (a : B) (ζ : L2) : ‖diagonalValue μ D a ζ‖ ≤ ‖a‖ * ‖ζ‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [diagonalValue_ae μ D a ζ] with t ht
  rw [ht]
  exact (norm_mul_le _ _).trans_eq (by rw [IsometricAction.norm_apply])

def diagonal : B →L[ℂ] (L2 →L[ℂ] L2) :=
  (LinearMap.mk₂ ℂ (diagonalValue μ D)
    (fun a b ζ => by
      apply Lp.ext
      filter_upwards [diagonalValue_ae μ D (a+b) ζ, diagonalValue_ae μ D a ζ,
        diagonalValue_ae μ D b ζ, Lp.coeFn_add (diagonalValue μ D a ζ) (diagonalValue μ D b ζ)]
        with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add, add_mul])
    (fun c a ζ => by
      apply Lp.ext
      filter_upwards [diagonalValue_ae μ D (c • a) ζ, diagonalValue_ae μ D a ζ,
        Lp.coeFn_smul c (diagonalValue μ D a ζ)] with t h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂, IsometricAction.map_smul, smul_mul_assoc])
    (fun a ζ η => by
      apply Lp.ext
      filter_upwards [diagonalValue_ae μ D a (ζ+η), diagonalValue_ae μ D a ζ,
        diagonalValue_ae μ D a η, Lp.coeFn_add ζ η,
        Lp.coeFn_add (diagonalValue μ D a ζ) (diagonalValue μ D a η)] with t h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add])
    (fun c a ζ => by
      apply Lp.ext
      filter_upwards [diagonalValue_ae μ D a (c • ζ), diagonalValue_ae μ D a ζ, Lp.coeFn_smul c ζ,
        Lp.coeFn_smul c (diagonalValue μ D a ζ)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, mul_smul_comm])).mkContinuous₂ 1
    (fun a ζ => by
      rw [one_mul]
      exact diagonalValue_norm μ D a ζ)

omit [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [μ.IsHaarMeasure]
    [μ.InnerRegular] [SFinite μ] in
theorem diagonal_apply (a : B) (ζ : L2) : diagonal μ D a ζ = diagonalValue μ D a ζ := rfl

abbrev regularPair := haarRegularCovariant D.alg.action μ
  (faithfulCoefficientRepresentation D.alg.carrier).toNonUnitalAlgHom
  (NonUnitalStarAlgHom.norm_apply_le (faithfulCoefficientRepresentation D.alg.carrier))

omit [LocallyCompactSpace G] [T2Space G] [μ.InnerRegular] [SFinite μ] in
theorem homogeneous_column (g : G) (a : B) (ζ : L2) (h : H) :
    (regularPair μ D).homogeneous g a (column μ D ζ h) = column μ D (diagonal μ D a (shift μ D g ζ)) h := by
  change haarRegularDiagonal α μ (ρ).toNonUnitalAlgHom (NonUnitalStarAlgHom.norm_apply_le (ρ)) a (haarRegularShift (𝕜 := ℂ) μ g (value μ D ζ h)) =
    value μ D (diagonalValue μ D a (shift μ D g ζ)) h
  apply Lp.ext
  filter_upwards [haarRegularDiagonal_ae α μ (ρ).toNonUnitalAlgHom
      (NonUnitalStarAlgHom.norm_apply_le (ρ)) a (haarRegularShift (𝕜 := ℂ) μ g (value μ D ζ h)),
    haarRegularShift_ae (𝕜 := ℂ) μ g (value μ D ζ h),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (value_ae μ D ζ h),
    value_ae μ D (diagonalValue μ D a (shift μ D g ζ)) h,
    diagonalValue_ae μ D a (shift μ D g ζ), shift_ae μ D g ζ] with t h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, h₃, h₄, h₅, h₆, map_mul]
  rfl

omit [μ.InnerRegular] [SFinite μ] in
theorem integrated_comp_mem (f : Lp B 1 μ) (ζ : L2) :
    ((regularPair μ D).integratedHaar μ f).comp (column μ D ζ) ∈ space μ D := by
  let Φ : B × G → Space μ D := fun z => columnIn μ D (diagonal μ D z.1 (shift μ D z.2 ζ))
  have hΦ : Continuous Φ := (columnIn μ D).continuous.comp
    (((diagonal μ D).continuous.comp continuous_fst).clm_apply
      ((continuous_shift μ D ζ).comp continuous_snd))
  let φ : G → Space μ D := fun g => Φ (f g, g)
  have hφm : AEStronglyMeasurable φ μ :=
    hΦ.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable f).prodMk aestronglyMeasurable_id)
  have hφ : Integrable φ μ := by
    refine ((L1.integrable_coeFn f).norm.mul_const ‖ζ‖).mono' hφm (Eventually.of_forall fun g => ?_)
    change ‖column μ D (diagonal μ D (f g) (shift μ D g ζ))‖ ≤ ‖f g‖ * ‖ζ‖
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_)
    refine (value_norm μ D _ h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
    exact (diagonalValue_norm μ D (f g) _).trans_eq (by rw [(shift μ D g).norm_map])
  have he : ((regularPair μ D).integratedHaar μ f).comp (column μ D ζ) =
      val μ D (∫ g, φ g ∂μ) := by
    apply ContinuousLinearMap.ext
    intro h
    let E : Space μ D →L[ℂ] 𝒱 := LinearMap.mkContinuous
      { toFun := fun S => val μ D S h
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ‖h‖ (fun S => by
        rw [mul_comm]
        exact (val μ D S).le_opNorm h)
    have h₁ : (∫ g, E (φ g) ∂μ) = E (∫ g, φ g ∂μ) := E.integral_comp_comm hφ
    change _ = E (∫ g, φ g ∂μ)
    rw [← h₁, ContinuousLinearMap.comp_apply, CovariantRepresentation.integratedHaar_apply]
    exact integral_congr_ae (Eventually.of_forall fun g => homogeneous_column μ D g (f g) ζ h)
  rw [he]
  exact val_mem μ D _

theorem crossed_comp_mem (x : R) {S : H →L[ℂ] 𝒱} (hS : S ∈ space μ D) :
    x.val.comp S ∈ space μ D := by
  have hgen (f : Lp B 1 μ) (S : H →L[ℂ] 𝒱) (hS : S ∈ space μ D) :
      ((regularPair μ D).integratedHaar μ f).comp S ∈ space μ D :=
    space_induction μ D (p := fun T => ((regularPair μ D).integratedHaar μ f).comp T ∈ space μ D)
      ((space_closed μ D).preimage (continuous_const.clm_comp continuous_id))
      (fun ζ => integrated_comp_mem μ D f ζ) hS
  have hc : IsClosed {T : 𝒱 →L[ℂ] 𝒱 | T.comp S ∈ space μ D} :=
    (space_closed μ D).preimage (continuous_id.clm_comp continuous_const)
  exact closure_minimal (by
    rintro _ ⟨f, rfl⟩
    exact hgen f S hS) hc x.2

def leftLinear (x : R) : Space μ D →ₗ[ℂ] Space μ D where
  toFun S := mk μ D (x.val.comp (val μ D S)) (crossed_comp_mem μ D x (val_mem μ D S))
  map_add' S T := val_injective μ D (by
    rw [val_mk, val_add, val_add, val_mk, val_mk, ContinuousLinearMap.comp_add])
  map_smul' c S := val_injective μ D (by
    rw [RingHom.id_apply, val_mk, val_smul, val_smul, val_mk, ContinuousLinearMap.comp_smul])

def leftOp (x : R) : Space μ D →L[ℂ] Space μ D :=
  (leftLinear μ D x).mkContinuous ‖x.val‖ fun S => by
    change ‖x.val.comp (val μ D S)‖ ≤ ‖x.val‖ * ‖val μ D S‖
    exact opNorm_comp_le _ _

theorem val_leftOp (x : R) (S : Space μ D) : val μ D (leftOp μ D x S) = x.val.comp (val μ D S) := rfl

theorem pair_leftOp (x : R) (S T : Space μ D) :
    pair μ D (leftOp μ D x S) T = pair μ D S (leftOp μ D (star x) T) := by
  apply faithfulCoefficientRepresentation_injective B
  rw [rho_pair, rho_pair, val_leftOp, val_leftOp, adjoint_comp]
  change ((adjoint (val μ D S)).comp (adjoint x.val)).comp (val μ D T) =
    (adjoint (val μ D S)).comp ((star x.val).comp (val μ D T))
  rw [ContinuousLinearMap.star_eq_adjoint]
  rfl

theorem leftOp_isAdjoint (x : R) :
    (coeffModule μ D).IsAdjoint (leftOp μ D x) (leftOp μ D (star x)) :=
  fun S T => pair_leftOp μ D x S T

def leftAdjointable (x : R) : (coeffModule μ D).adjointable :=
  ⟨leftOp μ D x, leftOp μ D (star x), leftOp_isAdjoint μ D x⟩

theorem leftOp_zero (S : Space μ D) : leftOp μ D 0 S = 0 :=
  val_injective μ D (ContinuousLinearMap.zero_comp (val μ D S))

theorem leftOp_add (x y : R) (S : Space μ D) : leftOp μ D (x+y) S = leftOp μ D x S + leftOp μ D y S :=
  val_injective μ D (ContinuousLinearMap.add_comp x.val y.val (val μ D S))

theorem leftOp_smul (c : ℂ) (x : R) (S : Space μ D) : leftOp μ D (c • x) S = c • leftOp μ D x S :=
  val_injective μ D (ContinuousLinearMap.smul_comp c x.val (val μ D S))

theorem leftOp_mul (x y : R) (S : Space μ D) : leftOp μ D (x*y) S = leftOp μ D x (leftOp μ D y S) :=
  val_injective μ D rfl

def representation : R →⋆ₙₐ[ℂ] (coeffModule μ D).adjointable where
  toFun := leftAdjointable μ D
  map_zero' := Subtype.ext (ContinuousLinearMap.ext (leftOp_zero μ D))
  map_add' x y := Subtype.ext (ContinuousLinearMap.ext (leftOp_add μ D x y))
  map_smul' c x := Subtype.ext (ContinuousLinearMap.ext (leftOp_smul μ D c x))
  map_mul' x y := Subtype.ext (ContinuousLinearMap.ext (leftOp_mul μ D x y))
  map_star' x := Subtype.ext (((coeffModule μ D).isAdjoint_star
    (leftAdjointable μ D x)).unique (leftOp_isAdjoint μ D x)).symm

end Bost.Criterion.Gamma.Regular
