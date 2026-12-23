module

public import Bost.Criterion.Gamma.Regular
public import Bost.LocallyCompact.HaarModular
public import Definitions.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap Set
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty MultiplierAlgebra

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement LocallyCompact KK KK.RealCStar Haar

universe u v w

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

local instance equivariantCrossedCStar : NonUnitalCStarAlgebra (reducedCarrier μ D) :=
  universalReducedHaarCStarAlgebra D.alg.action μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem norm_columnIn_sq (ζ : L2) : ‖columnIn μ D ζ‖^2 = ‖∫ t, star (ζ t) * ζ t ∂μ‖ := by
  rw [← pair_columnIn]
  exact ((coeffModule μ D).inner_norm (columnIn μ D ζ)).symm

def modularScale (k : G) : ℝ := (Real.sqrt (modularCharacter k : ℝ≥0))⁻¹

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularCharacter_real_pos (k : G) : 0 < ((modularCharacter k : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (modularCharacterFun_pos k)

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularScale_sq (k : G) : modularScale k * modularScale k * (modularCharacter k : ℝ≥0) = 1 := by
  have h := modularCharacter_real_pos k
  unfold modularScale
  rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularScale_one : modularScale (1:G) = 1 := by
  simp [modularScale]

omit [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] in
theorem modularScale_mul (g k : G) : modularScale (g*k) = modularScale g * modularScale k := by
  unfold modularScale
  rw [map_mul, NNReal.coe_mul, Real.sqrt_mul (NNReal.coe_nonneg _), mul_inv]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem map_mul_right_haar (k : G) : map (fun t : G => t*k) μ = modularCharacter k • μ :=
  map_right_mul_eq_modularCharacterFun_smul μ k

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem quasiMeasurePreserving_right (k : G) : QuasiMeasurePreserving (fun t : G => t*k) μ μ :=
  ⟨measurable_mul_const k, by
    rw [map_mul_right_haar]
    exact AbsolutelyContinuous.rfl.smul_left _⟩

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateMemLp (k : G) (ζ : L2) :
    MemLp (fun t => (modularScale k : ℂ) • α k (ζ (t*k))) 2 μ := by
  have h₁ : MemLp (ζ : G → B) 2 (map (fun t : G => t*k) μ) := by
    rw [map_mul_right_haar]
    exact (Lp.memLp ζ).smul_measure ENNReal.coe_ne_top
  have h₂ : MemLp (fun t => ζ (t*k)) 2 μ :=
    h₁.comp_of_map (measurable_mul_const k).aemeasurable
  have hc : Continuous fun b : B => α k b :=
    (AddMonoidHomClass.isometry_of_norm (D.alg.action.toMonoidHom k) (D.alg.action.norm_apply k)).continuous
  have h₃ : MemLp (fun t => α k (ζ (t*k))) 2 μ :=
    h₂.of_le (hc.comp_aestronglyMeasurable h₂.aestronglyMeasurable)
      (Eventually.of_forall fun t => (D.alg.action.norm_apply k _).le)
  exact h₃.const_smul _

def translateValue (k : G) (ζ : L2) : L2 := (translateMemLp μ D k ζ).toLp _

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateValue_ae (k : G) (ζ : L2) : (translateValue μ D k ζ : G → B) =ᵐ[μ]
    fun t => (modularScale k : ℂ) • α k (ζ (t*k)) :=
  MemLp.coeFn_toLp _

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem integral_star_translate (k : G) (ζ η : L2) :
    (∫ t, star (translateValue μ D k ζ t) * translateValue μ D k η t ∂μ) =
      α k (∫ t, star (ζ t) * η t ∂μ) := by
  let A : B →L[ℂ] B :=
    ({ toFun := α k
       map_add' := map_add (D.alg.action.toMonoidHom k)
       map_smul' := fun c b => D.alg.action.map_smul k c b } : B →ₗ[ℂ] B).mkContinuous 1
      (fun b => ((D.alg.action.norm_apply k b).trans (one_mul _).symm).le)
  have hA (b : B) : A b = α k b := rfl
  have hint : Integrable (fun t => star (ζ t) * η t) (map (fun t : G => t*k) μ) := by
    rw [map_mul_right_haar]
    exact (pairing_integrable μ D ζ η).smul_measure ENNReal.coe_ne_top
  have h₁ : (∫ t, star (translateValue μ D k ζ t) * translateValue μ D k η t ∂μ) =
      ∫ t, ((modularScale k * modularScale k : ℝ) : ℂ) • A (star (ζ (t*k)) * η (t*k)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [translateValue_ae μ D k ζ, translateValue_ae μ D k η] with t h₂ h₃
    rw [h₂, h₃, hA, star_smul, smul_mul_smul_comm, RCLike.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul]
    congr 1
    have hs : α k (star (ζ (t*k))) = star (α k (ζ (t*k))) :=
      IsometricAction.PreservesStar.map_star k _
    rw [← hs]
    exact (map_mul (D.alg.action.toMonoidHom k) _ _).symm
  have h₄ : (∫ t, star (ζ (t*k)) * η (t*k) ∂μ) =
      (modularCharacter k : ℝ≥0) • ∫ t, star (ζ t) * η t ∂μ := by
    have h := integral_map (measurable_mul_const k).aemeasurable hint.aestronglyMeasurable
    rw [← h, map_mul_right_haar, integral_smul_nnreal_measure]
  have hcomp : Integrable (fun t => star (ζ (t*k)) * η (t*k)) μ :=
    hint.comp_measurable (measurable_mul_const k)
  rw [h₁, integral_smul, A.integral_comp_comm hcomp, h₄, ← hA, NNReal.smul_def,
    RCLike.real_smul_eq_coe_smul (K := ℂ) ((modularCharacter k : ℝ≥0) : ℝ), map_smul, smul_smul]
  exact (congrArg (fun z : ℂ => z • A (∫ t, star (ζ t) * η t ∂μ))
    (show ((modularScale k * modularScale k : ℝ) : ℂ) * (((modularCharacter k : ℝ≥0) : ℝ) : ℂ) = 1 by
      exact_mod_cast modularScale_sq k)).trans (one_smul ℂ _)

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem norm_columnIn_translate (k : G) (ζ : L2) :
    ‖columnIn μ D (translateValue μ D k ζ)‖ = ‖columnIn μ D ζ‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_columnIn_sq, norm_columnIn_sq, integral_star_translate, D.alg.action.norm_apply]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateValue_add (k : G) (ζ η : L2) :
    translateValue μ D k (ζ+η) = translateValue μ D k ζ + translateValue μ D k η := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D k (ζ+η), translateValue_ae μ D k ζ,
    translateValue_ae μ D k η, Lp.coeFn_add (translateValue μ D k ζ) (translateValue μ D k η),
    (quasiMeasurePreserving_right μ k).ae (Lp.coeFn_add ζ η)] with t h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅, Pi.add_apply, ← smul_add]
  exact congrArg _ (map_add (D.alg.action.toMonoidHom k) _ _)

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateValue_smul (k : G) (c : ℂ) (ζ : L2) :
    translateValue μ D k (c • ζ) = c • translateValue μ D k ζ := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D k (c • ζ), translateValue_ae μ D k ζ,
    Lp.coeFn_smul c (translateValue μ D k ζ),
    (quasiMeasurePreserving_right μ k).ae (Lp.coeFn_smul c ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₃, Pi.smul_apply, h₂, h₄, Pi.smul_apply, D.alg.action.map_smul, smul_comm]

def translateLinear (k : G) : L2 →ₗ[ℂ] L2 where
  toFun := translateValue μ D k
  map_add' := translateValue_add μ D k
  map_smul' := translateValue_smul μ D k

def actCLM (k : G) : Space μ D →L[ℂ] Space μ D :=
  ((columnIn μ D : L2 →ₗ[ℂ] Space μ D) ∘ₗ translateLinear μ D k).extendOfNorm
    (columnIn μ D : L2 →ₗ[ℂ] Space μ D)

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem actCLM_columnIn (k : G) (ζ : L2) :
    actCLM μ D k (columnIn μ D ζ) = columnIn μ D (translateValue μ D k ζ) :=
  LinearMap.extendOfNorm_eq (denseRange_columnIn μ D)
    ⟨1, fun η => (norm_columnIn_translate μ D k η).le.trans_eq (one_mul _).symm⟩ ζ

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateValue_one (ζ : L2) : translateValue μ D 1 ζ = ζ := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D 1 ζ] with t ht
  rw [ht, modularScale_one, Complex.ofReal_one, one_smul, mul_one, D.alg.action.one_apply]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translateValue_mul (g k : G) (ζ : L2) :
    translateValue μ D (g*k) ζ = translateValue μ D g (translateValue μ D k ζ) := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D (g*k) ζ, translateValue_ae μ D g (translateValue μ D k ζ),
    (quasiMeasurePreserving_right μ g).ae (translateValue_ae μ D k ζ)] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, D.alg.action.map_smul, smul_smul, ← Complex.ofReal_mul, ← modularScale_mul, D.alg.action.mul_apply,
    mul_assoc]

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem actCLM_one (x : Space μ D) : actCLM μ D 1 x = x :=
  columnIn_ext μ D (actCLM μ D 1).continuous continuous_id (fun ζ => by
    rw [actCLM_columnIn, translateValue_one]; rfl) x

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem actCLM_mul (g k : G) (x : Space μ D) :
    actCLM μ D (g*k) x = actCLM μ D g (actCLM μ D k x) :=
  columnIn_ext μ D (actCLM μ D (g*k)).continuous
    ((actCLM μ D g).continuous.comp (actCLM μ D k).continuous) (fun ζ => by
    rw [Function.comp_apply, actCLM_columnIn, actCLM_columnIn, actCLM_columnIn, translateValue_mul]) x

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem norm_actCLM (k : G) (x : Space μ D) : ‖actCLM μ D k x‖ = ‖x‖ :=
  columnIn_ext μ D (actCLM μ D k).continuous.norm continuous_norm (fun ζ => by
    rw [actCLM_columnIn, norm_columnIn_translate]) x

def act (g : G) : Space μ D ≃ₗᵢ[ℂ] Space μ D where
  toLinearEquiv := { (actCLM μ D g).toLinearMap with
    invFun := actCLM μ D g⁻¹
    left_inv := fun x => by
      change actCLM μ D g⁻¹ (actCLM μ D g x) = x
      rw [← actCLM_mul, inv_mul_cancel, actCLM_one]
    right_inv := fun x => by
      change actCLM μ D g (actCLM μ D g⁻¹ x) = x
      rw [← actCLM_mul, mul_inv_cancel, actCLM_one] }
  norm_map' := norm_actCLM μ D g

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem columnIn_right (b : B) (ζ : L2) :
    right μ D b (columnIn μ D ζ) = columnIn μ D (rightCoeff μ D b ζ) :=
  val_injective μ D (column_comp_rho μ D ζ b)

omit [SecondCountableTopology G] [T2Space G] [SFinite μ] in
theorem translate_rightCoeff (g : G) (b : B) (ζ : L2) :
    translateValue μ D g (rightCoeff μ D b ζ) = rightCoeff μ D (α g b) (translateValue μ D g ζ) := by
  apply Lp.ext
  filter_upwards [translateValue_ae μ D g (rightCoeff μ D b ζ),
    rightCoeff_ae μ D (α g b) (translateValue μ D g ζ), translateValue_ae μ D g ζ,
    (quasiMeasurePreserving_right μ g).ae (rightCoeff_ae μ D b ζ)] with t h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_mul_assoc]
  exact congrArg _ (map_mul (D.alg.action.toMonoidHom g) _ _)

def equivariant : EquivariantHilbertModule D.alg.action where
  hilbert := coeffModule μ D
  act := act μ D
  act_one := actCLM_one μ D
  act_mul := actCLM_mul μ D
  act_right g x b := by
    change actCLM μ D g (right μ D b x) = right μ D (α g b) (actCLM μ D g x)
    exact columnIn_ext μ D (f := fun y => actCLM μ D g (right μ D b y))
      (g := fun y => right μ D (α g b) (actCLM μ D g y))
      ((actCLM μ D g).continuous.comp (right μ D b).continuous)
      ((right μ D (α g b)).continuous.comp (actCLM μ D g).continuous) (fun ζ => by
        rw [columnIn_right, actCLM_columnIn, actCLM_columnIn, columnIn_right,
          translate_rightCoeff]) x
  act_inner g x y := by
    change pair μ D (actCLM μ D g x) (actCLM μ D g y) = α g (pair μ D x y)
    have hc := continuous_pair μ D
    have hα : Continuous fun b : B => α g b :=
      (AddMonoidHomClass.isometry_of_norm (D.alg.action.toMonoidHom g) (D.alg.action.norm_apply g)).continuous
    refine isClosed_property ((denseRange_columnIn μ D).prodMap (denseRange_columnIn μ D))
      (isClosed_eq (hc.comp (((actCLM μ D g).continuous.comp continuous_fst).prodMk
        ((actCLM μ D g).continuous.comp continuous_snd))) (hα.comp hc)) (fun z => ?_) (x,y)
    change pair μ D (actCLM μ D g (columnIn μ D z.1)) (actCLM μ D g (columnIn μ D z.2)) =
      α g (pair μ D (columnIn μ D z.1) (columnIn μ D z.2))
    rw [actCLM_columnIn, actCLM_columnIn, pair_columnIn, pair_columnIn, integral_star_translate]

end Bost.Criterion.Gamma.Regular
