module

public import Bost.Criterion.Gamma.DescentData
public import Bost.Analytic.HilbertModule
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.RealCStar.Foundation
public import Bost.KK.RealCStar.Basic
public import Bost.Criterion.Universal.L2Module
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.InnerProductSpace.Adjoint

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


omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem rho_norm (b : B) : ‖ρ b‖ = ‖b‖ :=
  NonUnitalStarAlgHom.norm_map (ρ) (faithfulCoefficientRepresentation_injective B) b

def rhoCLM : B →L[ℂ] (H →L[ℂ] H) :=
  ({ toFun := ρ
     map_add' := map_add (ρ)
     map_smul' := map_smul (ρ) } : B →ₗ[ℂ] (H →L[ℂ] H)).mkContinuous 1
    (fun b => ((rho_norm D b).trans (one_mul _).symm).le)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem rhoCLM_apply (b : B) : rhoCLM D b = ρ b := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem rho_adjoint (b : B) : adjoint (ρ b) = ρ (star b) := by
  rw [map_star, ContinuousLinearMap.star_eq_adjoint]

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
theorem valueMemLp (ζ : L2) (h : H) : MemLp (fun t => ρ (ζ t) h) 2 μ := by
  have hc : Continuous fun b : B => ρ b h :=
    (ContinuousLinearMap.apply ℂ H h).continuous.comp (rhoCLM D).continuous
  refine MemLp.of_le_mul (c := ‖h‖) (Lp.memLp ζ)
    (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ)) (Eventually.of_forall fun t => ?_)
  calc ‖ρ (ζ t) h‖ ≤ ‖ρ (ζ t)‖ * ‖h‖ := (ρ (ζ t)).le_opNorm h
    _ = ‖h‖ * ‖ζ t‖ := by rw [rho_norm, mul_comm]

def value (ζ : L2) (h : H) : 𝒱 := (valueMemLp μ D ζ h).toLp _

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [BorelSpace G] in
theorem value_ae (ζ : L2) (h : H) : (value μ D ζ h : G → H) =ᵐ[μ] fun t => ρ (ζ t) h :=
  MemLp.coeFn_toLp _

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem value_norm (ζ : L2) (h : H) : ‖value μ D ζ h‖ ≤ ‖ζ‖ * ‖h‖ := by
  rw [mul_comm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [value_ae μ D ζ h] with t ht
  rw [ht]
  calc ‖ρ (ζ t) h‖ ≤ ‖ρ (ζ t)‖ * ‖h‖ := (ρ (ζ t)).le_opNorm h
    _ = ‖h‖ * ‖ζ t‖ := by rw [rho_norm, mul_comm]

def valueLinear : L2 →ₗ[ℂ] H →ₗ[ℂ] 𝒱 :=
  LinearMap.mk₂ ℂ (value μ D)
    (fun ζ η h => by
      apply Lp.ext
      filter_upwards [value_ae μ D (ζ+η) h, value_ae μ D ζ h, value_ae μ D η h,
        Lp.coeFn_add ζ η, Lp.coeFn_add (value μ D ζ h) (value μ D η h)] with t h₁ h₂ h₃ h₄ h₅
      rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, map_add, _root_.add_apply])
    (fun c ζ h => by
      apply Lp.ext
      filter_upwards [value_ae μ D (c • ζ) h, value_ae μ D ζ h, Lp.coeFn_smul c ζ,
        Lp.coeFn_smul c (value μ D ζ h)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply, map_smul, _root_.smul_apply])
    (fun ζ h k => by
      apply Lp.ext
      filter_upwards [value_ae μ D ζ (h+k), value_ae μ D ζ h, value_ae μ D ζ k,
        Lp.coeFn_add (value μ D ζ h) (value μ D ζ k)] with t h₁ h₂ h₃ h₄
      rw [h₁, h₄, Pi.add_apply, h₂, h₃, map_add])
    (fun c ζ h => by
      apply Lp.ext
      filter_upwards [value_ae μ D ζ (c • h), value_ae μ D ζ h,
        Lp.coeFn_smul c (value μ D ζ h)] with t h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂, map_smul])

def column : L2 →L[ℂ] (H →L[ℂ] 𝒱) :=
  (valueLinear μ D).mkContinuous₂ 1 (fun ζ h => by
    rw [one_mul]
    exact value_norm μ D ζ h)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem column_apply (ζ : L2) (h : H) : column μ D ζ h = value μ D ζ h := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pairing_integrable (ζ η : L2) : Integrable (fun t => star (ζ t) * η t) μ := by
  have hf : MemLp (fun t => ‖ζ t‖) 2 μ := (Lp.memLp ζ).norm
  have hg : MemLp (fun t => ‖η t‖) 2 μ := (Lp.memLp η).norm
  have : ENNReal.HolderTriple (2:ℝ≥0∞) 2 1 := inferInstance
  have hmul : Integrable (fun t => ‖ζ t‖*‖η t‖) μ := memLp_one_iff_integrable.mp (hf.mul hg)
  refine hmul.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable ζ)).mul
      (Lp.aestronglyMeasurable η)
  · exact (norm_mul_le _ _).trans_eq (by rw [norm_star])

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem adjoint_column_comp (ζ η : L2) :
    (adjoint (column μ D ζ)).comp (column μ D η) = ρ (∫ t, star (ζ t) * η t ∂μ) := by
  apply ContinuousLinearMap.ext
  intro k
  apply ext_inner_left ℂ
  intro h
  let T : B →L[ℂ] ℂ :=
    (innerSL ℂ h).comp ((ContinuousLinearMap.apply ℂ H k).comp (rhoCLM D))
  have hT (b : B) : T b = ⟪h, ρ b k⟫_ℂ := rfl
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, ← hT,
    ← T.integral_comp_comm (pairing_integrable μ D ζ η), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [value_ae μ D ζ h, value_ae μ D η k] with t h₁ h₂
  change ⟪value μ D ζ h t, value μ D η k t⟫_ℂ = T (star (ζ t) * η t)
  rw [h₁, h₂, hT, map_mul, ← rho_adjoint, mul_apply_eq_comp, adjoint_inner_right]

def space : Submodule ℂ (H →L[ℂ] 𝒱) :=
  (LinearMap.range (column μ D : L2 →ₗ[ℂ] (H →L[ℂ] 𝒱))).topologicalClosure

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem space_closed : IsClosed (space μ D : Set (H →L[ℂ] 𝒱)) :=
  Submodule.isClosed_topologicalClosure _

def Space : Type (max u v) := ↥(space μ D)

instance : NormedAddCommGroup (Space μ D) := inferInstanceAs (NormedAddCommGroup ↥(space μ D))

instance : NormedSpace ℂ (Space μ D) where
  toModule := (space μ D).module
  norm_smul_le c x := ContinuousLinearMap.opNorm_smul_le c (show ↥(space μ D) from x).val

instance : CompleteSpace (Space μ D) := (space_closed μ D).completeSpace_coe

def val (S : Space μ D) : H →L[ℂ] 𝒱 := (show ↥(space μ D) from S).val

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_injective : Function.Injective (val μ D) := fun _ _ h => Subtype.ext h

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_norm (S : Space μ D) : ‖val μ D S‖ = ‖S‖ := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_add (S T : Space μ D) : val μ D (S+T) = val μ D S + val μ D T := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_smul (c : ℂ) (S : Space μ D) : val μ D (c • S) = c • val μ D S := rfl

def valCLM : Space μ D →L[ℂ] (H →L[ℂ] 𝒱) :=
  LinearMap.mkContinuous
    { toFun := val μ D
      map_add' := val_add μ D
      map_smul' := val_smul μ D }
    1 (fun S => (val_norm μ D S).le.trans_eq (one_mul _).symm)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem continuous_val : Continuous (val μ D) := (valCLM μ D).continuous

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem column_mem (ζ : L2) : column μ D ζ ∈ space μ D :=
  Submodule.le_topologicalClosure _ ⟨ζ, rfl⟩

def mk (T : H →L[ℂ] 𝒱) (h : T ∈ space μ D) : Space μ D := ⟨T, h⟩

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_mk (T : H →L[ℂ] 𝒱) (h : T ∈ space μ D) : val μ D (mk μ D T h) = T := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_mem (S : Space μ D) : val μ D S ∈ space μ D := (show ↥(space μ D) from S).property

def columnIn : L2 →L[ℂ] Space μ D :=
  LinearMap.mkContinuous
    { toFun := fun ζ => mk μ D (column μ D ζ) (column_mem μ D ζ)
      map_add' := fun ζ η => val_injective μ D (by rw [val_mk, val_add, val_mk, val_mk, map_add])
      map_smul' := fun c ζ => val_injective μ D (by
        rw [RingHom.id_apply, val_mk, val_smul, val_mk, map_smul]) }
    1 (fun ζ => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound (column μ D ζ) (norm_nonneg ζ) (value_norm μ D ζ))

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_columnIn (ζ : L2) : val μ D (columnIn μ D ζ) = column μ D ζ := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem denseRange_columnIn : DenseRange (columnIn μ D) := by
  intro x
  change (show ↥(space μ D) from x) ∈ closure (Set.range fun ζ : L2 =>
    (⟨column μ D ζ, column_mem μ D ζ⟩ : ↥(space μ D)))
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change val μ D x ∈ closure _
  have he : Subtype.val '' Set.range (fun ζ : L2 =>
      (⟨column μ D ζ, column_mem μ D ζ⟩ : ↥(space μ D))) = Set.range (column μ D) := by
    rw [← Set.range_comp]
    rfl
  rw [he]
  exact val_mem μ D x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem columnIn_ext {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Space μ D → E}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ ζ, f (columnIn μ D ζ) = g (columnIn μ D ζ))
    (x : Space μ D) : f x = g x :=
  isClosed_property (denseRange_columnIn μ D) (isClosed_eq hf hg) h x

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem space_induction {p : (H →L[ℂ] 𝒱) → Prop} (hc : IsClosed {S | p S})
    (h : ∀ ζ : L2, p (column μ D ζ)) {S : H →L[ℂ] 𝒱} (hS : S ∈ space μ D) : p S :=
  closure_minimal (by rintro _ ⟨ζ, rfl⟩; exact h ζ) hc hS

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] in
theorem rho_range_closed : IsClosed (Set.range (ρ)) :=
  (AddMonoidHomClass.isometry_of_norm (ρ) (rho_norm D)).isClosedEmbedding.isClosed_range

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem adjoint_comp_mem_range {S S' : H →L[ℂ] 𝒱} (hS : S ∈ space μ D) (hS' : S' ∈ space μ D) :
    ∃ b, ρ b = (adjoint S).comp S' := by
  have h₁ (ζ : L2) : (adjoint (column μ D ζ)).comp S' ∈ Set.range (ρ) := by
    refine space_induction μ D (p := fun T => (adjoint (column μ D ζ)).comp T ∈ Set.range (ρ))
      ((rho_range_closed D).preimage (continuous_const.clm_comp continuous_id)) (fun η => ?_) hS'
    exact ⟨_, (adjoint_column_comp μ D ζ η).symm⟩
  exact space_induction μ D (p := fun T => (adjoint T).comp S' ∈ Set.range (ρ))
    ((rho_range_closed D).preimage (adjoint.continuous.clm_comp continuous_const)) h₁ hS

def pair (S S' : Space μ D) : B :=
  (adjoint_comp_mem_range μ D (val_mem μ D S) (val_mem μ D S')).choose

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem rho_pair (S S' : Space μ D) : ρ (pair μ D S S') = (adjoint (val μ D S)).comp (val μ D S') :=
  (adjoint_comp_mem_range μ D (val_mem μ D S) (val_mem μ D S')).choose_spec

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem continuous_pair : Continuous fun z : Space μ D × Space μ D => pair μ D z.1 z.2 := by
  have h : Isometry (ρ) := AddMonoidHomClass.isometry_of_norm (ρ) (rho_norm D)
  apply h.isEmbedding.continuous_iff.mpr
  have hc : Continuous fun z : Space μ D × Space μ D => (adjoint (val μ D z.1)).comp (val μ D z.2) :=
    (adjoint.continuous.comp ((continuous_val μ D).comp continuous_fst)).clm_comp
      ((continuous_val μ D).comp continuous_snd)
  exact hc.congr (fun z => (rho_pair μ D z.1 z.2).symm)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_columnIn (ζ η : L2) :
    pair μ D (columnIn μ D ζ) (columnIn μ D η) = ∫ t, star (ζ t) * η t ∂μ :=
  faithfulCoefficientRepresentation_injective B (by
    rw [rho_pair, val_columnIn, val_columnIn, adjoint_column_comp])

def rightCoeff (b : B) : L2 →L[ℂ] L2 := ((ContinuousLinearMap.mul ℂ B).flip b).compLpL 2 μ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem rightCoeff_ae (b : B) (ζ : L2) : (rightCoeff μ D b ζ : G → B) =ᵐ[μ] fun t => ζ t * b :=
  ((ContinuousLinearMap.mul ℂ B).flip b).coeFn_compLpL ζ

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem column_comp_rho (ζ : L2) (b : B) :
    (column μ D ζ).comp (ρ b) = column μ D (rightCoeff μ D b ζ) := by
  apply ContinuousLinearMap.ext
  intro h
  change value μ D ζ (ρ b h) = value μ D (rightCoeff μ D b ζ) h
  apply Lp.ext
  filter_upwards [value_ae μ D ζ (ρ b h), value_ae μ D (rightCoeff μ D b ζ) h,
    rightCoeff_ae μ D b ζ] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_mul, mul_apply_eq_comp]

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem comp_rho_mem (b : B) {S : H →L[ℂ] 𝒱} (hS : S ∈ space μ D) : S.comp (ρ b) ∈ space μ D := by
  refine space_induction μ D (p := fun T => T.comp (ρ b) ∈ space μ D)
    ((space_closed μ D).preimage (continuous_id.clm_comp continuous_const)) (fun ζ => ?_) hS
  rw [column_comp_rho]
  exact column_mem μ D _

def rightLinear (b : B) : Space μ D →ₗ[ℂ] Space μ D where
  toFun S := mk μ D ((val μ D S).comp (ρ b)) (comp_rho_mem μ D b (val_mem μ D S))
  map_add' S T := val_injective μ D (by
    rw [val_mk, val_add, val_add, val_mk, val_mk, ContinuousLinearMap.add_comp])
  map_smul' c S := val_injective μ D (by
    rw [RingHom.id_apply, val_mk, val_smul, val_smul, val_mk, ContinuousLinearMap.smul_comp])

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem rightLinear_bound (b : B) (S : Space μ D) : ‖rightLinear μ D b S‖ ≤ ‖b‖ * ‖S‖ := by
  change ‖(val μ D S).comp (ρ b)‖ ≤ ‖b‖ * ‖val μ D S‖
  exact (opNorm_comp_le _ _).trans_eq (by rw [rho_norm, mul_comm])

def rightOp (b : B) : Space μ D →L[ℂ] Space μ D :=
  (rightLinear μ D b).mkContinuous ‖b‖ (rightLinear_bound μ D b)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_rightOp (b : B) (S : Space μ D) : val μ D (rightOp μ D b S) = (val μ D S).comp (ρ b) := rfl

def rightBilinear : B →ₗ[ℂ] (Space μ D →L[ℂ] Space μ D) where
  toFun := rightOp μ D
  map_add' b c := by
    refine ContinuousLinearMap.ext fun S => val_injective μ D ?_
    rw [_root_.add_apply, val_add, val_rightOp, val_rightOp, val_rightOp, map_add,
      ContinuousLinearMap.comp_add]
  map_smul' r b := by
    refine ContinuousLinearMap.ext fun S => val_injective μ D ?_
    rw [RingHom.id_apply, _root_.smul_apply, val_smul, val_rightOp, val_rightOp, map_smul,
      ContinuousLinearMap.comp_smul]

def right : B →L[ℂ] (Space μ D →L[ℂ] Space μ D) :=
  (rightBilinear μ D).mkContinuous 1 fun b => by
    rw [one_mul]
    exact (rightLinear μ D b).mkContinuous_norm_le (norm_nonneg b) (rightLinear_bound μ D b)

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem val_right (b : B) (S : Space μ D) : val μ D (right μ D b S) = (val μ D S).comp (ρ b) := rfl

omit [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] in
theorem pair_self_isPos (S : Space μ D) : IsPos (pair μ D S S) := by
  have hB : IsCStar ℂ B := D.admissible.2.1
  have hcol (ζ : L2) : IsPos (pair μ D (columnIn μ D ζ) (columnIn μ D ζ)) := by
    rw [pair_columnIn]
    exact integral_isPos hB _ (pairing_integrable μ D ζ ζ)
      (Eventually.of_forall fun t => isPos_star_mul_self _)
  exact isClosed_property (denseRange_columnIn μ D) ((isClosed_isPos hB).preimage
    ((continuous_pair μ D).comp (continuous_id.prodMk continuous_id))) hcol S

def coeffModule : HilbertModule ℂ B where
  V := Space μ D
  right := right μ D
  right_mul b c S := by
    refine val_injective μ D ?_
    rw [val_right, val_right, val_right, map_mul]
    rfl
  right_bound b S := rightLinear_bound μ D b S
  inner := pair μ D
  inner_add x y z := by
    apply faithfulCoefficientRepresentation_injective B
    rw [map_add, rho_pair, rho_pair, rho_pair, val_add]
    exact ContinuousLinearMap.comp_add _ _ _
  inner_smul r x y := by
    apply faithfulCoefficientRepresentation_injective B
    rw [map_smul, rho_pair, rho_pair, val_smul]
    exact ContinuousLinearMap.comp_smul _ _ _
  inner_right x y b := by
    apply faithfulCoefficientRepresentation_injective B
    rw [map_mul, rho_pair, rho_pair, val_right]
    rfl
  inner_star x y := by
    apply faithfulCoefficientRepresentation_injective B
    rw [map_star, rho_pair, rho_pair, ContinuousLinearMap.star_eq_adjoint, adjoint_comp,
      adjoint_adjoint]
  inner_positive x := pair_self_isPos μ D x
  inner_norm x := by
    rw [← rho_norm, rho_pair, norm_adjoint_comp_self, sq]
    rfl
  inner_bound x y := by
    rw [← rho_norm, rho_pair]
    exact (opNorm_comp_le _ _).trans_eq (by rw [adjoint.norm_map]; rfl)

end Bost.Criterion.Gamma.Regular
