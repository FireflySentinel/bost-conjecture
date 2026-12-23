module

public import Bost.Criterion.Gamma.CutoffIsometry
public import Bost.Criterion.Gamma.CompactDense
public import Bost.Criterion.Gamma.Equivariant
public import Bost.Criterion.Gamma.Crossed
public import Bost.Criterion.Haar.Objects

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace ZeroAtInfty Pointwise MultiplierAlgebra

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Haar TopSide Criterion.Haar Criterion.Gamma
  Criterion.Gamma.Regular

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
  {L : CocompactSubspace G S} (c : Cutoff μ L)

local notation "D" => spaceObj (G := G) ℂ L

set_option quotPrecheck false in
local notation "H" => faithfulCoefficientHilbert (spaceObj (G := G) ℂ L).alg.carrier

def pointRep : C₀(L, ℂ) →⋆ₙₐ[ℂ] (H →L[ℂ] H) :=
  faithfulCoefficientRepresentation (spaceObj (G := G) ℂ L).alg.carrier

def pointOp (d : C₀(L, ℂ)) : H →L[ℂ] Lp H 2 μ :=
  (cutoffIsometry c (pointRep (G := G) (L := L))).comp (pointRep (G := G) (L := L) d)

def pointFunction (d : C₀(L, ℂ)) (t : G) : C₀(L, ℂ) :=
  (modularWeight t : ℂ) • (cutoffRootAt c t * d)

omit [μ.IsHaarMeasure] [μ.InnerRegular] [SFinite μ] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ProperSMul G S] in
theorem continuous_pointFunction (d : C₀(L, ℂ)) : Continuous (pointFunction c d) :=
  (Complex.continuous_ofReal.comp continuous_modularWeight).smul
    ((continuous_cutoffRootAt c).mul continuous_const)

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [μ.IsHaarMeasure] [μ.InnerRegular]
  [SFinite μ] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] in
theorem hasCompactSupport_pointFunction (d : C₀(L, ℂ)) (hd : HasCompactSupport d) :
    HasCompactSupport (pointFunction c d) := by
  let E := {g : G | (g • tsupport d ∩ tsupport c.function).Nonempty}
  have hE : IsCompact E := ProperSMul.isCompact_setOfPred_inter_nonempty hd c.compactSupport
  refine HasCompactSupport.intro hE fun x hx => ?_
  have h : cutoffRootAt c x * d = 0 := by
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change cutoffRootAt c x y * d y = 0
    by_cases hy : d y = 0
    · rw [hy, mul_zero]
    have hz : c.function (x • y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hm => hx ?_
      exact ⟨x • y, smul_mem_smul_set (subset_closure hy), hm⟩
    rw [cutoffRootAt_apply, hz, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
  rw [pointFunction, h, smul_zero]

theorem exists_column_eq_pointOp (d : C₀(L, ℂ)) (hd : HasCompactSupport d) :
    ∃ ζ : Lp (D).alg.carrier 2 μ, (ζ : G → C₀(L, ℂ)) =ᵐ[μ] pointFunction c d ∧
      column μ D ζ = pointOp c d := by
  have hm : MemLp (show G → (D).alg.carrier from pointFunction c d) 2 μ :=
    (continuous_pointFunction c d).memLp_of_hasCompactSupport
      (hasCompactSupport_pointFunction c d hd)
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  refine ContinuousLinearMap.ext fun h => ?_
  rw [column_apply]
  refine Lp.ext ?_
  filter_upwards [value_ae μ D (hm.toLp _) h, hm.coeFn_toLp,
    cutoffIsometry_ae c (pointRep (G := G) (L := L)) (pointRep (G := G) (L := L) d h)]
    with t h₁ h₂ h₃
  rw [h₁, h₂]
  refine Eq.trans ?_ h₃.symm
  change pointRep (G := G) (L := L) ((modularWeight t : ℂ) • (cutoffRootAt c t * d)) h =
    (modularWeight t : ℂ) • pointRep (G := G) (L := L) (cutoffRootAt c t)
      (pointRep (G := G) (L := L) d h)
  rw [map_smul, map_mul]
  rfl

theorem continuous_pointOp : Continuous (pointOp c) := by
  have h : Continuous fun d => pointRep (G := G) (L := L) d :=
    AddMonoidHomClass.continuous_of_bound (pointRep (G := G) (L := L)) 1 fun d =>
      (NonUnitalStarAlgHom.norm_apply_le _ d).trans (one_mul _).ge
  exact continuous_const.clm_comp h

theorem pointOp_mem (d : C₀(L, ℂ)) : pointOp c d ∈ Regular.space μ D := by
  have hc : IsClosed {d : C₀(L, ℂ) | pointOp c d ∈ Regular.space μ D} :=
    (space_closed μ D).preimage (continuous_pointOp c)
  refine closure_minimal (s := {d : C₀(L, ℂ) | HasCompactSupport d}) (fun e he => ?_) hc
    (compactlySupported_dense_c0 d)
  obtain ⟨ζ, -, h⟩ := exists_column_eq_pointOp c e he
  change pointOp c e ∈ Regular.space μ D
  rw [← h]
  exact column_mem μ D ζ

def pointVector (d : C₀(L, ℂ)) : Regular.Space μ D :=
  Regular.mk μ D (pointOp c d) (pointOp_mem c d)

theorem val_pointVector (d : C₀(L, ℂ)) : val μ D (pointVector c d) = pointOp c d := rfl

theorem adjoint_cutoffIsometry_pointRep (d : C₀(L, ℂ)) (h : H) :
    adjoint (cutoffIsometry c (pointRep (G := G) (L := L)))
        (cutoffIsometry c (pointRep (G := G) (L := L)) (pointRep (G := G) (L := L) d h)) =
      pointRep (G := G) (L := L) d h := by
  have hπ : Continuous fun e : C₀(L, ℂ) => pointRep (G := G) (L := L) e h :=
    (ContinuousLinearMap.apply ℂ H h).continuous.comp
      (representationCLM (pointRep (G := G) (L := L))).continuous
  have hc : IsClosed {e : C₀(L, ℂ) |
      adjoint (cutoffIsometry c (pointRep (G := G) (L := L)))
          (cutoffIsometry c (pointRep (G := G) (L := L)) (pointRep (G := G) (L := L) e h)) =
        pointRep (G := G) (L := L) e h} :=
    isClosed_eq ((adjoint (cutoffIsometry c (pointRep (G := G) (L := L)))).continuous.comp
      ((cutoffIsometry c (pointRep (G := G) (L := L))).continuous.comp hπ)) hπ
  exact closure_minimal (s := {e : C₀(L, ℂ) | HasCompactSupport e}) (fun e he =>
    adjoint_cutoffIsometry_apply_essential c (pointRep (G := G) (L := L)) e he h) hc
    (compactlySupported_dense_c0 d)

theorem pair_pointVector (d e : C₀(L, ℂ)) :
    pair μ D (pointVector c d) (pointVector c e) = (show C₀(L, ℂ) from star d * e) := by
  apply faithfulCoefficientRepresentation_injective (D).alg.carrier
  rw [rho_pair, val_pointVector, val_pointVector]
  change _ = pointRep (G := G) (L := L) (star d * e)
  rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun h => ?_
  change adjoint (pointOp c d) (cutoffIsometry c (pointRep (G := G) (L := L))
      (pointRep (G := G) (L := L) e h)) =
    adjoint (pointRep (G := G) (L := L) d) (pointRep (G := G) (L := L) e h)
  rw [pointOp, adjoint_comp, ContinuousLinearMap.comp_apply, adjoint_cutoffIsometry_pointRep]

theorem pointVector_add (d e : C₀(L, ℂ)) :
    pointVector c (d + e) = pointVector c d + pointVector c e := by
  refine val_injective μ D ?_
  rw [val_add, val_pointVector, val_pointVector, val_pointVector]
  change (cutoffIsometry c (pointRep (G := G) (L := L))).comp
      (pointRep (G := G) (L := L) (d + e)) = _
  rw [map_add, ContinuousLinearMap.comp_add]
  rfl

theorem pointVector_smul (r : ℂ) (d : C₀(L, ℂ)) :
    pointVector c (r • d) = r • pointVector c d := by
  refine val_injective μ D ?_
  rw [val_smul, val_pointVector, val_pointVector]
  change (cutoffIsometry c (pointRep (G := G) (L := L))).comp
      (pointRep (G := G) (L := L) (r • d)) = _
  rw [map_smul, ContinuousLinearMap.comp_smul]
  rfl

theorem norm_pointVector (d : C₀(L, ℂ)) : ‖pointVector c d‖ = ‖d‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := (coeffModule μ D).inner_norm (pointVector c d)
  refine h.symm.trans ?_
  change ‖pair μ D (pointVector c d) (pointVector c d)‖ = ‖d‖ ^ 2
  rw [pair_pointVector]
  change ‖star d * d‖ = ‖d‖ ^ 2
  exact (CStarRing.norm_star_mul_self (x := d)).trans (sq _).symm

def pointVectorCLM : C₀(L, ℂ) →L[ℂ] Regular.Space μ D :=
  LinearMap.mkContinuous
    { toFun := pointVector c
      map_add' := pointVector_add c
      map_smul' := pointVector_smul c } 1 fun d => (norm_pointVector c d).trans_le (one_mul _).ge

theorem pointVectorCLM_apply (d : C₀(L, ℂ)) : pointVectorCLM c d = pointVector c d := rfl

theorem pointVector_mul (d b : C₀(L, ℂ)) :
    pointVector c (d * b) = rightOp μ D (show (D).alg.carrier from b) (pointVector c d) := by
  refine val_injective μ D ?_
  rw [val_rightOp, val_pointVector, val_pointVector]
  change (cutoffIsometry c (pointRep (G := G) (L := L))).comp
      (pointRep (G := G) (L := L) (d * b)) =
    ((cutoffIsometry c (pointRep (G := G) (L := L))).comp
      (pointRep (G := G) (L := L) d)).comp (pointRep (G := G) (L := L) b)
  rw [map_mul]
  rfl

theorem pointVector_eq_columnIn (d : C₀(L, ℂ)) (ζ : Lp (D).alg.carrier 2 μ)
    (h : column μ D ζ = pointOp c d) : pointVector c d = columnIn μ D ζ :=
  val_injective μ D (by rw [val_pointVector, val_columnIn, h])

theorem multiplyOp_pointVector (m : 𝓜(ℂ, (D).alg.carrier)) (e : C₀(L, ℂ))
    (hm : ∀ a : C₀(L, ℂ), m.fst a = (show C₀(L, ℂ) from e * a)) (d : C₀(L, ℂ)) :
    multiplyOp μ D m (pointVector c d) = pointVector c (e * d) := by
  have hc : IsClosed {d : C₀(L, ℂ) |
      multiplyOp μ D m (pointVector c d) = pointVector c (e * d)} :=
    isClosed_eq ((multiplyOp μ D m).continuous.comp (pointVectorCLM c).continuous)
      ((pointVectorCLM c).continuous.comp (continuous_const.mul continuous_id))
  refine closure_minimal (s := {d : C₀(L, ℂ) | HasCompactSupport d}) (fun d hd => ?_) hc
    (compactlySupported_dense_c0 d)
  obtain ⟨ζ, hζ, h⟩ := exists_column_eq_pointOp c d hd
  obtain ⟨η, hη, h'⟩ := exists_column_eq_pointOp c (e * d) (HasCompactSupport.mul_left hd)
  change multiplyOp μ D m (pointVector c d) = pointVector c (e * d)
  rw [pointVector_eq_columnIn c d ζ h, pointVector_eq_columnIn c (e * d) η h',
    multiplyOp_columnIn]
  refine congrArg (columnIn μ D) (Lp.ext ?_)
  filter_upwards [multiply_ae μ D m ζ, hζ, hη] with t h₁ h₂ h₃
  rw [h₁, h₃]
  refine (congrArg m.fst h₂).trans ((hm _).trans ?_)
  change e * ((modularWeight t : ℂ) • (cutoffRootAt c t * d)) =
    (modularWeight t : ℂ) • (cutoffRootAt c t * (e * d))
  rw [mul_smul_comm, mul_left_comm]

omit [SecondCountableTopology G] [T2Space G] [BorelSpace G] [IsHaarMeasure μ] [InnerRegular μ]
  [SFinite μ] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ProperSMul G S]
  [MeasurableSpace G] [LocallyCompactSpace G] [IsTopologicalGroup G] in
theorem action_pointRoot (g t : G) (f : C₀(L, ℂ)) :
    zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) g
        (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) (t * g)⁻¹ f) =
      zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) t⁻¹ f := by
  rw [← IsometricAction.mul_apply, mul_inv_rev, mul_inv_cancel_left]

theorem act_pointVector (g : G) (d : C₀(L, ℂ)) :
    actCLM μ D g (pointVector c d) =
      pointVector c (zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ) g d) := by
  let α := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := L) (A := ℂ)
  have hα : Continuous fun d => α g d :=
    (AddMonoidHomClass.isometry_of_norm (α.toMonoidHom g) (α.norm_apply g)).continuous
  have hc : IsClosed {d : C₀(L, ℂ) |
      actCLM μ D g (pointVector c d) = pointVector c (α g d)} :=
    isClosed_eq ((actCLM μ D g).continuous.comp (pointVectorCLM c).continuous)
      ((pointVectorCLM c).continuous.comp hα)
  refine closure_minimal (s := {d : C₀(L, ℂ) | HasCompactSupport d}) (fun d hd => ?_) hc
    (compactlySupported_dense_c0 d)
  have hgd : HasCompactSupport (α g d) := by
    have h : (α g d : L → ℂ) = d ∘ (Homeomorph.smul (g⁻¹ : G) : L ≃ₜ L) := rfl
    rw [h]
    exact hd.comp_homeomorph _
  obtain ⟨ζ, hζ, h⟩ := exists_column_eq_pointOp c d hd
  obtain ⟨η, hη, h'⟩ := exists_column_eq_pointOp c (α g d) hgd
  change actCLM μ D g (pointVector c d) = pointVector c (α g d)
  rw [pointVector_eq_columnIn c d ζ h, pointVector_eq_columnIn c (α g d) η h', actCLM_columnIn]
  refine congrArg (columnIn μ D) (Lp.ext ?_)
  filter_upwards [translateValue_ae μ D g ζ, (quasiMeasurePreserving_right μ g).ae hζ, hη]
    with t h₁ h₂ h₃
  rw [h₁, h₃]
  refine (congrArg (fun z => (modularScale g : ℂ) • (D).alg.action g z) h₂).trans ?_
  change (modularScale g : ℂ) • α g ((modularWeight (t * g) : ℂ) • (cutoffRootAt c (t * g) * d)) =
    (modularWeight t : ℂ) • (cutoffRootAt c t * α g d)
  have hr : α g (cutoffRootAt c (t * g)) = cutoffRootAt c t := action_pointRoot g t (cutoffRoot c)
  have hw : modularScale g * modularWeight g = 1 := by
    have h1 : modularWeight g = Real.sqrt (modularCharacter g : ℝ≥0) := by
      have h2 := modularWeight_sq g
      have h3 : 0 ≤ modularWeight g := by
        rw [modularWeight, modularPower]
        exact Real.rpow_nonneg (NNReal.coe_nonneg _) _
      rw [← h2, Real.sqrt_mul_self h3]
    rw [h1, modularScale, inv_mul_cancel₀]
    exact (Real.sqrt_pos.mpr (modularCharacter_real_pos g)).ne'
  have hs : (modularScale g : ℂ) * (modularWeight (t * g) : ℂ) = (modularWeight t : ℂ) := by
    rw [modularWeight_mul, ← Complex.ofReal_mul, mul_left_comm, hw, mul_one]
  have hmul : α g (cutoffRootAt c (t * g) * d) = α g (cutoffRootAt c (t * g)) * α g d :=
    map_mul (α.toMonoidHom g) _ _
  rw [α.map_smul, smul_smul, hs, hmul, hr]

end Bost.Criterion.GammaLift
