module

public import Bost.Almost.InducedCoefficients
public import Bost.Analytic.CompactCosetProjection
public import Bost.Criterion.Haar.StageCutoff
public import Bost.Criterion.Haar.StageEquivalence
public import Bost.KK.ScalarIndex.Object
public import Bost.MeyerNest.ClosedInductionFunctor
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public noncomputable section

open CategoryTheory Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped Pointwise ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Criterion.Haar

open Analytic KK Lafforgue.Dirac MeyerNest Statement TopSide

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G)

abbrev CompactInducedOrbit := ULift.{u} (G ⧸ K)


local instance orbitContinuousSMul : ContinuousSMul G (CompactInducedOrbit.{u,v} K) where
  continuous_smul := Homeomorph.ulift.symm.continuous.comp
    (continuous_fst.smul (Homeomorph.ulift.continuous.comp continuous_snd))

omit [SecondCountableTopology G] in
theorem orbitProperSMul (hK : IsCompact (K : Set G)) : ProperSMul G (CompactInducedOrbit.{u,v} K) where
  isProperMap_smul_pair := by
    let e : (CompactInducedOrbit.{u,v} K) ≃ₜ (G ⧸ K) := Homeomorph.ulift
    let h := (properSMul_compactCoset K hK).isProperMap_smul_pair
    exact ((e.symm.prodCongr e.symm).isProperMap.comp h).comp
      ((Homeomorph.refl G).prodCongr e).isProperMap

def compactInducedOrbitStage : CocompactSubspace G (CompactInducedOrbit.{u,v} K) where
  carrier := univ
  smul_mem _ _ _ := mem_univ _
  isClosed := isClosed_univ
  exists_isCompact := by
    refine ⟨{ULift.up (QuotientGroup.mk (1 : G))}, isCompact_singleton, ?_⟩
    intro z _
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective z.down
    refine ⟨g, mem_univ _, _, mem_singleton _, ULift.down_injective ?_⟩
    change QuotientGroup.mk (g*1) = z.down
    rw [mul_one,hg]

def orbitHomeomorph : (G ⧸ K) ≃ₜ compactInducedOrbitStage.{u,v} K :=
  Homeomorph.ulift.symm.trans (Homeomorph.Set.univ (CompactInducedOrbit.{u,v} K)).symm

def compactInducedOrbitPoint (g : G) : compactInducedOrbitStage.{u,v} K :=
  orbitHomeomorph K (QuotientGroup.mk g)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compactInducedOrbitPoint_smul (g x : G) :
    g • compactInducedOrbitPoint K x = compactInducedOrbitPoint.{u,v} K (g*x) := rfl

variable [hK : IsClosed (K : Set G)]

local instance : LocallyCompactSpace K := hK.locallyCompactSpace

local instance orbitT2Space : T2Space (CompactInducedOrbit.{u,v} K) :=
  (Homeomorph.ulift.symm : (G ⧸ K) ≃ₜ (CompactInducedOrbit.{u,v} K)).t2Space

local instance orbitLocallyCompactSpace : LocallyCompactSpace (CompactInducedOrbit.{u,v} K) :=
  (Homeomorph.ulift : (CompactInducedOrbit.{u,v} K) ≃ₜ (G ⧸ K)).locallyCompactSpace_iff.mpr inferInstance

local instance orbitSecondCountableTopology : SecondCountableTopology (CompactInducedOrbit.{u,v} K) :=
  (Homeomorph.ulift : (CompactInducedOrbit.{u,v} K) ≃ₜ (G ⧸ K)).secondCountableTopology


def orbitScalarUp (f : C₀((compactInducedOrbitStage.{u,v} K),ℂ)) : C₀(G ⧸ K,(ScalarIndex.scalarObj.{max u v,v} ℂ G).alg.carrier) where
  toFun q := ULift.up (f (orbitHomeomorph K q))
  continuous_toFun := Homeomorph.ulift.symm.continuous.comp
    (f.continuous.comp (orbitHomeomorph K).continuous)
  zero_at_infty' := (Homeomorph.ulift.symm.continuous.tendsto (0:ℂ)).comp
    (f.zero_at_infty'.comp (isProperMap_iff_tendsto_cocompact.mp (orbitHomeomorph K).isProperMap).2)

def compactInducedOrbitHom : EquivHom (spaceObj ℂ (compactInducedOrbitStage.{u,v} K)) ((ScalarIndex.scalarObj.{max u v,v} ℂ K).ind K) where
  toHom := {
    toFun f := globalInducedHom K (ScalarIndex.scalarObj.{max u v,v} ℂ G).alg.action (orbitScalarUp K f)
    map_zero' := by apply Subtype.ext; exact BoundedContinuousFunction.ext fun _ => rfl
    map_add' _ _ := by apply Subtype.ext; exact BoundedContinuousFunction.ext fun _ => rfl
    map_mul' _ _ := by apply Subtype.ext; exact BoundedContinuousFunction.ext fun _ => rfl
    map_smul' _ _ := by apply Subtype.ext; exact BoundedContinuousFunction.ext fun _ => rfl
    map_star' _ := by apply Subtype.ext; exact BoundedContinuousFunction.ext fun _ => rfl }
  equivariant _ _ := Subtype.ext (BoundedContinuousFunction.ext fun _ => rfl)

variable {S : Type (max u v)} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

def orbitClassifying (hC : IsCompact (K : Set G)) (hS : IsEGModel G S) :
    Σ Z : CocompactSubspace G S, Top.StageMap (compactInducedOrbitStage.{u,v} K) Z := by
  letI : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
  let h := Top.StageMap.exists_map (compactInducedOrbitStage.{u,v} K) hS
  exact ⟨Classical.choose h,Classical.choice (Classical.choose_spec h)⟩

variable [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsHaarMeasure ν]

attribute [local instance] Top.group

def compactInducedTopClass (hC : IsCompact (K : Set G)) (hS : IsEGModel G S)
    (D : Obj.{max u v} ℂ K) (x : (ScalarIndex.scalarObj.{max u v,v} ℂ K) ⟶ D) : Top.space S (D.ind K) := by
  letI : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
  let f := orbitClassifying K hC hS
  exact Top.stage f.1 (D.ind K)
    (ofHom f.2.pull ≫ ofHom (compactInducedOrbitHom K) ≫
      (ClosedInduction.indFunctor K ν).map x)

section Assembly

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  {R : Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{max u v}} [R.Additive]
  (η : lift μ 0 ⟶ R)

theorem assemble_compactInducedTopClass (hC : IsCompact (K : Set G)) (hS : IsEGModel G S)
    (D : Obj.{max u v} ℂ K) (x : (ScalarIndex.scalarObj.{max u v,v} ℂ K) ⟶ D) :
    letI : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
    ((family μ S).transform η).assemble (D.ind K) (compactInducedTopClass K ν hC hS D x) =
      R.map ((ClosedInduction.indFunctor K ν).map x)
        (R.map (ofHom (compactInducedOrbitHom K)) (η.app _ (point μ ℂ (compactInducedOrbitStage.{u,v} K)))) := by
  let : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
  let f := orbitClassifying K hC hS
  let p := ofHom (f.2.pull (𝕜 := ℂ))
  let q := ofHom (compactInducedOrbitHom K)
  let r : (ScalarIndex.scalarObj.{max u v,v} ℂ K).ind K ⟶ D.ind K :=
    (ClosedInduction.indFunctor K ν).map x
  change ((family μ S).transform η).assemble (D.ind K)
    (Top.stage f.1 (D.ind K) (p ≫ q ≫ r)) = _
  rw [Top.Family.assemble_stage, Functor.map_comp, ConcreteCategory.comp_apply,
    Functor.map_comp, ConcreteCategory.comp_apply]
  apply congrArg (fun z => R.map r (R.map q z))
  change R.map p (η.app _ (point μ ℂ f.1)) = η.app _ (point μ ℂ (compactInducedOrbitStage.{u,v} K))
  have hn := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (η.naturality p)) (point μ ℂ f.1)
  exact hn.symm.trans (congrArg (η.app _) (Top.StageMap.pullPoint f.2))

end Assembly

section Cutoff

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  (c : Cutoff μ (compactInducedOrbitStage.{u,v} K))

def compactInducedCutoffVector (g : G) : ℝ :=
  Real.sqrt (c.function (compactInducedOrbitPoint K g))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] [BorelSpace G] in
theorem compactInducedCutoffVector_right (g : G) (k : K) :
    compactInducedCutoffVector K μ c (g*k) = compactInducedCutoffVector K μ c g := by
  unfold compactInducedCutoffVector compactInducedOrbitPoint
  rw [QuotientGroup.mk_mul_of_mem g k.property]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] [BorelSpace G] in
theorem compactInducedCutoffVector_continuous : Continuous (compactInducedCutoffVector K μ c) :=
  Real.continuous_sqrt.comp (c.function.continuous.comp
    ((orbitHomeomorph K).continuous.comp QuotientGroup.continuous_mk))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] [BorelSpace G] in
theorem compactInducedCutoffVector_hasCompactSupport (hC : IsCompact (K : Set G)) :
    HasCompactSupport (compactInducedCutoffVector K μ c) := by
  have hp : IsProperMap (compactInducedOrbitPoint.{u,v} K) :=
    (orbitHomeomorph K).isProperMap.comp (isProperMap_compactCosetProjection K hC)
  apply HasCompactSupport.of_support_subset_isCompact (hp.isCompact_preimage c.compactSupport)
  intro g hg
  apply subset_tsupport
  intro h
  exact hg (by simp only [compactInducedCutoffVector,h,Real.sqrt_zero])

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] in
theorem compactInducedCutoffVector_integral :
    ∫ g, compactInducedCutoffVector K μ c g ^ 2 ∂μ.inv = 1 := by
  rw [Measure.inv_def]
  calc
    _ = ∫ g : G, compactInducedCutoffVector K μ c g⁻¹ ^ 2 ∂μ :=
      (MeasurableEquiv.inv G).measurableEmbedding.integral_map
        (μ := μ) (fun g => compactInducedCutoffVector K μ c g ^ 2)
    _ = ∫ g : G, c.function (g⁻¹ • compactInducedOrbitPoint K 1) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all μ fun g => ?_
      dsimp only [compactInducedCutoffVector]
      rw [Real.sq_sqrt (c.nonneg _),compactInducedOrbitPoint_smul,mul_one]
    _ = 1 := c.normalize _

omit [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] [BorelSpace G] in
theorem compactInducedCutoffCoefficient_kernel (hC : IsCompact (K : Set G)) (x y : G) :
    letI : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
    Real.sqrt (modularFunction (x*y⁻¹)) *
        c.coefficient ℝ (-1/2) (x*y⁻¹) (compactInducedOrbitPoint K x) =
      compactInducedCutoffVector K μ c x * compactInducedCutoffVector K μ c y := by
  let : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
  have hmul : (x*y⁻¹)⁻¹*x = y := by rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  have hpos := modularFunction_pos (x*y⁻¹)
  have hweight : Real.sqrt (modularFunction (x*y⁻¹)) * modularPower (-1/2) (x*y⁻¹) = 1 := by
    rw [Real.sqrt_eq_rpow,modularPower,← Real.rpow_add hpos]
    norm_num
  unfold compactInducedCutoffVector
  rw [Cutoff.coefficient_apply,Algebra.algebraMap_self_apply,← mul_assoc,hweight,one_mul,
    cutoffCoefficient,compactInducedOrbitPoint_smul,hmul,Real.sqrt_mul (c.nonneg _)]

variable [IsFiniteMeasureOnCompacts μ]

def compactInducedCutoffL2 (hC : IsCompact (K : Set G)) : Lp ℝ 2 μ.inv :=
  ((compactInducedCutoffVector_continuous K μ c).memLp_of_hasCompactSupport
    (compactInducedCutoffVector_hasCompactSupport K μ c hC)).toLp _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] in
theorem compactInducedCutoffL2_norm (hC : IsCompact (K : Set G)) :
    ‖compactInducedCutoffL2 K μ c hC‖ = 1 := by
  let v := compactInducedCutoffL2 K μ c hC
  have hv : ⇑v =ᵐ[μ.inv] compactInducedCutoffVector K μ c := MemLp.coeFn_toLp _
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,← compactInducedCutoffVector_integral K μ c]
    apply integral_congr_ae
    filter_upwards [hv] with g hg
    rw [hg]
    change compactInducedCutoffVector K μ c g * compactInducedCutoffVector K μ c g = _
    rw [pow_two]
  exact (pow_left_inj₀ (norm_nonneg v) zero_le_one two_ne_zero).mp
    (hn.trans (one_pow 2).symm)

omit [SecondCountableTopology G] hK [MeasurableSpace ↥K] [BorelSpace ↥K] in
theorem compactInducedCutoffL2_rankOne (hC : IsCompact (K : Set G)) (w : Lp ℝ 2 μ.inv) :
    let v := compactInducedCutoffL2 K μ c hC
    letI : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
    ⇑(InnerProductSpace.rankOne ℝ v v w) =ᵐ[μ.inv] fun g =>
      ∫ h, (Real.sqrt (modularFunction (g*h⁻¹)) *
        c.coefficient ℝ (-1/2) (g*h⁻¹) (compactInducedOrbitPoint K g)) * w h ∂μ.inv := by
  let v := compactInducedCutoffL2 K μ c hC
  let : ProperSMul G (CompactInducedOrbit.{u,v} K) := orbitProperSMul K hC
  have hv : ⇑v =ᵐ[μ.inv] compactInducedCutoffVector K μ c := MemLp.coeFn_toLp _
  have hi : ⟪v,w⟫_ℝ = ∫ h, compactInducedCutoffVector K μ c h * w h ∂μ.inv := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hv] with h hh
    rw [Real.inner_apply,hh]
  change ⇑(InnerProductSpace.rankOne ℝ v v w) =ᵐ[μ.inv] _
  rw [InnerProductSpace.rankOne_apply]
  filter_upwards [Lp.coeFn_smul ⟪v,w⟫_ℝ v,hv] with g hg hvg
  change ((⟪v,w⟫_ℝ • v : Lp ℝ 2 μ.inv) : G → ℝ) g = _
  rw [hg]
  change ⟪v,w⟫_ℝ * v g = _
  rw [hvg,hi,mul_comm,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all μ.inv fun h => ?_
  dsimp only
  rw [compactInducedCutoffCoefficient_kernel K μ c hC,mul_assoc]

end Cutoff

end Bost.Criterion.Haar
