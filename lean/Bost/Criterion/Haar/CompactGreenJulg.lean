module

public import Bost.Criterion.Haar.Assembly
public import Bost.TopSide.CutoffK
public import Bost.Criterion.Haar.ComparisonK
public import Bost.Criterion.Haar.ReducedLift
public import Bost.Criterion.Haar.ModelAssembly
public import Bost.LocallyCompact.HaarCompactTopK
public import Bost.KK.ScalarIndex.Object
public import Bost.Criterion.Universal.MeyerMoritaBase
public import Bost.Criterion.Haar.CompactGreenJulgNormalizeHaar
public import Bost.Criterion.Haar.AssemblyWeak

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure CategoryTheory Set
open scoped Classical Pointwise ZeroAtInfty

namespace Bost.Criterion.Haar

open Statement TopSide KK Analytic LocallyCompact

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

abbrev CompactPoint := PUnit.{u+1}

instance compactPointAction : MulAction G CompactPoint.{u} where
  smul _ p := p
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance compactPointContinuousAction : ContinuousSMul G CompactPoint.{u} where
  continuous_smul := continuous_snd

instance compactPointProperAction : ProperSMul G CompactPoint.{u} where
  isProperMap_smul_pair := (show Continuous (fun p : G × CompactPoint.{u} => (p.2,p.2)) from
    continuous_snd.prodMk continuous_snd).isProperMap

def compactPointStage : CocompactSubspace G CompactPoint.{u} where
  carrier := univ
  smul_mem _ _ _ := mem_univ _
  isClosed := isClosed_univ
  exists_isCompact := ⟨univ,isCompact_univ,fun x _ => ⟨1,mem_univ _,x,mem_univ _,one_smul G x⟩⟩

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem compactPoint_model : IsEGModel G CompactPoint.{u} := by
  intro Z _ _ _ _ _ _ _
  constructor
  · exact ⟨ContinuousMap.const Z PUnit.unit,fun _ _ => Subsingleton.elim _ _⟩
  · intro f g _ _
    have h : f = g := ContinuousMap.ext fun _ => Subsingleton.elim _ _
    subst g
    exact ⟨ContinuousMap.Homotopy.refl f,fun _ _ _ => Subsingleton.elim _ _⟩

variable {𝕜 : Type} [RCLike 𝕜]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem le_compactPointStage (Y : CocompactSubspace G CompactPoint.{u}) : Y ≤ (compactPointStage.{u} (G := G)) :=
  fun _ _ => mem_univ _

def compactPointBase : compactPointStage.{u} (G := G) := ⟨PUnit.unit,mem_univ _⟩

def compactPointEval :
    EquivHom (spaceObj 𝕜 (compactPointStage.{u} (G := G))) (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G) where
  toHom :=
    { toFun := fun f => ULift.up (DFunLike.coe (F := C₀(compactPointStage.{u} (G := G),𝕜)) f
        (compactPointBase (G := G)))
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant := by
    intro g f
    apply ULift.down_injective
    change (show C₀(compactPointStage.{u} (G := G),𝕜) from f) (g⁻¹ • compactPointBase (G := G)) =
      (show C₀(compactPointStage.{u} (G := G),𝕜) from f) (compactPointBase (G := G))
    rw [Subsingleton.elim (g⁻¹ • compactPointBase (G := G)) (compactPointBase (G := G))]

omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compactPointEval_bijective :
    Function.Bijective (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)).toHom := by
  constructor
  · intro f g h
    change C₀(compactPointStage.{u} (G := G),𝕜) at f g
    apply ZeroAtInftyContinuousMap.ext
    intro p
    have hp : p = compactPointBase (G := G) := Subsingleton.elim _ _
    rw [hp]
    have h' := congrArg ULift.down h
    exact h'
  · intro z
    let p := compactPointStage.{u} (G := G)
    let : Finite p := Finite.of_injective Subtype.val Subtype.val_injective
    let a : C₀(p,𝕜) :=
      { toContinuousMap := ContinuousMap.const p z.down
        zero_at_infty' := by rw [Filter.cocompact_eq_bot]; exact Filter.tendsto_bot }
    exact ⟨a,ULift.down_injective rfl⟩

def compactPointScalarIso :
    spaceObj 𝕜 (compactPointStage.{u} (G := G)) ≅ KK.ScalarIndex.scalarObj.{u,v} 𝕜 G := by
  let : IsIso (ofHom (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G))) :=
    Universal.equivHom_map_isIso_of_bijective (F := KK.toKK) _
      (compactPointEval_bijective.{u,v} (𝕜 := 𝕜) (G := G))
  exact asIso (ofHom (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))


variable [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

def compactPointCutoff : Cutoff μ (compactPointStage (G := G)) where
  function := ContinuousMap.const _ 1
  compactSupport := isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  nonneg _ := zero_le_one
  normalize p := by simp

variable [μ.InnerRegular]

include μ in
omit [CompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem compactModularPower (s : ℝ) (g : G) : modularPower s g = 1 := by
  have h := congrArg (fun ν : Measure G => ν (Set.univ : Set G))
    (map_right_mul_eq_modularCharacterFun_smul μ g⁻¹)
  have hmeas : Measurable (fun x : G => x * g⁻¹) := continuous_id.mul continuous_const |>.measurable
  have hm : modularCharacterFun g⁻¹ = 1 := by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ] at h
    simpa using h.symm
  change ((modularCharacterFun g⁻¹ : ℝ) ^ s) = 1
  simp [hm]

omit [T2Space G] [SecondCountableTopology G] in
theorem compactPointCutoff_coefficient (s : ℝ) (g : G) (p : compactPointStage.{u} (G := G)) :
    (compactPointCutoff μ).coefficient 𝕜 s g p = 1 := by
  rw [Cutoff.coefficient_apply,compactModularPower μ]
  simp [cutoffCoefficient,compactPointCutoff]

theorem compactPointProjection_ae (s : ℝ) :
    ∀ᵐ g ∂μ, ∀ p : compactPointStage.{u} (G := G),
      ((show Cutoff μ (compactPointStage.{u} (G := G)) from compactPointCutoff μ).projection 𝕜 s) g p = 1 := by
  let c : Cutoff μ (compactPointStage.{u} (G := G)) := compactPointCutoff μ
  filter_upwards [HaarCrossedProduct.coe_ofIntegrable
      (α := zeroAtInftyAction (𝕜 := 𝕜) (G := G) (X := compactPointStage.{u} (G := G)) (A := 𝕜))
      (c.coefficient 𝕜 s) (c.integrable_coefficient 𝕜 s)] with g h
  intro p
  exact (congrArg (fun f => f p) h).trans (compactPointCutoff_coefficient μ s g p)

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.nonUnitalKComparisonMap in
theorem subalgebraComparisonK_bijective_of_sandwich {E D : Type*} [NonUnitalNormedRing E] [CompleteSpace E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]
    [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
    (S : NonUnitalSubalgebra ℂ D) [CompleteSpace ↥S]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (f : E →ₙₐ[ℂ] ↥S) (hf : Continuous f) (j : ℤ) (C : UnitizedSandwichComparison (𝕜 := ℂ) (E := E) (R := ↥S) f) :
    Function.Bijective (subalgebraComparisonK S f hf j) :=
  C.nonUnitalK_bijective j

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.nonUnitalKComparisonMap Bost.LocallyCompact.subalgebraComparisonK Bost.LocallyCompact.reducedHaarSubalgebra Bost.LocallyCompact.regularHaarComparison in
omit [μ.InnerRegular] in
theorem regularHaarComparisonK_bijective {A H : Type u} [NonUnitalCStarAlgebra A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] [CompleteSpace H]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
    (ρ : A →ₙₐ[ℂ] (H →L[ℂ] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)
    (hstar : ∀ a, ρ (star a) = star (ρ a)) (hiso : ∀ a, ‖ρ a‖ = ‖a‖) (j : ℤ) :
    Function.Bijective (regularHaarComparisonK α μ ρ hρ j) := by
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have C := compactHaarSandwichComparison α μ ρ hρ hstar hiso
  unfold regularHaarComparisonK
  have h := subalgebraComparisonK_bijective_of_sandwich (E := HaarCrossedProduct α μ) (D := HaarL2 (H := H) μ →L[ℂ] HaarL2 (H := H) μ)
    (reducedHaarSubalgebra α μ ρ hρ) (regularHaarComparison α μ ρ hρ)
    (continuous_regularHaarComparison α μ ρ hρ) j
  exact h C

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.LocallyCompact.regularHaarComparisonK in
omit [μ.InnerRegular] in
theorem compactRegularComparisonK_bijective {A : Type u} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar]
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (j : ℤ) :
    Function.Bijective (universalRegularHaarComparisonK α μ j) :=
  regularHaarComparisonK_bijective μ α (faithfulCoefficientRepresentation A).toNonUnitalAlgHom
    (NonUnitalStarAlgHom.norm_apply_le (faithfulCoefficientRepresentation A))
    (map_star (faithfulCoefficientRepresentation A))
    (NonUnitalStarAlgHom.norm_map (faithfulCoefficientRepresentation A) (faithfulCoefficientRepresentation_injective A)) j

theorem compactComparison_bijective
    [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)] (A₀ : Obj.{u} ℂ G) (j : ℤ) :
    Function.Bijective ((reducedComparisonNat μ j).app A₀) := by
  change Function.Bijective ((reducedComparisonStar μ j).app A₀)
  apply (reducedComparisonStar_bijective_iff μ A₀ j).2
  exact compactRegularComparisonK_bijective μ A₀.alg.action j

def compactScalarHaarIdempotent : GAlgebra.Crossed μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg :=
  compactHaarClass (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg.action μ (ContinuousMap.const G (ULift.up 1))

omit [T2Space G] [LocallyCompactSpace G] [μ.InnerRegular] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem compactScalarHaarIdempotent_sq :
    compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ * compactScalarHaarIdempotent μ =
      compactScalarHaarIdempotent μ := by
  rw [compactScalarHaarIdempotent,← compactHaarClass_mul]
  apply congrArg (compactHaarClass (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg.action μ)
  apply ContinuousMap.ext
  intro g
  apply ULift.down_injective
  change (∫ k : G, (ULift.up (1:𝕜) * ULift.up (1:𝕜) : ULift.{u} 𝕜) ∂μ).down = 1
  rw [integral_const,show μ.real Set.univ=1 by simp [measureReal_def],one_smul]
  exact one_mul 1

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem compactPointEval_crossed (s : ℝ) :
    crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)) ((compactPointCutoff μ).projection 𝕜 s) =
      compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ := by
  let f := compactPointEval (𝕜 := 𝕜) (G := G)
  let e := (compactPointCutoff μ).projection 𝕜 s
  apply LocallyCompact.HaarCrossedProduct.ext
  have h₂' : (compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ :
      GAlgebra.Crossed μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg) =ᵐ[μ]
      fun _ => ULift.up 1 :=
    compactHaarClass_ae (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg.action μ
      (ContinuousMap.const G (ULift.up 1))
  have h : (crossed μ f e : GAlgebra.Crossed μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg) =ᵐ[μ]
      fun g => f.toHom.toNonUnitalAlgHom (e g) :=
    LocallyCompact.HaarCrossedProduct.coe_mapCoefficients (μ := μ)
      f.toHom.toNonUnitalAlgHom (continuous f) f.equivariant e
  filter_upwards [h,compactPointProjection_ae.{u,v} (𝕜 := 𝕜) μ s,h₂'] with g h₀ h₁ h₂
  rw [h₀,h₂]
  apply ULift.down_injective
  exact h₁ (compactPointBase (G := G))

theorem nonUnitalKComparisonMap_of_idempotent {𝕜 : Type} {A D : Type*} [RCLike 𝕜] [BottData 𝕜]
    [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
    (f : A →ₙₐ[𝕜] D) (hf : Continuous f) (x : NonUnitalK 𝕜 (I := A) 0)
    (p : A) (hp : p * p = p) (q : D) (hq : q * q = q)
    (hx : x = idealIdempotentKZero p hp) (he : f p = q) :
    nonUnitalKComparisonMap f hf 0 x = idealIdempotentKZero q hq := by
  subst hx
  exact map_idealIdempotentKZero_eq f hf p hp q hq he

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.idealIdempotentKZero Bost.Criterion.Haar.cutoff Bost.Criterion.Haar.crossed Bost.Criterion.Haar.compactScalarHaarIdempotent in
theorem compactPointEval_comparison :
    nonUnitalKComparisonMap.{max u v, max u v}
      (E := GAlgebra.Crossed μ (functionAlgebra 𝕜 (compactPointStage.{u} (G := G))))
      (R := GAlgebra.Crossed μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg)
      (crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))
      (continuous_crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G))) 0
      (cutoff μ 𝕜 (compactPointStage.{u} (G := G))) =
      idealIdempotentKZero (compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ)
        (compactScalarHaarIdempotent_sq μ) := by
  have h₁ := isCutoffProjection_projection (𝕜 := 𝕜) (compactPointStage.{u} (G := G)) μ
    (compactPointCutoff μ)
  exact nonUnitalKComparisonMap_of_idempotent
    (A := GAlgebra.Crossed μ (functionAlgebra 𝕜 (compactPointStage.{u} (G := G))))
    (D := GAlgebra.Crossed μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg)
    (crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))
    (continuous_crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))
    (cutoff μ 𝕜 (compactPointStage.{u} (G := G))) _ h₁.1
    (compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ) (compactScalarHaarIdempotent_sq μ)
    (cutoff_eq μ _ h₁) (compactPointEval_crossed.{u,v} (𝕜 := 𝕜) μ (-1/2))

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.Analytic.nonUnitalKComparisonMap Bost.Criterion.Haar.liftValue Bost.Criterion.Haar.liftPoint Bost.Criterion.Haar.lift Bost.Criterion.Haar.liftKAlg in
omit [IsProbabilityMeasure μ] [μ.InnerRegular] in
theorem liftValue_map_liftPoint_ofHom (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (f : EquivHom (Obj.mk A hA) (Obj.mk B hB))
    (φ : GAlgebra.Crossed μ A →ₙₐ[𝕜] GAlgebra.Crossed μ B) (hφ : Continuous φ)
    (e : ∀ x, toCrossed μ B hB ((algebraMap μ f).hom (fromCrossed μ A hA x)) = φ x)
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0)
    (d : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0)
    (h : nonUnitalKComparisonMap φ hφ 0 c = d) :
    liftValue μ (Obj.mk B hB)
      ((lift μ 0).map (ofHom f) (liftPoint μ A hA (Obj.mk A hA) (lift_obj_eq μ 0 _) c)) = d :=
  (liftValue_map_liftPoint μ A hA (Obj.mk B hB) (ofHom f) c).trans
    ((DFunLike.congr_fun (liftKAlg_ofHom μ 0 A B hA hB f φ hφ e) c).trans h)

set_option allowUnsafeReducibility true in
attribute [local irreducible] Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.idealIdempotentKZero Bost.Criterion.Haar.cutoff Bost.Criterion.Haar.crossed Bost.Criterion.Haar.compactScalarHaarIdempotent Bost.Criterion.Haar.liftValue Bost.Criterion.Haar.liftPoint Bost.Criterion.Haar.lift Bost.Criterion.Haar.compactPointEval in
theorem compactPointEval_cutoff :
    liftValue μ (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G)
      ((lift μ 0).map (ofHom (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))
        (point μ 𝕜 (compactPointStage.{u} (G := G)))) =
      idealIdempotentKZero (compactScalarHaarIdempotent.{u,v} (𝕜 := 𝕜) μ)
        (compactScalarHaarIdempotent_sq μ) :=
  liftValue_map_liftPoint_ofHom μ (functionAlgebra 𝕜 (compactPointStage.{u} (G := G)))
    (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).alg
    (spaceObj.{u,v} 𝕜 (compactPointStage.{u} (G := G))).admissible
    (KK.ScalarIndex.scalarObj.{u,v} 𝕜 G).admissible
    (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G))
    (crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G)))
    (continuous_crossed μ (compactPointEval.{u,v} (𝕜 := 𝕜) (G := G))) (fun _ => rfl)
    (cutoff μ 𝕜 (compactPointStage.{u} (G := G))) _
    (compactPointEval_comparison.{u,v} (𝕜 := 𝕜) μ)

section CompactAssembly

variable [BottData ℂ] [NeZero (BottData.d ℂ)] [NeZero (BottData.c ℂ)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem compactFamily_bijective_iff_reduced (A₀ : Obj.{u} ℂ G) :
    Function.Bijective ((family μ S).assemble A₀) ↔
      Function.Bijective (((family μ S).transform (reducedComparisonNat μ 0)).assemble A₀) := by
  have h : ⇑(((family μ S).transform (reducedComparisonNat μ 0)).assemble A₀) =
    ⇑((reducedComparisonNat μ 0).app A₀) ∘ ⇑((family μ S).assemble A₀) :=
    funext fun z => ((family μ S).factor_apply (reducedComparisonNat μ 0) z).symm
  rw [h]
  exact (Function.Bijective.of_comp_iff' (compactComparison_bijective μ A₀ 0) _).symm

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem compactAssembly_bijective_iff_reduced (A₀ : Obj.{u} ℂ G) :
    Function.Bijective (assembly μ S A₀) ↔
      Function.Bijective (((family μ S).transform (reducedComparisonNat μ 0)).assemble A₀) :=
  (Function.Bijective.of_comp_iff' (liftValue_bijective μ A₀) _).trans
    (compactFamily_bijective_iff_reduced μ A₀)

set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap Bost.Analytic.NonUnitalK Bost.TopK.K Bost.Analytic.RelativeK Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem compactAssembly_bijective_iff_point (A₀ : Obj.{u} ℂ G) (hS : IsEGModel G S) :
    Function.Bijective (assembly μ S A₀) ↔
      Function.Bijective (fun x : spaceObj ℂ (compactPointStage.{u} (G := G)) ⟶ A₀ =>
        (reducedLift μ 0).map x ((reducedComparisonNat μ 0).app _
          (point μ ℂ (compactPointStage.{u} (G := G))))) := by
  have hP : IsEGModel G (CompactPoint.{u}) := compactPoint_model
  refine (Function.Bijective.of_comp_iff' (liftValue_bijective μ A₀) _).trans ?_
  refine (Top.assemble_bijective_iff (μ := μ) hS hP A₀).trans ?_
  refine (compactFamily_bijective_iff_reduced (S := CompactPoint.{u}) μ A₀).trans ?_
  exact Top.terminal_assembly_iff ((family μ (CompactPoint.{u})).transform (reducedComparisonNat μ 0))
    (compactPointStage.{u} (G := G)) le_compactPointStage A₀

end CompactAssembly


end Bost.Criterion.Haar
