module

public import Bost.Criterion.Haar.AssemblyGroupTransport
public import Bost.Criterion.Haar.AssemblySeparable
public import Bost.Criterion.Naturality
public import Bost.KK.Pullback
public import Bost.Analytic.NonUnitalComparison

@[expose] public noncomputable section
set_option allowUnsafeReducibility true in
attribute [local irreducible] HomotopyGroup.commGroup Bost.TopK.map Bost.Analytic.scalarQuotient
  Bost.Analytic.nonUnitalKComparisonMap Bost.TopK.K
open CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct TopSide

universe u v

attribute [local instance] Top.group

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [IsHaarMeasure ν]
  (e : H ≃ₜ* G) (he : MeasurePreserving e ν μ)

abbrev groupPullback : Obj.{u} 𝕜 G ⥤ Obj.{u} 𝕜 H :=
  pullback e.toMonoidHom e.continuous

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [MeasurableSpace G]
  [BorelSpace G] in
theorem pullback_eq_id {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [T2Space K] [SecondCountableTopology K] (q : K →* K)
    (hq : Continuous q) (h : q = MonoidHom.id K) :
    pullback.{u} (𝕜 := 𝕜) q hq = 𝟭 (Obj.{u} 𝕜 K) := by
  subst h
  refine CategoryTheory.Functor.ext (fun X => rfl) fun X Y x => ?_
  obtain ⟨c, rfl⟩ := cls_surjective x
  change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
  rw [Category.id_comp]
  erw [Category.comp_id]
  rfl

def groupPullbackEquivalence : Obj.{u} 𝕜 G ≌ Obj.{u} 𝕜 H :=
  CategoryTheory.Equivalence.mk (groupPullback.{u} (𝕜 := 𝕜) e)
    (pullback.{u} (𝕜 := 𝕜) e.symm.toMonoidHom e.symm.continuous)
    (eqToIso (((pullback_comp e.symm.toMonoidHom e.symm.continuous e.toMonoidHom
      e.continuous).trans (pullback_eq_id (𝕜 := 𝕜) (e.toMonoidHom.comp e.symm.toMonoidHom)
        (e.continuous.comp e.symm.continuous)
        (MonoidHom.ext fun x => e.apply_symm_apply x))).symm))
    (eqToIso ((pullback_comp e.toMonoidHom e.continuous e.symm.toMonoidHom
      e.symm.continuous).trans (pullback_eq_id (𝕜 := 𝕜)
        (e.symm.toMonoidHom.comp e.toMonoidHom) (e.symm.continuous.comp e.continuous)
        (MonoidHom.ext fun x => e.symm_apply_apply x))))

instance groupPullback_additive : (groupPullback.{u} (𝕜 := 𝕜) e).Additive :=
  pullback_additive e.toMonoidHom e.continuous

def groupPullbackFullyFaithful : (groupPullback.{u} (𝕜 := 𝕜) e).FullyFaithful :=
  (groupPullbackEquivalence e).fullyFaithfulFunctor

def transportAlg (A : Obj.{u} 𝕜 G) :
    GAlgebra.Crossed μ A.alg →ₙₐ[𝕜] GAlgebra.Crossed ν ((groupPullback.{u} (𝕜 := 𝕜) e).obj A).alg :=
  groupTransportAlgHom A.alg.action e he

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem continuous_transportAlg (A : Obj.{u} 𝕜 G) : Continuous (transportAlg μ ν e he A) :=
  groupTransportAlgHom_continuous A.alg.action e he

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem coe_transportAlg (A : Obj.{u} 𝕜 G) (a : GAlgebra.Crossed μ A.alg) :
    (transportAlg μ ν e he A a : H → A.alg.carrier) =ᵐ[ν]
      fun h => (a : G → A.alg.carrier) (e h) :=
  Lp.coeFn_compMeasurePreserving (show Lp A.alg.carrier 1 μ from a) he

def universeTransportK (A : Obj.{u} 𝕜 G) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0 →+
      NonUnitalK.{u} 𝕜 (I := GAlgebra.Crossed ν ((groupPullback.{u} (𝕜 := 𝕜) e).obj A).alg) 0 :=
  nonUnitalKComparisonMap (transportAlg μ ν e he A) (continuous_transportAlg μ ν e he A) 0

omit [NeZero (BottData.c 𝕜)] in
theorem universeTransportK_bijective (A : Obj.{u} 𝕜 G) :
    Function.Bijective (universeTransportK μ ν e he A) :=
  nonUnitalKComparisonMap_bijective (transportAlg μ ν e he A)
    (groupTransportValue_isometry A.alg.action e he).isEmbedding
    (groupTransportAlgHom_bijective A.alg.action e he).surjective
    (continuous_transportAlg μ ν e he A) 0

omit [NeZero (BottData.c 𝕜)] in
theorem transportK_crossed {A B : Obj.{u} 𝕜 G} (f : EquivHom A B)
    (c : NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A.alg) 0) :
    universeTransportK μ ν e he B
      (nonUnitalKComparisonMap (crossed μ f) (continuous_crossed μ f) 0 c) =
      nonUnitalKComparisonMap (crossed ν (f.pullback e.toMonoidHom e.continuous))
        (continuous_crossed ν _) 0 (universeTransportK μ ν e he A c) := by
  have h : (transportAlg μ ν e he B).comp (crossed μ f) =
      (crossed ν (f.pullback e.toMonoidHom e.continuous)).comp (transportAlg μ ν e he A) := by
    apply NonUnitalAlgHom.ext
    intro a
    apply HaarCrossedProduct.ext
    have h₁ := coe_transportAlg μ ν e he B (crossed μ f a)
    have h₂ := he.quasiMeasurePreserving.ae
      (HaarCrossedProduct.coe_mapCoefficients (μ := μ) f.toHom.toNonUnitalAlgHom
        (Haar.continuous f) f.equivariant a)
    have h₃ := HaarCrossedProduct.coe_mapCoefficients (μ := ν)
      (f.pullback e.toMonoidHom e.continuous).toHom.toNonUnitalAlgHom
      (Haar.continuous (f.pullback e.toMonoidHom e.continuous))
      (f.pullback e.toMonoidHom e.continuous).equivariant (transportAlg μ ν e he A a)
    have h₄ := coe_transportAlg μ ν e he A a
    filter_upwards [h₁, h₂, h₃, h₄] with x x₁ x₂ x₃ x₄
    exact x₁.trans (x₂.trans ((congrArg f.toHom x₄.symm).trans x₃.symm))
  exact DFunLike.congr_fun (nonUnitalKComparisonMap_natural 0 (crossed μ f)
    (crossed ν (f.pullback e.toMonoidHom e.continuous)) (transportAlg μ ν e he A)
    (transportAlg μ ν e he B) (continuous_crossed μ f) (continuous_crossed ν _)
    (continuous_transportAlg μ ν e he A) (continuous_transportAlg μ ν e he B) h) c

include he in
omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
theorem modularCharacterFun_transport (h : H) :
    modularCharacterFun (e h) = modularCharacterFun h := by
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have hm : map (· * e h) μ = map e (map (· * h) ν) := by
    have hm : Measurable e := e.continuous.measurable
    rw [← he.map_eq, map_map (measurable_mul_const _) hm, map_map hm (measurable_mul_const _)]
    congr 1
    funext x
    exact (map_mul e x h).symm
  rw [map_right_mul_eq_modularCharacterFun_smul μ, map_right_mul_eq_modularCharacterFun_smul ν,
    Measure.map_smul _ (show Measurable e from e.continuous.measurable).aemeasurable,
    he.map_eq] at hm
  obtain ⟨K⟩ := (inferInstance : Nonempty (PositiveCompacts G))
  have h₀ : μ K ≠ 0 := (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
  have h₁ : μ K ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have h₂ := congrArg (fun m : Measure G => m K) hm
  change (modularCharacterFun (e h) : ENNReal) * μ K = (modularCharacterFun h : ENNReal) * μ K at h₂
  exact ENNReal.coe_injective ((ENNReal.mul_left_inj h₀ h₁).mp h₂)

end Bost.Criterion.Haar
