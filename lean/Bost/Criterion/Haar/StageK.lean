module

public import Bost.Criterion.Haar.StageCrossed

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

section Naturality

theorem eqToHom_hom_conj {a b a' b' : AddCommGrpCat.{w}} (p : a = a') (q : b = b') (m : a ⟶ b)
    (n : a' ⟶ b') (h : eqToHom p.symm ≫ m ≫ eqToHom q = n) (z : a) :
    (eqToHom q).hom (m.hom z) = n.hom ((eqToHom p).hom z) := by
  subst p q h
  simp

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]

omit [NeZero (BottData.c 𝕜)] in
theorem kOut_map {B C : BanachAlgebraObject.{w} 𝕜} {D E : Type w}
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]
    [NonUnitalNormedRing E] [NormedSpace 𝕜 E] [IsScalarTower 𝕜 E E] [SMulCommClass 𝕜 E E]
    (a : B.A →ₙₐ[𝕜] D) (ha : Continuous a) (b : C.A →ₙₐ[𝕜] E) (hb : Continuous b)
    (g : B ⟶ C) (φ : D →ₙₐ[𝕜] E) (hφ : Continuous φ) (e : ∀ x, b (g.hom x) = φ (a x))
    (z : ↑((BanachAlgebraObject.kFunctor 0).obj B)) :
    kOut b hb (((BanachAlgebraObject.kFunctor 0).map g).hom z) =
      nonUnitalKComparisonMap φ hφ 0 (kOut a ha z) := by
  have he : b.comp g.hom = φ.comp a := NonUnitalAlgHom.ext e
  have h₁ := nonUnitalKComparisonMap_comp 0 g.hom b g.continuous hb (hb.comp g.continuous)
  have h₂ := nonUnitalKComparisonMap_comp 0 a φ ha hφ (hφ.comp ha)
  rw [nonUnitalKComparisonMap_congr 0 he (hb.comp g.continuous) (hφ.comp ha), h₂] at h₁
  exact DFunLike.congr_fun h₁.symm z

end Naturality

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {D E : SeparableCoefficientStage A.action}

variable [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

attribute [local instance] Top.group

def exhaustion (A : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] [A.action.PreservesStar]
    [Fact (IsCStar 𝕜 A.carrier)] :
    NonUnitalKExhaustion 𝕜 (SeparableCoefficientStage A.action) (GAlgebra.Crossed μ A)
      (fun D => GAlgebra.Crossed μ (obj D).alg) := by
  have h := separableCoefficientHaarExhaustion A.action μ
  exact h

namespace Arrow

omit [NeZero (BottData.c 𝕜)] in
theorem comparison_factor {L M N : Type w}
    [NonUnitalNormedRing L] [NonUnitalNormedRing M] [NonUnitalNormedRing N]
    [NormedSpace 𝕜 L] [NormedSpace 𝕜 M] [NormedSpace 𝕜 N]
    [IsScalarTower 𝕜 L L] [IsScalarTower 𝕜 M M] [IsScalarTower 𝕜 N N]
    [SMulCommClass 𝕜 L L] [SMulCommClass 𝕜 M M] [SMulCommClass 𝕜 N N]
    (f : L →ₙₐ[𝕜] M) (g : M →ₙₐ[𝕜] N) (k : L →ₙₐ[𝕜] N)
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) (h : g.comp f = k) :
    nonUnitalKComparisonMap k hk 0 =
      (nonUnitalKComparisonMap g hg 0).comp (nonUnitalKComparisonMap f hf 0) :=
  (nonUnitalKComparisonMap_congr 0 h.symm hk (hg.comp hf)).trans
    (nonUnitalKComparisonMap_comp 0 f g hf hg (hg.comp hf))

def homK (g : EquivHom Y Z) :=
  nonUnitalKComparisonMap.{max u v, max u v} (𝕜 := 𝕜) (E := GAlgebra.Crossed μ Y.alg)
    (R := GAlgebra.Crossed μ Z.alg) (Haar.crossed μ g) (Haar.continuous_crossed μ g) 0

variable (f : Arrow Y A)

def kmap :=
  nonUnitalKComparisonMap.{max u v, max u v} (𝕜 := 𝕜) (E := GAlgebra.Crossed μ Y.alg)
    (R := GAlgebra.Crossed μ A) (f.crossed μ) (f.continuous_crossed μ) 0

omit [NeZero (BottData.c 𝕜)] [T2Space G] in
theorem kmap_factor (h : range f.hom ⊆ (D.algebra : Set A.carrier)) :
    f.kmap μ = ((inclusion D).kmap μ).comp
      (homK μ (f.factor D h)) := by
  have hc := (inclusion D).continuous_crossed μ
  have hg := Haar.continuous_crossed μ (f.factor D h)
  have h₁ := comparison_factor.{max u v} (Haar.crossed μ (f.factor D h)) ((inclusion D).crossed μ)
    (f.crossed μ) hg hc (f.continuous_crossed μ) (f.crossed_factor μ h)
  exact h₁

omit [NeZero (BottData.c 𝕜)] [T2Space G] in
theorem kmap_inclusion (D : SeparableCoefficientStage A.action) :
    (inclusion D).kmap μ = (exhaustion μ A).toAmbient 0 D := by
  have h := nonUnitalKComparisonMap_congr 0 (crossed_inclusion μ D)
    ((inclusion D).continuous_crossed μ) ((separableCoefficientHaarExhaustion A.action μ).isEmbedding D).continuous
  exact h

attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor in
theorem liftValue_natural (g : EquivHom Y Z) (z : (lift μ 0).obj Y) :
    liftValue μ Z ((lift μ 0).map (ofHom g) z) = homK μ g (liftValue μ Y z) := by
  have h : eqToHom (lift_obj_eq μ 0 Y).symm ≫ (lift μ 0).map (ofHom g) ≫
      eqToHom (lift_obj_eq μ 0 Z) = (BanachAlgebraObject.kFunctor 0).map (algebraMap μ g) :=
    (Category.id_comp _).trans ((Category.comp_id _).trans (liftHom_ofHom μ 0 g))
  have h₁ := eqToHom_hom_conj (lift_obj_eq μ 0 Y) (lift_obj_eq μ 0 Z) _ _ h z
  exact (congrArg (kOut.{max u v} (C := algebra μ Z) (toCrossed μ Z.alg Z.admissible)
    (continuous_toCrossed μ Z.alg Z.admissible)) h₁).trans
    (kOut_map.{max u v} (B := algebra μ Y) (C := algebra μ Z) (toCrossed μ Y.alg Y.admissible)
      (continuous_toCrossed μ Y.alg Y.admissible) (toCrossed μ Z.alg Z.admissible)
      (continuous_toCrossed μ Z.alg Z.admissible) (algebraMap μ g) (Haar.crossed μ g)
      (Haar.continuous_crossed μ g) (fun _ => rfl) _)

theorem assembly_naturality (g : EquivHom Y Z) (x : Top.space S Y) :
    assembly μ S Z (Top.map S (ofHom g) x) =
      homK μ g (assembly μ S Y x) :=
  (assembly_apply μ S Z (Top.map S (ofHom g) x)).trans
    ((congrArg (liftValue μ Z) ((family μ S).naturality (ofHom g) x)).trans
      ((liftValue_natural μ g ((family μ S).assemble Y x)).trans
        (congrArg (homK μ g) (assembly_apply μ S Y x).symm)))

theorem assembly_factor (h : range f.hom ⊆ (D.algebra : Set A.carrier)) (x : Top.space S Y) :
    f.kmap μ (assembly μ S Y x) =
      (inclusion D).kmap μ (assembly μ S (obj D) (Top.map S (ofHom (f.factor D h)) x)) := by
  rw [kmap_factor μ f h, AddMonoidHom.comp_apply,assembly_naturality]

theorem assembly_transition (h : D ≤ E) (x : Top.space S (obj D)) :
    assembly μ S (obj E) (Top.map S (ofHom (step h)) x) =
      (exhaustion μ A).transitionK 0 D E h
        (assembly μ S (obj D) x) := by
  have h₁ := assembly_naturality μ (step h) x
  have h₂ := nonUnitalKComparisonMap_congr.{max u v, max u v} (𝕜 := 𝕜) 0 (crossed_step μ h)
    ((separableCoefficientHaarExhaustion A.action μ).continuous_transition h)
    (Haar.continuous_crossed μ (step h))
  exact h₁.trans (DFunLike.congr_fun h₂.symm (assembly μ S (obj D) x))

end Arrow

end Stages
end Bost.Criterion.Haar
