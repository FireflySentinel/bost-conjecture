module

public import Bost.Criterion.Haar.RealReducedIsometry
public import Bost.Criterion.Haar.Splitting
public import Bost.Criterion.Universal

@[expose] public noncomputable section
attribute [local irreducible] Bost.Analytic.BanachAlgebraObject.kFunctor

open CategoryTheory MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open KK Statement LocallyCompact Analytic

universe u v

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule
  GAlgebra.scalarTower GAlgebra.smulCommClass

set_option backward.isDefEq.respectTransparency false

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  {X Y Z : Obj.{u} ℝ G}
  (i : EquivHom X Y) (q : EquivHom Y Z) (s : EquivHom Z Y)

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem crossed_split_zero (hi : Function.Injective i.toHom)
    (hz : ∀ a, q.toHom (i.toHom a) = 0) (a : GAlgebra.Crossed μ X.alg) :
    crossed μ q (crossed μ i a) = 0 := by
  have h := HaarCrossedProduct.mapCoefficients_split_zero (μ := μ)
    i.toHom.toNonUnitalAlgHom q.toHom.toNonUnitalAlgHom
    (real_equivHom_norm_of_injective i hi) (continuous q) i.equivariant q.equivariant hz a
  exact h

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem crossed_split_section (hs : ∀ z, q.toHom (s.toHom z) = z)
    (a : GAlgebra.Crossed μ Z.alg) : crossed μ q (crossed μ s a) = a :=
  HaarCrossedProduct.mapCoefficients_split (μ := μ) q.toHom.toNonUnitalAlgHom s.toHom.toNonUnitalAlgHom
    (continuous q) (continuous s) q.equivariant s.equivariant hs a

omit [LocallyCompactSpace G] [T2Space G] [InnerRegular μ] in
private theorem crossed_split_preimage (hi : Function.Injective i.toHom)
    (hz : ∀ a, q.toHom (i.toHom a) = 0) (hs : ∀ z, q.toHom (s.toHom z) = z)
    (hl : ∀ y, q.toHom y = 0 → ∃ x, i.toHom x = y) (a : GAlgebra.Crossed μ Y.alg)
    (ha : crossed μ q a = 0) :
    ∃ b, crossed μ i b = a := by
  let sL : Z.alg.carrier →L[ℝ] Y.alg.carrier :=
    { toFun := s.toHom
      map_add' := map_add s.toHom
      map_smul' := map_smul s.toHom
      cont := continuous s }
  have h := HaarCrossedProduct.exists_mapCoefficients_preimage_of_split (μ := μ)
    i.toHom.toNonUnitalAlgHom q.toHom.toNonUnitalAlgHom
    (real_equivHom_norm_of_injective i hi) (continuous q) i.equivariant q.equivariant
    sL hs hz hl a ha
  exact h

theorem real_regularReduced_split_zero (hi : Function.Injective i.toHom)
    (hz : ∀ a, q.toHom (i.toHom a) = 0) (x : Reduced μ X.alg) :
    regularReducedCrossed μ q (regularReducedCrossed μ i x) = 0 := by
  apply isClosed_property (denseRange_toReduced μ X.alg)
    (isClosed_eq ((continuous_regularReducedCrossed μ q).comp (continuous_regularReducedCrossed μ i))
      continuous_const)
  intro a
  exact (congrArg (regularReducedCrossed μ q) (regularReducedCrossed_apply μ i a)).trans
    ((regularReducedCrossed_apply μ q (crossed μ i a)).trans
      ((congrArg (toReduced μ Z.alg) (crossed_split_zero μ i q hi hz a)).trans (map_zero _)))

theorem real_regularReduced_split_section (hs : ∀ z, q.toHom (s.toHom z) = z)
    (x : Reduced μ Z.alg) : regularReducedCrossed μ q (regularReducedCrossed μ s x) = x := by
  apply isClosed_property (denseRange_toReduced μ Z.alg)
    (isClosed_eq ((continuous_regularReducedCrossed μ q).comp (continuous_regularReducedCrossed μ s))
      continuous_id)
  intro a
  exact (congrArg (regularReducedCrossed μ q) (regularReducedCrossed_apply μ s a)).trans
    ((regularReducedCrossed_apply μ q (crossed μ s a)).trans
      (congrArg (toReduced μ Z.alg) (crossed_split_section μ q s hs a)))

theorem real_regularReduced_split_preimage (hi : Function.Injective i.toHom)
    (hz : ∀ a, q.toHom (i.toHom a) = 0) (hs : ∀ z, q.toHom (s.toHom z) = z)
    (hl : ∀ y, q.toHom y = 0 → ∃ x, i.toHom x = y) (y : Reduced μ Y.alg)
    (hy : regularReducedCrossed μ q y = 0) :
    ∃ x, regularReducedCrossed μ i x = y := by
  let I := regularReducedCrossed μ i
  let Q := regularReducedCrossed μ q
  let S := regularReducedCrossed μ s
  have hn : Continuous fun y : Reduced μ Y.alg => y - S (Q y) :=
    continuous_id.sub ((continuous_regularReducedCrossed μ s).comp (continuous_regularReducedCrossed μ q))
  have h : ∀ y : Reduced μ Y.alg, y - S (Q y) ∈ Set.range I := by
    apply isClosed_property (denseRange_toReduced μ Y.alg)
      ((isometry_regularReducedCrossed μ i hi).isClosedEmbedding.isClosed_range.preimage hn)
    intro a
    let b := a - crossed μ s (crossed μ q a)
    have hb : crossed μ q b = 0 := by
      change crossed μ q (a - crossed μ s (crossed μ q a)) = 0
      rw [map_sub, crossed_split_section μ q s hs, sub_self]
    obtain ⟨x, hx⟩ := crossed_split_preimage μ i q s hi hz hs hl b hb
    have hq := regularReducedCrossed_apply μ q a
    have hqs := (congrArg S hq).trans (regularReducedCrossed_apply μ s (crossed μ q a))
    refine ⟨toReduced μ X.alg x, ?_⟩
    exact (regularReducedCrossed_apply μ i x).trans ((congrArg (toReduced μ Y.alg) hx).trans
      ((map_sub (toReduced μ Y.alg) _ _).trans
        (congrArg (fun z => toReduced μ Y.alg a - z) hqs.symm)))
  have hy' := h y
  change y - S (regularReducedCrossed μ q y) ∈ Set.range I at hy'
  have hr : y ∈ Set.range I := by simpa only [hy, map_zero, sub_zero] using hy'
  exact hr

variable [BottData ℝ] [NeZero (BottData.d ℝ)] [NeZero (BottData.c ℝ)]

theorem realRegularReducedSplitExact (j : ℤ) :
    SplitExact (regularReducedFunctor.{u,v} (𝕜 := ℝ) μ j) := by
  intro X Y Z i q s hi hk hs
  have hz : ∀ a, q.toHom (i.toHom a) = 0 := fun a => (hk _).mpr ⟨a,rfl⟩
  have hl : ∀ y, q.toHom y = 0 → ∃ x, i.toHom x = y := fun y => (hk y).mp
  have h := split_algebra (regularReducedAlgebraMap μ i) (regularReducedAlgebraMap μ q)
    (regularReducedAlgebraMap μ s) (isometry_regularReducedCrossed μ i hi).isEmbedding
    (real_regularReduced_split_zero μ i q hi hz) (real_regularReduced_split_section μ q s hs)
    (fun y => real_regularReduced_split_preimage μ i q s hi hz hs hl y) j
  exact h

end Bost.Criterion.Haar
