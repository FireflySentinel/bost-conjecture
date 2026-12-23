module

public import Bost.Criterion.Simplicial.Continuity
public import Bost.Criterion.Simplicial.Rips
public import Bost.Criterion.Simplicial.InducedModel
public import Bost.Criterion.Gamma.Assembly
public import Bost.MeyerNest.AlmostConnectedGamma
public import Definitions.BottInst

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure TopologicalSpace Set

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest Criterion.Haar Criterion.Gamma Amenable.HigsonKasparov

universe u v

section Stabilizer

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [MulAction G V] [TopologicalSpace V] [DiscreteTopology V] [ContinuousSMul G V]

theorem compactSpace_faceStabilizer
    (hv : ∀ v : V, CompactSpace (MulAction.stabilizer G v ⧸
      Subgroup.connectedComponentOfOne (MulAction.stabilizer G v)))
    (s : Finset V) (hs : s.Nonempty) :
    CompactSpace (faceStabilizer G s ⧸
      Subgroup.connectedComponentOfOne (faceStabilizer G s)) := by
  obtain ⟨v,hvs⟩ := hs
  let U := MulAction.stabilizer G v
  have hle : (faceStabilizer G s).toSubgroup ≤ U := fun g hg => hg v hvs
  let C : Subgroup U := (faceStabilizer G s).toSubgroup.subgroupOf U
  have ho : IsOpen (C : Set U) := (faceStabilizer G s).isOpen.preimage continuous_subtype_val
  have : CompactSpace (ComponentQuotient U) := hv v
  have hc : IsCompact (componentProjection U '' (C : Set U)) :=
    (OpenSubgroup.isClosed ⟨C.map (componentProjection U),
      QuotientGroup.isOpenMap_coe (N := identityComponent U) _ ho⟩).isCompact
  have := compactSpace_componentQuotient_of_isOpen C ho hc
  let e := Subgroup.subgroupOfEquivOfLe hle
  exact Bost.LieQuotient.compactSpace_componentQuotient_of_surjective e.toMonoidHom
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _) e.surjective

end Stabilizer

theorem top_preserves_of_almostConnected
    (hamenable : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{max u v,v} H,
        ∃ b : (Obj.unit : Obj.{max u v} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (hdesc : ∀ (U : Type v) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U] [MeasurableSpace U]
      [BorelSpace U] (μ : Measure U) [IsHaarMeasure μ] [InnerRegular μ]
      (T : Type (max u v)) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
      [SecondCountableTopology T] [MulAction U T] [ContinuousSMul U T] [ProperSMul U T],
      IsEGModel U T → ∀ γ : GammaElement.{u,v} U, Nonempty (ProperDescent μ T γ.eta))
    (U : Type v) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U]
    [CompactSpace (U ⧸ Subgroup.connectedComponentOfOne U)]
    (T : Type (max u v)) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
    [SecondCountableTopology T] [MulAction U T] [ContinuousSMul U T] [ProperSMul U T]
    (hT : IsEGModel U T) (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ U) :
    PreservesColimit (Discrete.functor X) (Top.functor (G := U) T) := by
  obtain ⟨γ⟩ := nonempty_gammaElement_of_almostConnected.{u,v} (U := U) inferInstance hamenable
  let : MeasurableSpace U := borel U
  have : BorelSpace U := ⟨rfl⟩
  let μ : Measure U := haarMeasure (Classical.choice (PositiveCompacts.nonempty' (α := U)))
  obtain ⟨α⟩ := hdesc U μ T hT γ
  exact α.top_preserves_coproduct γ.dirac (fun Y => γ.gammaClass_eq_id T Y) I X

theorem top_preserves_coproduct_of_descent {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    (hamenable : ∀ (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H], InvariantRUCMean H →
      ∃ P : ProperSupportedObject.{max u v,v} H,
        ∃ b : (Obj.unit : Obj.{max u v} ℂ H) ⟶ P.obj.susp,
          ∃ d : P.obj.susp ⟶ Obj.unit, b ≫ d = 𝟙 _)
    (hdesc : ∀ (U : Type v) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [LocallyCompactSpace U] [T2Space U] [SecondCountableTopology U] [MeasurableSpace U]
      [BorelSpace U] (μ : Measure U) [IsHaarMeasure μ] [InnerRegular μ]
      (T : Type (max u v)) [TopologicalSpace T] [T2Space T] [LocallyCompactSpace T]
      [SecondCountableTopology T] [MulAction U T] [ContinuousSMul U T] [ProperSMul U T],
      IsEGModel U T → ∀ γ : GammaElement.{u,v} U, Nonempty (ProperDescent μ T γ.eta))
    (S : Type (max u v)) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]
    (hS : IsEGModel G S) (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G) :
    PreservesColimit (Discrete.functor X) (Top.functor (G := G) S) := by
  obtain ⟨V,_,_,_,_,_,E,hE,hv⟩ := exists_isEGModel.{max u v} (G := G)
  refine preserves_coproduct E hS hE (fun s hs J _ Y => ?_) I X
  have : ContinuousSMul (faceStabilizer G s) S :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hclosed : IsClosed ((faceStabilizer G s).toSubgroup : Set G) :=
    (faceStabilizer G s).isClosed
  have : LocallyCompactSpace (faceStabilizer G s) := (faceStabilizer G s).isOpen.locallyCompactSpace
  have : SecondCountableTopology (faceStabilizer G s) :=
    inferInstanceAs (SecondCountableTopology {g : G | g ∈ faceStabilizer G s})
  have : ProperSMul (faceStabilizer G s) S :=
    inferInstanceAs (ProperSMul (faceStabilizer G s).toSubgroup S)
  have := compactSpace_faceStabilizer (fun v => (hv v).2) s (E.nonempty_face s hs)
  exact top_preserves_of_almostConnected.{u,v} hamenable hdesc (faceStabilizer G s) S
    (isEGModel_of_openSubgroup.{u,v} (faceStabilizer G s) hS) J Y

end Bost.Simplicial
