module

public import Bost.Criterion.Simplicial.InducedBijective
public import Bost.Criterion.Simplicial.CellBijective
public import Bost.Criterion.Simplicial.FaceSum
public import Bost.Criterion.Gamma.CompactAssembly
public import Bost.Criterion.Gamma.InducedAssembly
public import Bost.Criterion.Gamma.InducedAssemblyStage
public import Bost.Criterion.Gamma.InducedIsomorphismHaar
public import Definitions.BottInst

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure TopologicalSpace

namespace Bost.Simplicial

open KK KK.Orbit Analytic Statement LocallyCompact MeyerNest MeyerNest.ClosedInduction
  Criterion.Haar Criterion.Gamma Amenable.HigsonKasparov

universe u v

attribute [local instance] Top.group

attribute [-instance] CompactSpace.sigmaCompact

set_option allowUnsafeReducibility true
attribute [local irreducible] Bost.Criterion.Haar.lift Bost.Criterion.Haar.reducedLift
  Bost.Criterion.Haar.point Bost.Analytic.NonUnitalK Bost.Analytic.BanachAlgebraObject.kFunctor
  Bost.Criterion.Haar.Green.greenEquiv

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ]

theorem compactInducedAssembly_bijective_of_descent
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
    (hS : IsEGModel G S) (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L) :
    letI := hL.isClosed
    Function.Bijective
      (((family.{max u v,v} μ S).transform (reducedComparisonNat.{max u v,v} μ 0)).assemble
        (B.ind.{u,v} L)) := by
  have : IsClosed (L : Set G) := hL.isClosed
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have : LocallyCompactSpace L := (hL.isClosed).locallyCompactSpace
  have : SecondCountableTopology L :=
    TopologicalSpace.Subtype.secondCountableTopology (L : Set G)
  have : ContinuousSMul L S :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let ν : Measure L := haarMeasure ⊤
  have : IsProbabilityMeasure ν := ⟨haarMeasure_self⟩
  have hLS : IsEGModel L S := isEGModel_of_compact_subgroup.{u,v} L hL hS
  obtain ⟨V,_,_,_,_,_,E,hE,hv⟩ := exists_isEGModel.{max u v} (G := G)
  have : ContinuousSMul L V :=
    ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
  have hface (s : Finset V) (hs : s ∈ E.faces) : CompactSpace (faceStabilizer G s ⧸
      Subgroup.connectedComponentOfOne (faceStabilizer G s)) :=
    compactSpace_faceStabilizer (fun v => (hv v).2) s (E.nonempty_face s hs)
  have h62 : ∀ s ∈ E.faces, ∀ (i : orbitIndex L s)
      (D : Obj.{max u v} ℂ (doubleCosetStabilizer L (faceStabilizer G s) i)),
      letI : LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
        (faceStabilizer G s).isOpen.locallyCompactSpace
      letI : ContinuousSMul (faceStabilizer G s).toSubgroup S :=
        ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
      letI : ProperSMul (faceStabilizer G s).toSubgroup S :=
        properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed
      letI : LocallyCompactSpace (doubleCosetStabilizer L (faceStabilizer G s) i) :=
        (doubleCosetStabilizer_isClosed L (faceStabilizer G s) i).locallyCompactSpace
      letI : ContinuousSMul (doubleCosetStabilizer L (faceStabilizer G s) i) S :=
        ⟨((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).smul
          continuous_snd⟩
      letI : CompactSpace (doubleCosetStabilizer L (faceStabilizer G s) i) :=
        isCompact_doubleCosetStabilizer L s i
      letI : MeasurableSpace (doubleCosetStabilizer L (faceStabilizer G s) i) := borel _
      letI : BorelSpace (doubleCosetStabilizer L (faceStabilizer G s) i) := ⟨rfl⟩
      Function.Bijective (inducedTop.{u,v} (G := (faceStabilizer G s).toSubgroup)
        (doubleCosetStabilizer L (faceStabilizer G s) i) Measure.haar D (S := S)) := by
    intro s hs i D
    have : LocallyCompactSpace (faceStabilizer G s) :=
      (faceStabilizer G s).isOpen.locallyCompactSpace
    have : SecondCountableTopology (faceStabilizer G s) :=
      inferInstanceAs (SecondCountableTopology {g : G | g ∈ faceStabilizer G s})
    have : ContinuousSMul (faceStabilizer G s) S :=
      ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
    have : ProperSMul (faceStabilizer G s) S :=
      properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed
    have := hface s hs
    obtain ⟨γ⟩ := nonempty_gammaElement_of_almostConnected.{u,v} (U := faceStabilizer G s)
      (hface s hs) hamenable
    have : IsClosed (doubleCosetStabilizer L (faceStabilizer G s) i :
        Set (faceStabilizer G s)) := doubleCosetStabilizer_isClosed L (faceStabilizer G s) i
    have : LocallyCompactSpace (doubleCosetStabilizer L (faceStabilizer G s) i) :=
      (doubleCosetStabilizer_isClosed L (faceStabilizer G s) i).locallyCompactSpace
    have : CompactSpace (doubleCosetStabilizer L (faceStabilizer G s) i) :=
      isCompact_doubleCosetStabilizer L s i
    let : MeasurableSpace (doubleCosetStabilizer L (faceStabilizer G s) i) := borel _
    have : BorelSpace (doubleCosetStabilizer L (faceStabilizer G s) i) := ⟨rfl⟩
    exact inducedTop_bijective_of_descent.{u,v} hdesc (G := faceStabilizer G s)
      (doubleCosetStabilizer L (faceStabilizer G s) i) Measure.haar S γ
      (γ.res_eq_id _ (isCompact_iff_compactSpace.mpr inferInstance))
      (isEGModel_of_openSubgroup.{u,v} (faceStabilizer G s) hS) D
  have h65 : ∀ s ∈ E.faces, ∀ (I : Type) [Countable I]
      (X : I → Obj.{max u v} ℂ (faceStabilizer G s)),
      letI : LocallyCompactSpace (faceStabilizer G s).toSubgroup :=
        (faceStabilizer G s).isOpen.locallyCompactSpace
      letI : ContinuousSMul (faceStabilizer G s) S :=
        ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
      PreservesColimit (Discrete.functor X) (Top.functor (G := faceStabilizer G s) S) := by
    intro s hs I _ X
    have : LocallyCompactSpace (faceStabilizer G s) :=
      (faceStabilizer G s).isOpen.locallyCompactSpace
    have : SecondCountableTopology (faceStabilizer G s) :=
      inferInstanceAs (SecondCountableTopology {g : G | g ∈ faceStabilizer G s})
    have : ContinuousSMul (faceStabilizer G s) S :=
      ⟨(continuous_subtype_val.comp continuous_fst).smul continuous_snd⟩
    have : ProperSMul (faceStabilizer G s) S :=
      properSMul_of_map_closed (faceStabilizer G s).toSubgroup (faceStabilizer G s).isClosed
    have := hface s hs
    exact top_preserves_of_almostConnected.{u,v} hamenable hdesc (faceStabilizer G s) S
      (isEGModel_of_openSubgroup.{u,v} (faceStabilizer G s) hS) I X
  have hind : Function.Bijective (inducedTop.{u,v} L ν B (S := S)) :=
    inducedTop_bijective.{u,v} L E ν B hS hE fun _ s _ j =>
      cellInduction_bijective.{u,v} L E ν B h62 h65 s j
  obtain ⟨αH⟩ := hdesc L ν S hLS (pointGamma.{u,v} L)
  have hfamily : Function.Bijective ((family.{max u v,v} ν S).assemble B) :=
    compactFamily_bijective_of_descent.{u,v} ν S αH B
  have square : (reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} L) ∘
        inducedTop.{u,v} L ν B (S := S) =
      Green.greenEquiv.{u,v} μ L ν B ∘ (family.{max u v,v} ν S).assemble B :=
    funext fun a => (greenEquiv_assemble.{u,v} L μ ν B a).symm
  change Function.Bijective ((reducedFamily.{u,v} μ S).assemble (B.ind.{u,v} L))
  refine (Function.Bijective.of_comp_iff _ hind).mp ?_
  rw [square]
  exact (Green.greenEquiv.{u,v} μ L ν B).bijective.comp hfamily

end Bost.Simplicial
