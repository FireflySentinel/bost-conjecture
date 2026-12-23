module

public import Bost.MeyerNest.GammaProper
public import Bost.MeyerNest.DoubledInducedCoefficient
public import Bost.MeyerNest.UniverseLocalizing
public import Bost.LieQuotient.GlobalSlice
public import Bost.LocallyCompact.CompactQuotientPullback
public import OAI.Analysis.WeakInfiniteness.ULiftCStar
public import OAI.Analysis.WeakInfiniteness.NonUnitalClosedRange

@[expose] public noncomputable section

open Set Topology CategoryTheory MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.LieQuotient.SymmetricModel

open Bost.Analytic

variable {H : Type*} [Group H] [TopologicalSpace H] (M : SymmetricModel H)

def rangeModel : SymmetricModel M.chartGroup where
  n := M.n
  G := M.G
  isClosed_G := M.isClosed_G
  transpose_mem := M.transpose_mem
  exp_smul_mem := M.exp_smul_mem
  ρ := M.ρ.range.subtype
  continuous_ρ := continuous_subtype_val
  range_le := by
    rw [Subgroup.range_subtype]
    exact M.range_le
  component_subset := by
    rw [Subgroup.range_subtype]
    exact M.component_subset
  amenable := fun K hK => by
    have hc : IsCompact (K.comap M.ρ.range.subtype : Set M.ρ.range) :=
      M.isClosed_range.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have : CompactSpace (K.comap M.ρ.range.subtype) := isCompact_iff_compactSpace.mp hc
    let : MeasurableSpace (K.comap M.ρ.range.subtype) := borel _
    have : BorelSpace (K.comap M.ρ.range.subtype) := ⟨rfl⟩
    exact ⟨InvariantRUCMean.ofCompactGroup (G := K.comap M.ρ.range.subtype)⟩
  isClosed_range := by
    rw [Subgroup.range_subtype]
    exact M.isClosed_range
  component_mem_nhds := M.component_mem_nhds

theorem secondCountableTopology_chartGroup : SecondCountableTopology M.chartGroup := by
  have : SecondCountableTopology (Matrix (Fin M.n) (Fin M.n) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin M.n → Fin M.n → ℝ))
  have : SecondCountableTopology (Matrix (Fin M.n) (Fin M.n) ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isInducing.secondCountableTopology
  have : SecondCountableTopology (Matrix.GeneralLinearGroup (Fin M.n) ℝ) :=
    Units.isInducing_embedProduct.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

theorem isCompact_rangeModel_Ktilde : IsCompact (M.rangeModel.Ktilde : Set M.chartGroup) :=
  M.isClosed_range.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_orthogonalGL M.n)

end Bost.LieQuotient.SymmetricModel

namespace Bost.MeyerNest

open Bost.KK Bost.KK.External Bost.Analytic Bost.Statement Bost.LocallyCompact Bost.Lafforgue
open Bost.Lafforgue.Dirac Bost.LieQuotient Bost.Amenable.HigsonKasparov Bost.Criterion.Haar
open OAI.WeakPureInfiniteness

universe u v

section Reindex

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  (q : G →* H) (hq : Continuous q)

def reindexUnitIso :
    (reindex.{0,max u v,v,0} q hq).obj Obj.unit ≅ (Obj.unit : Obj.{max u v} ℂ G) := by
  let X : Obj.{0} ℂ G := (Obj.unit : Obj.{0} ℂ H).pullback q hq
  let : Small.{max u v} X.alg.carrier := smallOfSeparable _
  let g : (CoefficientUniverse.obj.{0,max u v,v} X).alg.carrier →⋆ₙₐ[ℂ] ULift.{max u v} ℂ :=
    ((uliftStarAlgEquiv.{0,max u v} (A := ℂ)).symm.toStarAlgHom.toNonUnitalStarAlgHom).comp
      (((uliftStarAlgEquiv.{0,0} (A := ℂ)).toStarAlgHom.toNonUnitalStarAlgHom).comp
        (shrinkDown : (CoefficientUniverse.obj.{0,max u v,v} X).alg.carrier →⋆ₙₐ[ℂ] X.alg.carrier))
  let f : EquivHom (CoefficientUniverse.obj.{0,max u v,v} X) (Obj.unit : Obj.{max u v} ℂ G) :=
    ⟨g, fun x a => by
      change ULift.up (shrinkDown (CoefficientUniverse.action X x a)).down =
        ULift.up (shrinkDown a).down
      exact congrArg (fun y : ULift.{0} ℂ => ULift.up.{max u v} y.down)
        (CoefficientUniverse.down_action X x a)⟩
  refine KKCone.isoOfBijective f ?_
  exact ((uliftStarAlgEquiv.{0,max u v} (A := ℂ)).symm.bijective.comp
    ((uliftStarAlgEquiv.{0,0} (A := ℂ)).bijective.comp (shrinkEquiv (X := X.alg.carrier)).bijective))

variable (ho : IsOpenMap q) (hs : Function.Surjective q) (L : Subgroup H) [hL : IsClosed (L : Set H)]
  (B : Obj.{0} ℂ L)

local instance reindexLocallyCompactSpace : LocallyCompactSpace L := hL.locallyCompactSpace

abbrev reindexCoefficient : Obj.{max u v} ℂ (L.comap q) :=
  CoefficientUniverse.obj (B.pullback (comapSubgroupHom q L) (continuous_comapSubgroupHom q L hq))

include ho hs in
theorem nonempty_reindexInd_iso : letI : IsClosed (L.comap q : Set G) := hL.preimage hq
    Nonempty ((reindex.{0,max u v,v,0} q hq).obj (B.ind L) ≅
      (reindexCoefficient.{u,v} q hq L B).ind (L.comap q)) := by
  let : IsClosed (L.comap q : Set G) := hL.preimage hq
  let : LocallyCompactSpace (L.comap q) := (hL.preimage hq).locallyCompactSpace
  let C : Obj.{0} ℂ (L.comap q) :=
    B.pullback (comapSubgroupHom q L) (continuous_comapSubgroupHom q L hq)
  let I : Obj.{0} ℂ G := (B.ind L).pullback q hq
  let : Small.{max u v} C.alg.carrier := smallOfSeparable _
  let : Small.{max u v} I.alg.carrier := smallOfSeparable _
  let D := (CoefficientUniverse.obj.{0,max u v,v} I).alg.carrier
  let E := CoefficientUniverse.obj.{0,max u v,v} C
  let φ : (G ⧸ L.comap q) ≃ₜ (H ⧸ L) := comapCosetHomeomorph q L hq ho hs
  have hφ (g : G) : φ (g : G ⧸ L.comap q) = (q g : H ⧸ L) := rfl
  let up : B.alg.carrier →⋆ₙₐ[ℂ] E.alg.carrier :=
    (shrinkUp.{max u v} : C.alg.carrier →⋆ₙₐ[ℂ] E.alg.carrier)
  let down : E.alg.carrier →⋆ₙₐ[ℂ] B.alg.carrier :=
    (shrinkDown : E.alg.carrier →⋆ₙₐ[ℂ] C.alg.carrier)
  have hud (y : E.alg.carrier) : up (down y) = y :=
    (shrinkEquiv (X := C.alg.carrier)).symm_apply_apply y
  have hdu (x : B.alg.carrier) : down (up x) = x :=
    (shrinkEquiv (X := C.alg.carrier)).apply_symm_apply x
  have hupact (k : L.comap q) (x : B.alg.carrier) :
      up (B.alg.action (comapSubgroupHom q L k) x) = E.alg.action k (up x) :=
    CoefficientUniverse.up_action C k x
  have hdownact (k : L.comap q) (y : E.alg.carrier) :
      down (E.alg.action k y) = B.alg.action (comapSubgroupHom q L k) (down y) :=
    CoefficientUniverse.down_action C k y
  have hupinv (k : L.comap q) (x : B.alg.carrier) :
      up (B.alg.action (comapSubgroupHom q L k)⁻¹ x) = E.alg.action k⁻¹ (up x) := by
    rw [← map_inv (comapSubgroupHom q L)]
    exact hupact _ _
  have hup (a : B.alg.carrier) : ‖up a‖ = ‖a‖ :=
    NonUnitalStarAlgHom.norm_map up (Function.LeftInverse.injective hdu) a
  have hupc : Continuous up := nonUnitalStarHom_continuous up
  have hdownc : Continuous down := nonUnitalStarHom_continuous down
  let F (f : Induced L B.alg.action) : Induced (L.comap q) E.alg.action := by
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun g => up (f.val (q g)))
      (hupc.comp (f.val.continuous.comp hq)) ‖f‖ (fun g => (hup _).trans_le (f.norm_apply_le _)), ?_, ?_⟩
    · intro g k
      change up (f.val (q (g * k))) = E.alg.action k⁻¹ (up (f.val (q g)))
      rw [map_mul]
      exact (congrArg up (f.apply_mul (q g) (comapSubgroupHom q L k))).trans (hupinv k _)
    · intro ε hε
      obtain ⟨S, hS, h⟩ := f.vanishes ε hε
      refine ⟨φ.symm '' S, hS.image φ.symm.continuous, fun g hg => ?_⟩
      change ‖up (f.val (q g))‖ < ε
      rw [hup]
      exact h (q g) (fun hg' => hg ⟨φ (g : G ⧸ L.comap q), hg', φ.symm_apply_apply _⟩)
  have hF (f : Induced L B.alg.action) (g : G) : (F f).val g = up (f.val (q g)) := rfl
  let Fa : Induced L B.alg.action →⋆ₙₐ[ℂ] Induced (L.comap q) E.alg.action :=
    { toFun := F
      map_zero' := Subtype.ext (BoundedContinuousFunction.ext fun _ => map_zero up)
      map_add' := fun a b => Subtype.ext (BoundedContinuousFunction.ext fun _ => map_add up _ _)
      map_mul' := fun a b => Subtype.ext (BoundedContinuousFunction.ext fun _ => map_mul up _ _)
      map_smul' := fun r a => Subtype.ext (BoundedContinuousFunction.ext fun _ => map_smul up r _)
      map_star' := fun a => Subtype.ext (BoundedContinuousFunction.ext fun _ => map_star up _) }
  let dI : D →⋆ₙₐ[ℂ] Induced L B.alg.action :=
    (shrinkDown : D →⋆ₙₐ[ℂ] I.alg.carrier)
  let uI (b : Induced L B.alg.action) : D := (shrinkUp.{max u v} : I.alg.carrier →⋆ₙₐ[ℂ] D) b
  have hdIu (b : Induced L B.alg.action) : dI (uI b) = b :=
    (shrinkEquiv (X := I.alg.carrier)).apply_symm_apply b
  have hdIinj : Function.Injective dI := (shrinkEquiv (X := I.alg.carrier)).injective
  have hdIact (g : G) (a : D) : dI (CoefficientUniverse.action I g a) =
      inducedAction L B.alg.action (q g) (dI a) :=
    CoefficientUniverse.down_action I g a
  have he (g : G) (a : D) : Fa (dI (CoefficientUniverse.action I g a)) =
      inducedAction (L.comap q) E.alg.action g (Fa (dI a)) := by
    rw [hdIact]
    refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
    change up ((dI a).val ((q g)⁻¹ * q x)) = up ((dI a).val (q (g⁻¹ * x)))
    rw [← map_inv q, ← map_mul q]
  have hinj : Function.Injective Fa := by
    intro a b h
    refine Subtype.ext (BoundedContinuousFunction.ext fun x => ?_)
    obtain ⟨g, rfl⟩ := hs x
    have hh : up (a.val (q g)) = up (b.val (q g)) :=
      congrArg (fun y : Induced (L.comap q) E.alg.action => y.val g) h
    exact Function.LeftInverse.injective hdu hh
  have hsurj : Function.Surjective Fa := by
    intro a
    let lift := Function.surjInv hs
    have hlift (h : H) : q (lift h) = h := Function.surjInv_eq hs h
    let f (h : H) : B.alg.carrier := down (a.val (lift h))
    have hinv (g g' : G) (hg : q g = q g') : a.val g = a.val g' := by
      have hn : q (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, hg, inv_mul_cancel]
      have hm : g⁻¹ * g' ∈ L.comap q := by
        change q (g⁻¹ * g') ∈ L
        rw [hn]
        exact L.one_mem
      let k : L.comap q := ⟨_, hm⟩
      have h := a.apply_mul g k
      rw [show g * (k : G) = g' from mul_inv_cancel_left g g'] at h
      rw [h]
      have hk : comapSubgroupHom q L k⁻¹ = 1 := by
        refine Subtype.ext ?_
        change q ((g⁻¹ * g')⁻¹) = 1
        rw [map_inv, hn, inv_one]
      have h' := hdownact k⁻¹ (a.val g)
      rw [hk, IsometricAction.one_apply] at h'
      exact Function.LeftInverse.injective hud h'.symm
    have hfq (g : G) : f (q g) = down (a.val g) := congrArg down (hinv _ _ (hlift (q g)))
    have hqq : IsOpenQuotientMap q := ⟨hs, hq, ho⟩
    have hf : Continuous f := by
      apply hqq.continuous_comp_iff.mp
      exact (hdownc.comp a.val.continuous).congr fun g => (hfq g).symm
    have hb (h : H) : ‖f h‖ ≤ ‖a‖ :=
      (NonUnitalStarAlgHom.norm_apply_le down _).trans (a.norm_apply_le _)
    let b : Induced L B.alg.action := by
      refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf ‖a‖ hb, ?_, ?_⟩
      · intro h k
        obtain ⟨g, rfl⟩ := hs h
        obtain ⟨m, hm⟩ := hs (k : H)
        have hmL : m ∈ L.comap q := by
          change q m ∈ L
          rw [hm]
          exact k.2
        have hk : k = comapSubgroupHom q L ⟨m, hmL⟩ := Subtype.ext hm.symm
        change f (q g * k) = B.alg.action k⁻¹ (f (q g))
        rw [hk]
        change f (q g * q m) = B.alg.action (comapSubgroupHom q L ⟨m, hmL⟩)⁻¹ (f (q g))
        rw [← map_mul, hfq, hfq, ← map_inv (comapSubgroupHom q L), ← hdownact]
        exact congrArg down (a.apply_mul g ⟨m, hmL⟩)
      · intro ε hε
        obtain ⟨S, hS, h⟩ := a.vanishes ε hε
        refine ⟨φ '' S, hS.image φ.continuous, fun x hx => ?_⟩
        obtain ⟨g, rfl⟩ := hs x
        change ‖f (q g)‖ < ε
        rw [hfq]
        refine lt_of_le_of_lt (NonUnitalStarAlgHom.norm_apply_le down _) (h g fun hg => hx ?_)
        exact ⟨_, hg, hφ g⟩
    refine ⟨b, Subtype.ext (BoundedContinuousFunction.ext fun g => ?_)⟩
    change up (f (q g)) = a.val g
    rw [hfq, hud]
  have hdIsurj : Function.Surjective dI := fun b => ⟨uI b, hdIu b⟩
  let g : EquivHom (CoefficientUniverse.obj.{0,max u v,v} I) (E.ind (L.comap q)) := ⟨Fa.comp dI, he⟩
  exact ⟨KKCone.isoOfBijective g ⟨hinj.comp hdIinj, hsurj.comp hdIsurj⟩⟩

end Reindex

end Bost.MeyerNest
