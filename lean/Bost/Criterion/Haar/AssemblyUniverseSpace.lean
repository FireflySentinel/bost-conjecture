module

public import Bost.Criterion.Haar.AssemblyUniverseLiftK

@[expose] public noncomputable section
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

section Subspace

variable {K L : Type*} [Group K] [TopologicalSpace K] [Group L] [TopologicalSpace L]
  (f : L ≃ₜ* K) {S : Type u} [TopologicalSpace S] [MulAction K S] [MulAction L S]
  (hs : ∀ (l : L) (s : S), l • s = f l • s)

def subspaceTransport (Z : CocompactSubspace K S) : CocompactSubspace L S where
  carrier := Z.carrier
  smul_mem l x hx := by
    rw [hs]
    exact Z.smul_mem (f l) hx
  isClosed := Z.isClosed
  exists_isCompact := by
    obtain ⟨C, hC, hc⟩ := Z.exists_isCompact
    refine ⟨C, hC, hc.trans fun x hx => ?_⟩
    obtain ⟨g, -, k, hk, rfl⟩ := hx
    exact ⟨f.symm g, Set.mem_univ _, k, hk, by
      change f.symm g • k = g • k
      rw [hs, f.apply_symm_apply]⟩

include hs in
omit [TopologicalSpace S] in
theorem transport_inv_smul (l : L) (s : S) : l⁻¹ • s = (f l)⁻¹ • s := by
  rw [hs, map_inv]

include hs in
theorem isEGModel_transport (hS : IsEGModel K S) : IsEGModel L S := by
  intro Z _ _ _ _ _ _ _
  let : MulAction K Z := MulAction.compHom Z f.symm.toMulEquiv.toMonoidHom
  have hz (k : K) (z : Z) : k • z = f.symm k • z := rfl
  have hz' (l : L) (z : Z) : l • z = f l • z := by
    change l • z = f.symm (f l) • z
    rw [f.symm_apply_apply]
  have hs' (k : K) (s : S) : k • s = f.symm k • s := by
    rw [hs, f.apply_symm_apply]
  have hc : Continuous (fun p : K × Z => (f.symm p.1, p.2)) :=
    ((show Continuous f.symm from f.symm.continuous).comp continuous_fst).prodMk continuous_snd
  let : ContinuousSMul K Z :=
    ⟨(continuous_smul : Continuous (fun q : L × Z => q.1 • q.2)).comp hc⟩
  let : ProperSMul K Z :=
    ⟨(ProperSMul.isProperMap_smul_pair (G := L) (X := Z)).comp
      (f.symm.toHomeomorph.prodCongr (Homeomorph.refl Z)).isProperMap⟩
  obtain ⟨⟨φ, hφ⟩, hu⟩ := hS Z
  refine ⟨⟨φ, fun l z => ?_⟩, fun f₁ f₂ h₁ h₂ => ?_⟩
  · rw [hz' l z, hφ, ← hs]
  · have t (ψ : C(Z, S)) (hψ : ∀ (l : L) (z : Z), ψ (l • z) = l • ψ z) (k : K) (z : Z) :
        ψ (k • z) = k • ψ z := by
      rw [hz, hψ, ← hs']
    obtain ⟨F, hF⟩ := hu f₁ f₂ (t f₁ h₁) (t f₂ h₂)
    refine ⟨F, fun τ l z => ?_⟩
    rw [hz' l z, hF, ← hs]

end Subspace

section Space

variable {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]
  [MulAction H S] [ContinuousSMul H S] (hs : ∀ (h : H) (s : S), h • s = e h • s)

def spaceTransportHom (Z : CocompactSubspace G S) :
    EquivHom (spaceObj 𝕜 (subspaceTransport e hs Z))
      ((groupPullback.{u} (𝕜 := 𝕜) e).obj (spaceObj 𝕜 Z)) where
  toHom := show C₀(Z, 𝕜) →⋆ₙₐ[𝕜] C₀(Z, 𝕜) from NonUnitalStarAlgHom.id 𝕜 C₀(Z, 𝕜)
  equivariant h f := ZeroAtInftyContinuousMap.ext fun y => by
    change (show C₀(Z, 𝕜) from f) _ = (show C₀(Z, 𝕜) from f) _
    congr 1
    exact Subtype.ext (transport_inv_smul e hs h (y : S))

def spaceTransportInv (Z : CocompactSubspace G S) :
    EquivHom ((groupPullback.{u} (𝕜 := 𝕜) e).obj (spaceObj 𝕜 Z))
      (spaceObj 𝕜 (subspaceTransport e hs Z)) where
  toHom := show C₀(Z, 𝕜) →⋆ₙₐ[𝕜] C₀(Z, 𝕜) from NonUnitalStarAlgHom.id 𝕜 C₀(Z, 𝕜)
  equivariant h f := ZeroAtInftyContinuousMap.ext fun y => by
    change (show C₀(Z, 𝕜) from f) _ = (show C₀(Z, 𝕜) from f) _
    congr 1
    exact Subtype.ext (transport_inv_smul e hs h (y : S)).symm

omit [NeZero (BottData.c 𝕜)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceTransport_hom_inv (Z : CocompactSubspace G S) :
    ofHom (spaceTransportHom (𝕜 := 𝕜) e hs Z) ≫ ofHom (spaceTransportInv e hs Z) = 𝟙 _ := by
  rw [← ofHom_comp, ← ofHom_id]
  rfl

omit [NeZero (BottData.c 𝕜)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceTransport_inv_hom (Z : CocompactSubspace G S) :
    ofHom (spaceTransportInv (𝕜 := 𝕜) e hs Z) ≫ ofHom (spaceTransportHom e hs Z) = 𝟙 _ := by
  rw [← ofHom_comp, ← ofHom_id]
  rfl

omit [NeZero (BottData.c 𝕜)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceTransport_restrict {Z W : CocompactSubspace G S} (h : Z ≤ W)
    (h' : subspaceTransport e hs Z ≤ subspaceTransport e hs W) :
    ofHom (spaceTransportHom (𝕜 := 𝕜) e hs W) ≫
        (groupPullback e).map (ofHom (restrict h)) =
      ofHom (restrict h') ≫ ofHom (spaceTransportHom e hs Z) := by
  refine (congrArg (fun m => ofHom (spaceTransportHom (𝕜 := 𝕜) e hs W) ≫ m)
    (pullback_map_ofHom _ _ (restrict h))).trans ?_
  exact (ofHom_comp _ _).symm.trans ((congrArg ofHom (EquivHom.ext fun _ => rfl)).trans
    (ofHom_comp (restrict h') (spaceTransportHom e hs Z)))

omit [NeZero (BottData.c 𝕜)] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceTransport_restrict_inv {Z W : CocompactSubspace G S} (h : Z ≤ W)
    (h' : subspaceTransport e hs Z ≤ subspaceTransport e hs W) :
    ofHom (spaceTransportInv (𝕜 := 𝕜) e hs W) ≫ ofHom (restrict h') =
      (groupPullback e).map (ofHom (restrict h)) ≫ ofHom (spaceTransportInv e hs Z) := by
  refine Eq.trans ?_ (congrArg (fun m => m ≫ ofHom (spaceTransportInv (𝕜 := 𝕜) e hs Z))
    (pullback_map_ofHom _ _ (restrict h))).symm
  exact (ofHom_comp (spaceTransportInv e hs W) (restrict h')).symm.trans
    ((congrArg ofHom (EquivHom.ext fun _ => rfl)).trans
      (ofHom_comp ((restrict h).pullback e.toMonoidHom e.continuous) (spaceTransportInv e hs Z)))

def stageForward (Y : Obj.{u} 𝕜 G) (Z : CocompactSubspace G S) :
    (spaceObj 𝕜 Z ⟶ Y) →+
      Top.space S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y) :=
  (Top.stage (subspaceTransport e hs Z) _).comp (AddMonoidHom.mk'
    (fun x => ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x)
    fun a b => by rw [Functor.map_add, Preadditive.comp_add])

def spaceForward (Y : Obj.{u} 𝕜 G) :
    Top.space S Y →+ Top.space S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y) :=
  Top.fromStages (stageForward e hs Y) (by
    intro Z W h x
    have h' : subspaceTransport e hs Z ≤ subspaceTransport e hs W := h
    change Top.stage _ _ (ofHom (spaceTransportHom e hs W) ≫
        (groupPullback e).map (ofHom (restrict h) ≫ x)) =
      Top.stage _ _ (ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x)
    rw [Functor.map_comp, ← Category.assoc, spaceTransport_restrict e hs h h', Category.assoc]
    exact (Top.step h' _).symm)

def stageBackward (Y : Obj.{u} 𝕜 G) (Z : CocompactSubspace H S) (Z₀ : CocompactSubspace G S)
    (hZ : subspaceTransport e hs Z₀ = Z) :
    (spaceObj 𝕜 Z ⟶ (groupPullback.{u} (𝕜 := 𝕜) e).obj Y) →+ Top.space S Y :=
  (Top.stage Z₀ Y).comp (AddMonoidHom.mk'
    (fun x => (groupPullbackFullyFaithful e).preimage
      (ofHom (spaceTransportInv e hs Z₀) ≫ (hZ ▸ x)))
    fun a b => by
      subst hZ
      apply (groupPullbackFullyFaithful (𝕜 := 𝕜) e).map_injective
      rw [Functor.map_add, Functor.FullyFaithful.map_preimage,
        Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
        Preadditive.comp_add])

def subspaceBack (hs' : ∀ (g : G) (s : S), g • s = e.symm g • s) (Z : CocompactSubspace H S) :
    CocompactSubspace G S :=
  subspaceTransport e.symm hs' Z

def spaceBackward (hs' : ∀ (g : G) (s : S), g • s = e.symm g • s) (Y : Obj.{u} 𝕜 G) :
    Top.space S ((groupPullback.{u} (𝕜 := 𝕜) e).obj Y) →+ Top.space S Y :=
  Top.fromStages (fun Z => stageBackward e hs Y Z (subspaceBack e hs' Z) rfl) (by
    intro Z W h x
    have h₀ : subspaceBack e hs' Z ≤ subspaceBack e hs' W := h
    change Top.stage (subspaceBack e hs' W) Y ((groupPullbackFullyFaithful e).preimage
        (ofHom (spaceTransportInv e hs (subspaceBack e hs' W)) ≫ (ofHom (restrict h) ≫ x))) =
      Top.stage (subspaceBack e hs' Z) Y ((groupPullbackFullyFaithful e).preimage
        (ofHom (spaceTransportInv e hs (subspaceBack e hs' Z)) ≫ x))
    have k : (groupPullbackFullyFaithful (𝕜 := 𝕜) e).preimage
          (ofHom (spaceTransportInv e hs (subspaceBack e hs' W)) ≫ (ofHom (restrict h) ≫ x)) =
        ofHom (restrict h₀) ≫ (groupPullbackFullyFaithful e).preimage
          (ofHom (spaceTransportInv e hs (subspaceBack e hs' Z)) ≫ x) := by
      apply (groupPullbackFullyFaithful (𝕜 := 𝕜) e).map_injective
      rw [Functor.map_comp, Functor.FullyFaithful.map_preimage,
        Functor.FullyFaithful.map_preimage, ← Category.assoc]
      exact (congrArg (fun m => m ≫ x) (spaceTransport_restrict_inv e hs h₀ h)).trans
        (Category.assoc _ _ _)
    rw [k]
    exact (Top.step h₀ _).symm)

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceBackward_forward (hs' : ∀ (g : G) (s : S), g • s = e.symm g • s) (Y : Obj.{u} 𝕜 G)
    (a : Top.space S Y) : spaceBackward e hs hs' Y (spaceForward e hs Y a) = a := by
  refine Top.induction (P := fun a => spaceBackward e hs hs' Y (spaceForward e hs Y a) = a) ?_ a
  intro Z x
  change Top.stage Z Y ((groupPullbackFullyFaithful e).preimage
    (ofHom (spaceTransportInv e hs Z) ≫
      (ofHom (spaceTransportHom e hs Z) ≫ (groupPullback e).map x))) = Top.stage Z Y x
  rw [← Category.assoc, spaceTransport_inv_hom, Category.id_comp,
    Functor.FullyFaithful.preimage_map]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace H] [BorelSpace H] in
theorem spaceForward_surjective (hs' : ∀ (g : G) (s : S), g • s = e.symm g • s)
    (Y : Obj.{u} 𝕜 G) : Function.Surjective (spaceForward e hs Y) := by
  intro b
  refine Top.induction (P := fun b => ∃ a, spaceForward e hs Y a = b) ?_ b
  intro Z x
  let Z₀ := subspaceBack e hs' Z
  let x' : spaceObj 𝕜 (subspaceTransport e hs Z₀) ⟶ (groupPullback.{u} (𝕜 := 𝕜) e).obj Y := x
  refine ⟨Top.stage Z₀ Y ((groupPullbackFullyFaithful e).preimage
    (ofHom (spaceTransportInv e hs Z₀) ≫ x')), ?_⟩
  change Top.stage (subspaceTransport e hs Z₀) _ (ofHom (spaceTransportHom e hs Z₀) ≫
    (groupPullback e).map ((groupPullbackFullyFaithful e).preimage
      (ofHom (spaceTransportInv e hs Z₀) ≫ x'))) = Top.stage (subspaceTransport e hs Z₀) _ x'
  rw [Functor.FullyFaithful.map_preimage, ← Category.assoc, spaceTransport_hom_inv,
    Category.id_comp]

variable [ProperSMul G S] [ProperSMul H S]

include he hs in
omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [IsHaarMeasure μ] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [SecondCountableTopology H] [IsHaarMeasure ν] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] [ContinuousSMul H S]
  [ProperSMul G S] [ProperSMul H S] [TopologicalSpace S] in
theorem cutoff_integral_transport (f : S → ℝ) (s : S) :
    ∫ h : H, f (h⁻¹ • s) ∂ν = ∫ g : G, f (g⁻¹ • s) ∂μ := by
  rw [← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (fun g => f (g⁻¹ • s))]
  exact integral_congr_ae (ae_of_all ν fun h =>
    congrArg f (transport_inv_smul e hs h s))

include he in
def cutoffTransport (Z : CocompactSubspace G S) (c : Cutoff μ Z) :
    Cutoff ν (subspaceTransport e hs Z) where
  function := c.function
  compactSupport := c.compactSupport
  nonneg := c.nonneg
  normalize y := by
    let y' : Z := ⟨(y : S), y.2⟩
    refine Eq.trans ?_ (c.normalize y')
    rw [← he.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun g => c.function (g⁻¹ • y'))]
    exact integral_congr_ae (ae_of_all ν fun h =>
      congrArg c.function (Subtype.ext (transport_inv_smul e hs h (y : S))))

end Space

end Bost.Criterion.Haar
