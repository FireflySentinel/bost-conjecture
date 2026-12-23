module

public import Bost.Corollaries.Envelope
public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Analytic.KHomotopy

@[expose] public section

noncomputable section


namespace Bost.Corollaries


open Analytic

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {L L' : Type u} [NonUnitalNormedRing L] [StarRing L] [NormedSpace 𝕜 L]
  [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L]
  [NonUnitalNormedRing L'] [StarRing L'] [NormedSpace 𝕜 L']
  [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L']

variable (𝕜 L) in
def comparisonK (j : ℤ) : NonUnitalK 𝕜 (I := L) j →+ NonUnitalK 𝕜 (I := MaxCStar 𝕜 L) j :=
  nonUnitalKComparisonMap (toMax 𝕜 L).toNonUnitalAlgHom (continuous_toMax 𝕜 L) j

def envelopeK (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (j : ℤ) :
    NonUnitalK 𝕜 (I := MaxCStar 𝕜 L) j →+ NonUnitalK 𝕜 (I := MaxCStar 𝕜 L') j :=
  nonUnitalKComparisonMap (maxMap φ hφ).toNonUnitalAlgHom (continuous_maxMap φ hφ) j

theorem comparisonK_natural (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (hc : Continuous φ) (j : ℤ) :
    (comparisonK 𝕜 L' j).comp (nonUnitalKComparisonMap φ.toNonUnitalAlgHom hc j) =
      (envelopeK φ hφ j).comp (comparisonK 𝕜 L j) :=
  nonUnitalKComparisonMap_natural j _ _ _ _ _ _ _ _ rfl

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L'] in
theorem envelopeK_homotopy (φ : unitInterval → (L →⋆ₙₐ[𝕜] L')) (hφ : ∀ t a, ‖φ t a‖ ≤ ‖a‖)
    (hc : ∀ a, Continuous fun t => φ t a) (j : ℤ) :
    envelopeK (φ 0) (hφ 0) j = envelopeK (φ 1) (hφ 1) j :=
  nonUnitalK_map_eq_of_algHomotopy (fun t => (maxMap (φ t) (hφ t)).toNonUnitalAlgHom)
    (continuous_maxMap_uncurry φ hφ hc) j

theorem kmap_congr {M N : Type*} [NonUnitalNormedRing M] [NormedSpace 𝕜 M]
    [IsScalarTower 𝕜 M M] [SMulCommClass 𝕜 M M] [NonUnitalNormedRing N] [NormedSpace 𝕜 N]
    [IsScalarTower 𝕜 N N] [SMulCommClass 𝕜 N N] {f g : M →ₙₐ[𝕜] N} (hf : Continuous f)
    (hg : Continuous g) (h : f = g) (j : ℤ) :
    nonUnitalKComparisonMap f hf j = nonUnitalKComparisonMap g hg j := by
  subst h
  rfl

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] in
theorem envelopeK_id (j : ℤ) :
    envelopeK (NonUnitalStarAlgHom.id 𝕜 L) (fun _ => le_rfl) j = AddMonoidHom.id _ :=
  nonUnitalKComparisonMap_id j _

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L'] in
theorem envelopeK_congr {φ φ' : L →⋆ₙₐ[𝕜] L'} (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (hφ' : ∀ a, ‖φ' a‖ ≤ ‖a‖)
    (h : φ = φ') (j : ℤ) : envelopeK φ hφ j = envelopeK φ' hφ' j := by
  subst h
  rfl

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L'] in
theorem envelopeK_comp {L'' : Type u} [NonUnitalNormedRing L''] [StarRing L''] [NormedSpace 𝕜 L'']
    (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (ψ : L' →⋆ₙₐ[𝕜] L'') (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖)
    (j : ℤ) :
    envelopeK (ψ.comp φ) (fun a => (hψ (φ a)).trans (hφ a)) j =
      (envelopeK ψ hψ j).comp (envelopeK φ hφ j) := by
  have key : (maxMap (ψ.comp φ) (fun a => (hψ (φ a)).trans (hφ a))).toNonUnitalAlgHom =
      (maxMap ψ hψ).toNonUnitalAlgHom.comp (maxMap φ hφ).toNonUnitalAlgHom :=
    NonUnitalAlgHom.ext fun _ => rfl
  have hc : Continuous ((maxMap ψ hψ).toNonUnitalAlgHom.comp (maxMap φ hφ).toNonUnitalAlgHom) :=
    (continuous_maxMap ψ hψ).comp (continuous_maxMap φ hφ)
  exact (kmap_congr _ hc key j).trans (nonUnitalKComparisonMap_comp j _ _ _ _ hc)

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L'] in
def envelopeKEquiv (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (ψ : L' →⋆ₙₐ[𝕜] L)
    (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (h₁ : ∀ a, ψ (φ a) = a) (h₂ : ∀ b, φ (ψ b) = b) (j : ℤ) :
    NonUnitalK 𝕜 (I := MaxCStar 𝕜 L) j ≃+ NonUnitalK 𝕜 (I := MaxCStar 𝕜 L') j where
  toFun := envelopeK φ hφ j
  invFun := envelopeK ψ hψ j
  left_inv x := by
    have e := congrArg (fun F => F x) ((envelopeK_comp φ hφ ψ hψ j).symm.trans
      ((envelopeK_congr _ (fun _ => le_rfl) (NonUnitalStarAlgHom.ext h₁) j).trans (envelopeK_id j)))
    exact e
  right_inv x := by
    have e := congrArg (fun F => F x) ((envelopeK_comp ψ hψ φ hφ j).symm.trans
      ((envelopeK_congr _ (fun _ => le_rfl) (NonUnitalStarAlgHom.ext h₂) j).trans (envelopeK_id j)))
    exact e
  map_add' := map_add _

omit [IsScalarTower 𝕜 L L] [SMulCommClass 𝕜 L L] [IsScalarTower 𝕜 L' L'] [SMulCommClass 𝕜 L' L'] in
theorem envelopeKEquiv_apply (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (ψ : L' →⋆ₙₐ[𝕜] L)
    (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (h₁ : ∀ a, ψ (φ a) = a) (h₂ : ∀ b, φ (ψ b) = b) (j : ℤ)
    (x : NonUnitalK 𝕜 (I := MaxCStar 𝕜 L) j) :
    envelopeKEquiv φ hφ ψ hψ h₁ h₂ j x = envelopeK φ hφ j x := rfl

end Bost.Corollaries
