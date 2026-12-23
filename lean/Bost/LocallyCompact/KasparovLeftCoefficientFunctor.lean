module

public import Bost.LocallyCompact.KasparovHomotopyClasses

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

variable {𝕜 G A B D V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [StarRing D] [CStarRing D]
    [NonUnitalNormedRing V] [NormedSpace 𝕜 V] [StarRing V] [CStarRing V]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}
    {δ : IsometricAction 𝕜 G D} {ν : IsometricAction 𝕜 G V}
    [δ.StronglyContinuous] [ν.StronglyContinuous]

variable (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x)=α g (φ x))

def ContinuousKasparovCycle.pullbackCoefficients (c : ContinuousKasparovCycle α β) :
    ContinuousKasparovCycle δ β where
  toKasparovCycle := c.toKasparovCycle.pullback φ hφ hφG
  continuous_domain := inferInstance
  continuous_codomain := c.continuous_codomain
  continuous_module := c.continuous_module
  continuous_equivariance_defect x := c.continuous_equivariance_defect (φ x)

omit [CStarRing A] [CStarRing D] in
@[simp] theorem ContinuousKasparovCycle.pullbackCoefficients_representation
    (c : ContinuousKasparovCycle α β) (x : D) :
    (c.pullbackCoefficients φ hφ hφG).representation x=c.representation (φ x) := rfl

def KasparovFiberEvaluation.pullbackCoefficients
    {P : KasparovCycle α (sectionAction (J := I) β)} {c : KasparovCycle α β} {t : I}
    (e : KasparovFiberEvaluation P t c) :
    KasparovFiberEvaluation (P.pullback φ hφ hφG) t (c.pullback φ hφ hφG) where
  map := e.map
  dense := e.dense
  right := e.right
  inner := e.inner
  action := e.action
  grading := e.grading
  representation x := e.representation (φ x)
  operator := e.operator

def ContinuousKasparovHomotopy.pullbackCoefficients {c d : ContinuousKasparovCycle α β}
    (H : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (c.pullbackCoefficients φ hφ hφG) (d.pullbackCoefficients φ hφ hφG) where
  pathCycle := H.pathCycle.pullbackCoefficients φ hφ hφG
  start := H.start.pullbackCoefficients φ hφ hφG
  finish := H.finish.pullbackCoefficients φ hφ hφG

def ContinuousKasparovHomotopyClasses.pullbackCoefficients :
    ContinuousKasparovHomotopyClasses α β → ContinuousKasparovHomotopyClasses δ β :=
  Quotient.map (fun c => c.pullbackCoefficients φ hφ hφG) (fun c d h => by
    change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d)) c d at h
    change Relation.EqvGen (fun c d => Nonempty (ContinuousKasparovHomotopy c d))
      (c.pullbackCoefficients φ hφ hφG) (d.pullbackCoefficients φ hφ hφG)
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨h.some.pullbackCoefficients φ hφ hφG⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')

omit [CStarRing A] [CStarRing D] in
@[simp] theorem ContinuousKasparovHomotopyClasses.pullbackCoefficients_mk
    (c : ContinuousKasparovCycle α β) :
    ContinuousKasparovHomotopyClasses.pullbackCoefficients φ hφ hφG
      (Quotient.mk (continuousKasparovHomotopySetoid α β) c)=
        Quotient.mk (continuousKasparovHomotopySetoid δ β) (c.pullbackCoefficients φ hφ hφG) := rfl

omit [CStarRing D] in
@[simp] theorem ContinuousKasparovCycle.pullbackCoefficients_id (c : ContinuousKasparovCycle δ β) :
    c.pullbackCoefficients (NonUnitalStarAlgHom.id 𝕜 D) (fun _ => le_rfl) (fun _ _ => rfl)=c := by
  cases c
  rfl

omit [CStarRing A] [CStarRing D] [CStarRing V] in
theorem ContinuousKasparovCycle.pullbackCoefficients_comp (c : ContinuousKasparovCycle α β)
    (ψ : V →⋆ₙₐ[𝕜] D) (hψ : ∀ x, ‖ψ x‖ ≤ ‖x‖) (hψG : ∀ g x, ψ (ν g x)=δ g (ψ x)) :
    (c.pullbackCoefficients φ hφ hφG).pullbackCoefficients ψ hψ hψG =
      c.pullbackCoefficients (φ.comp ψ) (fun x => (hφ (ψ x)).trans (hψ x))
        (fun g x => (congrArg φ (hψG g x)).trans (hφG g (ψ x))) := by
  cases c
  rfl

omit [CStarRing D] in
@[simp] theorem ContinuousKasparovHomotopyClasses.pullbackCoefficients_id
    (c : ContinuousKasparovHomotopyClasses δ β) :
    ContinuousKasparovHomotopyClasses.pullbackCoefficients (NonUnitalStarAlgHom.id 𝕜 D)
      (fun _ => le_rfl) (fun _ _ => rfl) c=c := by
  induction c using Quotient.inductionOn with
  | _ c =>
    change Quotient.mk _ (c.pullbackCoefficients (NonUnitalStarAlgHom.id 𝕜 D)
      (fun _ => le_rfl) (fun _ _ => rfl)) = Quotient.mk _ c
    rw [ContinuousKasparovCycle.pullbackCoefficients_id]

omit [CStarRing A] [CStarRing D] [CStarRing V] in
theorem ContinuousKasparovHomotopyClasses.pullbackCoefficients_comp (c : ContinuousKasparovHomotopyClasses α β)
    (ψ : V →⋆ₙₐ[𝕜] D) (hψ : ∀ x, ‖ψ x‖ ≤ ‖x‖) (hψG : ∀ g x, ψ (ν g x)=δ g (ψ x)) :
    ContinuousKasparovHomotopyClasses.pullbackCoefficients ψ hψ hψG
      (ContinuousKasparovHomotopyClasses.pullbackCoefficients φ hφ hφG c)=
        ContinuousKasparovHomotopyClasses.pullbackCoefficients (φ.comp ψ)
          (fun x => (hφ (ψ x)).trans (hψ x))
          (fun g x => (congrArg φ (hψG g x)).trans (hφG g (ψ x))) c := by
  induction c using Quotient.inductionOn with
  | _ c =>
    change Quotient.mk _ ((c.pullbackCoefficients φ hφ hφG).pullbackCoefficients ψ hψ hψG) =
      Quotient.mk _ (c.pullbackCoefficients (φ.comp ψ)
        (fun x => (hφ (ψ x)).trans (hψ x))
        (fun g x => (congrArg φ (hψG g x)).trans (hφG g (ψ x))))
    rw [ContinuousKasparovCycle.pullbackCoefficients_comp]

end Bost.Analytic
