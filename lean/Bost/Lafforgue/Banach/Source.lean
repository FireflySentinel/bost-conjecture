module

public import Bost.Lafforgue.Banach.Cycle

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w w₁ w₂

variable {𝕜 : Type} [RCLike 𝕜] {G A B D : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
  [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [StarRing D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {δ : IsometricAction 𝕜 G D}
  {L : ContinuousLength G}

def comapSourceCLM (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) : D →L[𝕜] A :=
  LinearMap.mkContinuous { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ } 1
    fun x => by
      rw [one_mul]
      exact hφ x

@[simp] theorem comapSourceCLM_apply (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (x : D) :
    comapSourceCLM φ hφ x = φ x := rfl

def comapCovariance {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E) (φ : D →⋆ₙₐ[𝕜] A)
    (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    WeightedPairedCovariance δ β L E where
  group := P.group
  right :=
    { action := P.right.action
      representation := P.right.representation.comp φ.toNonUnitalAlgHom
      representation_bound := fun a => (P.right.representation_bound (φ a)).trans (hφ a)
      covariant := fun g a v => by
        change P.right.action.action g (P.right.representation (φ a) v) =
          P.right.representation (φ (δ g a)) (P.right.action.action g v)
        rw [hφG]
        exact P.right.covariant g (φ a) v }
  right_group := P.right_group
  left := P.left.comp (comapSourceCLM φ hφ)
  left_bound a := (P.left_bound (φ a)).trans (hφ a)
  left_mul a b ξ := by
    change P.left (φ (a * b)) ξ = P.left (φ b) (P.left (φ a) ξ)
    rw [map_mul]
    exact P.left_mul _ _ _
  left_covariance g a ξ := by
    change P.group.leftAction.action g (P.left (φ a) ξ) = P.left (φ (δ g a)) (P.group.leftAction.action g ξ)
    rw [hφG]
    exact P.left_covariance g (φ a) ξ
  module_operator a := P.module_operator (φ a)

theorem comapCovariance_sourceOperator {E : BanachPair 𝕜 B} (P : WeightedPairedCovariance α β L E)
    (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) (a : D) :
    (comapCovariance P φ hφ hφG).sourceOperator a = P.sourceOperator (φ a) := rfl

def BanachCycle.comapSource (x : BanachCycle.{w} α β L) (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x) = α g (φ x)) : BanachCycle.{w} δ β L where
  E := x.E
  cov := comapCovariance x.cov φ hφ hφG
  dense_left := x.dense_left
  dense_right := x.dense_right
  grading := x.grading
  grading_module := x.grading_module
  grading_sq := x.grading_sq
  grading_source a := x.grading_source (φ a)
  grading_translate := x.grading_translate
  op := x.op
  op_module := x.op_module
  op_odd := x.op_odd
  defects :=
    { commutator := fun a => x.defects.commutator (φ a)
      localizedConjugate := fun g a => x.defects.localizedConjugate g (φ a)
      continuous_localizedConjugate := fun a => x.defects.continuous_localizedConjugate (φ a) }
  square a := x.square (φ a)

def BanachCycle.Evaluation.comapSource {z : BanachCycle.{w} α (sectionAction (J := I) β) L} {t : I}
    {x : BanachCycle.{w} α β L} (e : z.Evaluation t x) (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    (z.comapSource φ hφ hφG).Evaluation t (x.comapSource φ hφ hφG) where
  left := e.left
  right := e.right
  left_surjective := e.left_surjective
  right_surjective := e.right_surjective
  left_ker := e.left_ker
  right_ker := e.right_ker
  left_coeff := e.left_coeff
  right_coeff := e.right_coeff
  pairing := e.pairing
  left_group := e.left_group
  right_group := e.right_group
  left_source a := e.left_source (φ a)
  right_source a := e.right_source (φ a)
  left_grading := e.left_grading
  right_grading := e.right_grading
  left_op := e.left_op
  right_op := e.right_op

def BanachHomotopy.comapSource {x y : BanachCycle.{w} α β L} (h : BanachHomotopy x y)
    (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    BanachHomotopy (x.comapSource φ hφ hφG) (y.comapSource φ hφ hφG) where
  path := h.path.comapSource φ hφ hφG
  start := h.start.comapSource φ hφ hφG
  finish := h.finish.comapSource φ hφ hφG

def BanachCycle.Iso.comapSource {x : BanachCycle.{w₁} α β L} {y : BanachCycle.{w₂} α β L}
    (h : x.Iso y) (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hφG : ∀ g x, φ (δ g x) = α g (φ x)) :
    (x.comapSource φ hφ hφG).Iso (y.comapSource φ hφ hφG) where
  left := h.left
  right := h.right
  left_coeff := h.left_coeff
  right_coeff := h.right_coeff
  pairing := h.pairing
  left_group := h.left_group
  right_group := h.right_group
  left_source a := h.left_source (φ a)
  right_source a := h.right_source (φ a)
  left_grading := h.left_grading
  right_grading := h.right_grading
  left_op := h.left_op
  right_op := h.right_op

def BanachKK.comapSource (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x) = α g (φ x)) : BanachKK.{w} α β L → BanachKK.{w} δ β L :=
  BanachKK.lift (fun x => (x.comapSource φ hφ hφG).toKK)
    (fun _ _ h => BanachCycle.toKK_eq_of_homotopy (h.comapSource φ hφ hφG))
    (fun _ _ h => BanachCycle.toKK_eq_of_iso (h.comapSource φ hφ hφG))

@[simp] theorem BanachKK.comapSource_toKK (φ : D →⋆ₙₐ[𝕜] A) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (hφG : ∀ g x, φ (δ g x) = α g (φ x)) (x : BanachCycle.{w} α β L) :
    BanachKK.comapSource φ hφ hφG x.toKK = (x.comapSource φ hφ hφG).toKK :=
  rfl

end Bost.Lafforgue
