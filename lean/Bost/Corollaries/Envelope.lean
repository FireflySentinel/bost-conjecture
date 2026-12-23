module

public import Mathlib

@[expose] public section

noncomputable section
open scoped ENNReal

namespace Bost.Corollaries

universe u

variable (𝕜 : Type) [RCLike 𝕜] (L : Type u) [NonUnitalNormedRing L] [StarRing L]
  [NormedSpace 𝕜 L]

structure Rep where
  H : Type u
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace 𝕜 H]
  [complete : CompleteSpace H]
  π : L →⋆ₙₐ[𝕜] (H →L[𝕜] H)
  le : ∀ a, ‖π a‖ ≤ ‖a‖

attribute [instance] Rep.normed Rep.inner Rep.complete

variable {𝕜 L} in
def Fiber (r : Rep 𝕜 L) : Type u := r.H →L[𝕜] r.H

section Fiber

variable {𝕜 L}
variable (r : Rep 𝕜 L)

instance : NormedRing (Fiber r) := inferInstanceAs (NormedRing (r.H →L[𝕜] r.H))
instance : NormedSpace 𝕜 (Fiber r) := inferInstanceAs (NormedSpace 𝕜 (r.H →L[𝕜] r.H))
instance : StarRing (Fiber r) := inferInstanceAs (StarRing (r.H →L[𝕜] r.H))
instance : NormedStarGroup (Fiber r) := inferInstanceAs (NormedStarGroup (r.H →L[𝕜] r.H))
instance : CStarRing (Fiber r) := inferInstanceAs (CStarRing (r.H →L[𝕜] r.H))
instance : StarModule 𝕜 (Fiber r) := inferInstanceAs (StarModule 𝕜 (r.H →L[𝕜] r.H))
instance : IsScalarTower 𝕜 (Fiber r) (Fiber r) :=
  inferInstanceAs (IsScalarTower 𝕜 (r.H →L[𝕜] r.H) (r.H →L[𝕜] r.H))
instance : SMulCommClass 𝕜 (Fiber r) (Fiber r) :=
  inferInstanceAs (SMulCommClass 𝕜 (r.H →L[𝕜] r.H) (r.H →L[𝕜] r.H))
instance : CompleteSpace (Fiber r) := inferInstanceAs (CompleteSpace (r.H →L[𝕜] r.H))

end Fiber

abbrev Product := lp (fun r : Rep 𝕜 L => Fiber r) ∞

def univ : L →⋆ₙₐ[𝕜] Product 𝕜 L where
  toFun a := ⟨fun r => (r.π a : Fiber r), memℓp_infty ⟨‖a‖, by rintro _ ⟨r, rfl⟩; exact r.le a⟩⟩
  map_smul' c a := lp.ext (funext fun r => map_smul r.π c a)
  map_zero' := lp.ext (funext fun r => map_zero r.π)
  map_add' a b := lp.ext (funext fun r => map_add r.π a b)
  map_mul' a b := lp.ext (funext fun r => map_mul r.π a b)
  map_star' a := lp.ext (funext fun r => map_star r.π a)

theorem univ_apply (a : L) (r : Rep 𝕜 L) : univ 𝕜 L a r = (r.π a : Fiber r) := rfl

theorem norm_univ_le (a : L) : ‖univ 𝕜 L a‖ ≤ ‖a‖ :=
  lp.norm_le_of_forall_le (norm_nonneg a) fun r => r.le a

def Envelope : NonUnitalStarSubalgebra 𝕜 (Product 𝕜 L) :=
  (univ 𝕜 L).range.topologicalClosure

theorem isClosed_envelope : IsClosed (Envelope 𝕜 L : Set (Product 𝕜 L)) :=
  NonUnitalStarSubalgebra.isClosed_topologicalClosure _

instance : CompleteSpace (Envelope 𝕜 L) := (isClosed_envelope 𝕜 L).completeSpace_coe

instance : CStarRing (Envelope 𝕜 L) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x : Product 𝕜 L)

def toEnvelope : L →⋆ₙₐ[𝕜] Envelope 𝕜 L :=
  (univ 𝕜 L).codRestrict _ fun a =>
    NonUnitalStarSubalgebra.le_topologicalClosure _ ((univ 𝕜 L).mem_range_self a)

theorem coe_toEnvelope (a : L) : (toEnvelope 𝕜 L a : Product 𝕜 L) = univ 𝕜 L a := rfl

theorem norm_toEnvelope_le (a : L) : ‖toEnvelope 𝕜 L a‖ ≤ ‖a‖ := norm_univ_le 𝕜 L a

theorem continuous_norm_bound_toEnvelope : Continuous (toEnvelope 𝕜 L) :=
  AddMonoidHomClass.continuous_of_bound (toEnvelope 𝕜 L) 1 fun a => by
    rw [one_mul]; exact norm_toEnvelope_le 𝕜 L a

theorem denseRange_toEnvelope : DenseRange (toEnvelope 𝕜 L) := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hx : (x : Product 𝕜 L) ∈ closure (Set.range (univ 𝕜 L)) :=
    (NonUnitalStarAlgHom.coe_range (univ 𝕜 L)) ▸ x.2
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (x : Product 𝕜 L) ∈ closure (Subtype.val '' Set.range (toEnvelope 𝕜 L))
  rwa [← Set.range_comp]

variable {𝕜 L} {L' : Type u} [NonUnitalNormedRing L'] [StarRing L'] [NormedSpace 𝕜 L']

def Rep.comap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (r : Rep 𝕜 L') : Rep 𝕜 L where
  H := r.H
  π := r.π.comp φ
  le a := (r.le (φ a)).trans (hφ a)

def productMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Product 𝕜 L →⋆ₙₐ[𝕜] Product 𝕜 L' where
  toFun x := ⟨fun r => x (r.comap φ hφ), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨r, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero x _⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem norm_productMap_le (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : Product 𝕜 L) :
    ‖productMap φ hφ x‖ ≤ ‖x‖ :=
  lp.norm_le_of_forall_le (norm_nonneg x) fun _ =>
    lp.norm_apply_le_norm ENNReal.top_ne_zero x _

theorem productMap_univ (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : L) :
    productMap φ hφ (univ 𝕜 L a) = univ 𝕜 L' (φ a) := rfl

theorem continuous_productMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Continuous (productMap φ hφ) :=
  AddMonoidHomClass.continuous_of_bound (productMap φ hφ) 1 fun x => by
    rw [one_mul]; exact norm_productMap_le φ hφ x

theorem productMap_mem (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : Envelope 𝕜 L) :
    productMap φ hφ x ∈ Envelope 𝕜 L' := by
  have hx : (x : Product 𝕜 L) ∈ closure (Set.range (univ 𝕜 L)) :=
    (NonUnitalStarAlgHom.coe_range (univ 𝕜 L)) ▸ x.2
  have h := map_mem_closure (continuous_productMap φ hφ) hx
    (t := Set.range (univ 𝕜 L')) (by rintro _ ⟨a, rfl⟩; exact ⟨φ a, rfl⟩)
  have e : (Envelope 𝕜 L' : Set (Product 𝕜 L')) = closure (Set.range (univ 𝕜 L')) := by
    change closure _ = _
    rw [NonUnitalStarAlgHom.coe_range]
  rw [← SetLike.mem_coe, e]
  exact h

def envelopeMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Envelope 𝕜 L →⋆ₙₐ[𝕜] Envelope 𝕜 L' :=
  ((productMap φ hφ).comp (NonUnitalStarSubalgebraClass.subtype (Envelope 𝕜 L))).codRestrict _
    (productMap_mem φ hφ)

theorem envelopeMap_toEnvelope (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : L) :
    envelopeMap φ hφ (toEnvelope 𝕜 L a) = toEnvelope 𝕜 L' (φ a) := rfl

theorem norm_envelopeMap_le (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : Envelope 𝕜 L) :
    ‖envelopeMap φ hφ x‖ ≤ ‖x‖ :=
  norm_productMap_le φ hφ x

theorem continuous_envelopeMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Continuous (envelopeMap φ hφ) :=
  AddMonoidHomClass.continuous_of_bound (envelopeMap φ hφ) 1 fun x => by
    rw [one_mul]; exact norm_envelopeMap_le φ hφ x

theorem envelopeMap_id (x : Envelope 𝕜 L) :
    envelopeMap (NonUnitalStarAlgHom.id 𝕜 L) (fun _ => le_rfl) x = x := rfl

theorem envelopeMap_comp {L'' : Type u} [NonUnitalNormedRing L''] [StarRing L'']
    [NormedSpace 𝕜 L''] (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (ψ : L' →⋆ₙₐ[𝕜] L'') (hψ : ∀ a, ‖ψ a‖ ≤ ‖a‖) (x : Envelope 𝕜 L) :
    envelopeMap (ψ.comp φ) (fun a => (hψ (φ a)).trans (hφ a)) x =
      envelopeMap ψ hψ (envelopeMap φ hφ x) := rfl

theorem continuous_envelopeMap_family {T : Type*} [TopologicalSpace T]
    (φ : T → (L →⋆ₙₐ[𝕜] L')) (hφ : ∀ t a, ‖φ t a‖ ≤ ‖a‖)
    (hc : ∀ a, Continuous fun t => φ t a) (x : Envelope 𝕜 L) :
    Continuous fun t => envelopeMap (φ t) (hφ t) x := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp
    ((denseRange_toEnvelope 𝕜 L) x) ε hε
  refine ⟨fun t => toEnvelope 𝕜 L' (φ t a),
    (continuous_norm_bound_toEnvelope (𝕜 := 𝕜) (L := L')).comp (hc a), fun t => hεu ?_⟩
  show dist (envelopeMap (φ t) (hφ t) x) (toEnvelope 𝕜 L' (φ t a)) < ε
  rw [← envelopeMap_toEnvelope (φ t) (hφ t), dist_eq_norm, ← map_sub]
  exact (norm_envelopeMap_le _ _ _).trans_lt (by rwa [← dist_eq_norm])

theorem continuous_envelopeMap_uncurry {T : Type*} [TopologicalSpace T]
    (φ : T → (L →⋆ₙₐ[𝕜] L')) (hφ : ∀ t a, ‖φ t a‖ ≤ ‖a‖)
    (hc : ∀ a, Continuous fun t => φ t a) :
    Continuous fun p : T × Envelope 𝕜 L => envelopeMap (φ p.1) (hφ p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have h₀ := (continuous_envelopeMap_family φ hφ hc x₀).continuousAt (x := t₀)
  rw [ContinuousAt, Metric.tendsto_nhds] at h₀
  have e₁ := (continuous_fst.tendsto (t₀, x₀)).eventually (h₀ (ε / 2) (half_pos hε))
  have e₂ := (continuous_snd.tendsto (t₀, x₀)).eventually
    (Metric.ball_mem_nhds x₀ (half_pos hε))
  filter_upwards [e₁, e₂] with p hp hq
  obtain ⟨t, x⟩ := p
  change dist x x₀ < ε / 2 at hq
  calc dist (envelopeMap (φ t) (hφ t) x) (envelopeMap (φ t₀) (hφ t₀) x₀)
      ≤ dist (envelopeMap (φ t) (hφ t) x) (envelopeMap (φ t) (hφ t) x₀) +
        dist (envelopeMap (φ t) (hφ t) x₀) (envelopeMap (φ t₀) (hφ t₀) x₀) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ hp
        rw [dist_eq_norm, ← map_sub]
        exact (norm_envelopeMap_le _ _ _).trans (le_of_lt (by rwa [← dist_eq_norm]))
    _ = ε := add_halves ε

section Wrapper

variable (𝕜 L)

def MaxCStar : Type (u + 1) := ↥(Envelope 𝕜 L)

set_option backward.isDefEq.respectTransparency false in
instance : NonUnitalNormedRing (MaxCStar 𝕜 L) :=
  inferInstanceAs (NonUnitalNormedRing (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : NormedSpace 𝕜 (MaxCStar 𝕜 L) := inferInstanceAs (NormedSpace 𝕜 (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : StarRing (MaxCStar 𝕜 L) := inferInstanceAs (StarRing (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : CStarRing (MaxCStar 𝕜 L) := inferInstanceAs (CStarRing (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : CompleteSpace (MaxCStar 𝕜 L) := inferInstanceAs (CompleteSpace (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : StarModule 𝕜 (MaxCStar 𝕜 L) := inferInstanceAs (StarModule 𝕜 (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : IsScalarTower 𝕜 (MaxCStar 𝕜 L) (MaxCStar 𝕜 L) :=
  inferInstanceAs (IsScalarTower 𝕜 (Envelope 𝕜 L) (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
instance : SMulCommClass 𝕜 (MaxCStar 𝕜 L) (MaxCStar 𝕜 L) :=
  inferInstanceAs (SMulCommClass 𝕜 (Envelope 𝕜 L) (Envelope 𝕜 L))

set_option backward.isDefEq.respectTransparency false in
def toMax : L →⋆ₙₐ[𝕜] MaxCStar 𝕜 L where
  toFun a := (toEnvelope 𝕜 L a : Envelope 𝕜 L)
  map_smul' c a := map_smul (toEnvelope 𝕜 L) c a
  map_zero' := map_zero (toEnvelope 𝕜 L)
  map_add' a b := map_add (toEnvelope 𝕜 L) a b
  map_mul' a b := map_mul (toEnvelope 𝕜 L) a b
  map_star' a := map_star (toEnvelope 𝕜 L) a

theorem norm_toMax_le (a : L) : ‖toMax 𝕜 L a‖ ≤ ‖a‖ := norm_toEnvelope_le 𝕜 L a

theorem continuous_toMax : Continuous (toMax 𝕜 L) :=
  continuous_norm_bound_toEnvelope 𝕜 L

theorem denseRange_toMax : DenseRange (toMax 𝕜 L) := denseRange_toEnvelope 𝕜 L

variable {𝕜 L} in
theorem norm_rep_le_toMax (r : Rep 𝕜 L) (a : L) : ‖r.π a‖ ≤ ‖toMax 𝕜 L a‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (univ 𝕜 L a) r

variable {𝕜 L} in
theorem norm_toMax_le_of {a : L} {c : ℝ} (hc : 0 ≤ c) (h : ∀ r : Rep 𝕜 L, ‖r.π a‖ ≤ c) :
    ‖toMax 𝕜 L a‖ ≤ c :=
  lp.norm_le_of_forall_le hc h

def toMaxₗ : L →ₗ[𝕜] MaxCStar 𝕜 L where
  toFun := toMax 𝕜 L
  map_add' := map_add _
  map_smul' := map_smul _

end Wrapper

set_option backward.isDefEq.respectTransparency false in
def maxMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) : MaxCStar 𝕜 L →⋆ₙₐ[𝕜] MaxCStar 𝕜 L' where
  toFun x := envelopeMap φ hφ (show Envelope 𝕜 L from x)
  map_smul' c x := map_smul (envelopeMap φ hφ) c (show Envelope 𝕜 L from x)
  map_zero' := map_zero (envelopeMap φ hφ)
  map_add' x y := map_add (envelopeMap φ hφ) (show Envelope 𝕜 L from x) y
  map_mul' x y := map_mul (envelopeMap φ hφ) (show Envelope 𝕜 L from x) y
  map_star' x := map_star (envelopeMap φ hφ) (show Envelope 𝕜 L from x)

theorem maxMap_toMax (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (a : L) :
    maxMap φ hφ (toMax 𝕜 L a) = toMax 𝕜 L' (φ a) := rfl

theorem norm_maxMap_le (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) (x : MaxCStar 𝕜 L) :
    ‖maxMap φ hφ x‖ ≤ ‖x‖ :=
  norm_envelopeMap_le φ hφ x

theorem continuous_maxMap (φ : L →⋆ₙₐ[𝕜] L') (hφ : ∀ a, ‖φ a‖ ≤ ‖a‖) :
    Continuous (maxMap φ hφ) :=
  continuous_envelopeMap φ hφ

theorem continuous_maxMap_uncurry {T : Type*} [TopologicalSpace T]
    (φ : T → (L →⋆ₙₐ[𝕜] L')) (hφ : ∀ t a, ‖φ t a‖ ≤ ‖a‖)
    (hc : ∀ a, Continuous fun t => φ t a) :
    Continuous fun p : T × MaxCStar 𝕜 L => maxMap (φ p.1) (hφ p.1) p.2 :=
  continuous_envelopeMap_uncurry φ hφ hc

end Bost.Corollaries
