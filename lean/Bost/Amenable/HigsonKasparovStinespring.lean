module

public import Bost.Amenable.HigsonKasparovStinespringForm
public import Bost.Amenable.HigsonKasparovDamping
public import Bost.Analytic.KasparovCompactIdeal

@[expose] public section

noncomputable section
open Set Filter Topology UniformSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v w

section Extension

variable {Z : Type*} [NonUnitalCStarAlgebra Z] [PartialOrder Z] [StarOrderedRing Z]
  (Q : Bost.KK.External.PreHilbert.{w} Z) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W]

theorem exists_extension_embed (T : Q.X →ₗ[ℂ] W) (K : ℝ)
    (h : ∀ x, ‖T x‖ ≤ K * ‖Q.embed x‖) :
    ∃ S : Q.toModule.V →L[ℂ] W, ∀ x, S (Q.embed x) = T x := by
  have hr : Q.radical ≤ LinearMap.ker T := by
    intro x hx
    have h1 : ‖Q.embed x‖ ^ 2 = 0 := by
      rw [Q.norm_embed_sq, (Q.mem_radical x).mp hx, norm_zero]
    have h2 := h x
    rw [pow_eq_zero_iff two_ne_zero |>.mp h1, mul_zero] at h2
    exact norm_le_zero_iff.mp h2
  let T' : Q.Sep →ₗ[ℂ] W := Q.radical.liftQ T hr
  have hT (s : Q.Sep) : ‖T' s‖ ≤ K * ‖s‖ := by
    induction s using Submodule.Quotient.induction_on with | _ x =>
    have he : ‖Q.embed x‖ = ‖(Submodule.Quotient.mk x : Q.Sep)‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        ((Q.norm_embed_sq x).trans (Q.norm_mk_sep_sq x).symm)
    exact (h x).trans_eq (congrArg (K * ·) he)
  refine ⟨(T'.mkContinuous K hT).extend Q.inclusion, fun x => ?_⟩
  rw [Q.embed_apply]
  exact ContinuousLinearMap.extend_eq _ Q.dense_inclusion Q.isUniformInducing_inclusion _

end Extension

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "V" => E.hilbert.V
local notation "L" => E.hilbert.adjointable

local instance stinespringOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance stinespringStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

abbrev stinespring : HilbertModule.{0, u, max u v} ℂ D.alg.carrier :=
  (stinespringData F hD).toModule

local notation "M" => stinespring F hD

def state (p : V × Algebraic (E := E) P) : (stinespring F hD).V := (stinespringData F hD).embed p

omit [IsTopologicalGroup G] in
theorem state_inner (p q : V × Algebraic (E := E) P) :
    (M).inner (state F hD p) (state F hD q) = formPairing F hD p q :=
  (stinespringData F hD).inner_embed p q

omit [IsTopologicalGroup G] in
theorem state_right (b : B) (p : V × Algebraic (E := E) P) :
    (M).right b (state F hD p) =
      state F hD (E.hilbert.right b p.1,
        Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap p.2) :=
  (stinespringData F hD).right_embed b p

omit [IsTopologicalGroup G] in
theorem state_add (p q : V × Algebraic (E := E) P) :
    state F hD (p + q) = state F hD p + state F hD q :=
  map_add (stinespringData F hD).embed p q

omit [IsTopologicalGroup G] in
theorem state_smul (r : ℂ) (p : V × Algebraic (E := E) P) :
    state F hD (r • p) = r • state F hD p :=
  map_smul (stinespringData F hD).embed r p

omit [IsTopologicalGroup G] in
theorem state_norm_sq (p : V × Algebraic (E := E) P) :
    ‖state F hD p‖ ^ 2 = ‖formPairing F hD p p‖ :=
  (stinespringData F hD).norm_embed_sq p

omit [IsTopologicalGroup G] in
theorem state_ext {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {S T : (stinespring F hD).V →L[ℂ] W} (h : ∀ p, S (state F hD p) = T (state F hD p)) : S = T :=
  (stinespringData F hD).ext_embed h

omit [IsTopologicalGroup G] in
theorem state_closed {C : (stinespring F hD).V → Prop} (hC : IsClosed {m | C m})
    (h : ∀ p, C (state F hD p)) (m : (stinespring F hD).V) : C m :=
  isClosed_property (stinespringData F hD).denseRange_embed hC h m

omit [IsTopologicalGroup G] in
theorem exists_state_extension {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] (T : (V × Algebraic (E := E) P) →ₗ[ℂ] W) (K : ℝ)
    (h : ∀ p, ‖T p‖ ≤ K * ‖state F hD p‖) :
    ∃ S : (stinespring F hD).V →L[ℂ] W, ∀ p, S (state F hD p) = T p :=
  exists_extension_embed (stinespringData F hD) T K h

def inclusionLinear : V →ₗ[ℂ] (V × Algebraic (E := E) P) := LinearMap.inl ℂ _ _

def projectionLinear : (V × Algebraic (E := E) P) →ₗ[ℂ] V :=
  LinearMap.fst ℂ _ _ + (evaluation F hD).comp (LinearMap.snd ℂ _ _)

omit [IsTopologicalGroup G] in
theorem formPairing_inclusion (z : V) (q : V × Algebraic (E := E) P) :
    formPairing F hD (z, 0) q = E.hilbert.inner z (projectionLinear F hD q) := by
  have h : formPairing F hD (z, 0) q =
      E.hilbert.inner z (q.1 + evaluation F hD q.2) +
        E.hilbert.inner (evaluation F hD 0) q.1 + pairingFixed F hD 0 q.2 := rfl
  have h1 : pairingFixed F hD 0 q.2 = 0 := by
    rw [pairingFixed_apply]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_empty
  have h2 : E.hilbert.inner (0 : V) q.1 = 0 := by
    rw [← E.hilbert.inner_star, show E.hilbert.inner q.1 (0 : V) = 0 from
      map_zero (E.hilbert.innerLinear q.1), star_zero]
  rw [h, h1, map_zero, h2, add_zero, add_zero]
  rfl

omit [IsTopologicalGroup G] in
theorem norm_state_inclusion (z : V) : ‖state F hD (z, 0)‖ = ‖z‖ := by
  have h : ‖state F hD (z, 0)‖ ^ 2 = ‖z‖ ^ 2 := by
    have h1 : projectionLinear (P := P) F hD (z, 0) = z := by
      change z + evaluation F hD 0 = z
      rw [map_zero, add_zero]
    rw [state_norm_sq, formPairing_inclusion, h1, E.hilbert.inner_norm]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [IsTopologicalGroup G] in
theorem norm_projection_le (q : V × Algebraic (E := E) P) :
    ‖projectionLinear F hD q‖ ≤ ‖state F hD q‖ := by
  have h1 : IsHSq (formPairing F hD q q -
      E.hilbert.inner (projectionLinear F hD q) (projectionLinear F hD q)) := by
    rw [formPairing_self]
    have h2 : projectionLinear F hD q = q.1 + evaluation F hD q.2 := rfl
    rw [h2, add_sub_cancel_left]
    exact pairingFixed_schwarz F hD q.2
  have h3 := IsHSq.norm_le (E.hilbert.inner_positive _) h1
  rw [E.hilbert.inner_norm, ← state_norm_sq] at h3
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h3

def baseIsometry : V →L[ℂ] (stinespring F hD).V :=
  LinearMap.mkContinuous ((stinespringData F hD).embed.comp (inclusionLinear (P := P))) 1
    fun z => ((norm_state_inclusion F hD z).trans (one_mul _).symm).le

omit [IsTopologicalGroup G] in
theorem baseIsometry_apply (z : V) : baseIsometry F hD z = state F hD (z, 0) := rfl

omit [IsTopologicalGroup G] in
theorem exists_baseProjection : ∃ S : (stinespring F hD).V →L[ℂ] V,
    ∀ p, S (state F hD p) = projectionLinear F hD p :=
  exists_state_extension F hD (projectionLinear F hD) 1 fun p => by
    rw [one_mul]
    exact norm_projection_le F hD p

def baseProjection : (stinespring F hD).V →L[ℂ] V := (exists_baseProjection F hD).choose

omit [IsTopologicalGroup G] in
theorem baseProjection_state (p : V × Algebraic (E := E) P) :
    baseProjection F hD (state F hD p) = projectionLinear F hD p :=
  (exists_baseProjection F hD).choose_spec p

omit [IsTopologicalGroup G] in
theorem base_adjoint (z : V) (m : (stinespring F hD).V) :
    (M).inner (baseIsometry F hD z) m = E.hilbert.inner z (baseProjection F hD m) := by
  refine state_closed F hD (C := fun m => (M).inner (baseIsometry F hD z) m =
    E.hilbert.inner z (baseProjection F hD m)) ?_ (fun p => ?_) m
  · exact isClosed_eq ((M).innerCLM _).continuous
      ((E.hilbert.innerCLM z).continuous.comp (baseProjection F hD).continuous)
  change (M).inner (state F hD (z, 0)) (state F hD p) = _
  rw [state_inner, formPairing_inclusion, baseProjection_state]

omit [IsTopologicalGroup G] in
theorem base_adjoint' (z : V) (m : (stinespring F hD).V) :
    (M).inner m (baseIsometry F hD z) = E.hilbert.inner (baseProjection F hD m) z := by
  rw [← (M).inner_star, base_adjoint, E.hilbert.inner_star]

omit [IsTopologicalGroup G] in
theorem baseProjection_base (z : V) : baseProjection F hD (baseIsometry F hD z) = z := by
  rw [baseIsometry_apply, baseProjection_state]
  change z + evaluation F hD 0 = z
  rw [map_zero, add_zero]

omit [IsTopologicalGroup G] in
theorem baseIsometry_right (b : B) (z : V) :
    baseIsometry F hD (E.hilbert.right b z) = (M).right b (baseIsometry F hD z) := by
  rw [baseIsometry_apply, baseIsometry_apply, state_right]
  change state F hD (E.hilbert.right b z, 0) =
    state F hD (E.hilbert.right b z,
      Finsupp.mapRange.linearMap (E.hilbert.right b).toLinearMap 0)
  rw [map_zero]

def leftMap (h : CrossedElement P) :
    (V × Algebraic (E := E) P) →ₗ[ℂ] (V × Algebraic (E := E) P) :=
  (LinearMap.inr ℂ _ _).comp
    ((Finsupp.lsingle h).comp (LinearMap.fst ℂ _ _) +
      (Finsupp.lmapDomain V ℂ h.mul).comp (LinearMap.snd ℂ _ _))

omit [IsTopologicalGroup G] in
theorem leftMap_apply (h : CrossedElement P) (p : V × Algebraic (E := E) P) :
    leftMap h p = (0, Finsupp.single h p.1 + Finsupp.mapDomain h.mul p.2) := rfl

omit [IsTopologicalGroup G] in
theorem leftMap_leftMap (h k : CrossedElement P) (p : V × Algebraic (E := E) P) :
    leftMap h (leftMap k p) = leftMap (h.mul k) p := by
  rw [leftMap_apply, leftMap_apply, leftMap_apply]
  refine Prod.ext rfl ?_
  change Finsupp.single h 0 + Finsupp.mapDomain h.mul
      (Finsupp.single k p.1 + Finsupp.mapDomain k.mul p.2) =
    Finsupp.single (h.mul k) p.1 + Finsupp.mapDomain (h.mul k).mul p.2
  have he : h.mul ∘ k.mul = (h.mul k).mul :=
    funext fun l => (CrossedElement.mul_assoc h k l).symm
  rw [Finsupp.single_zero, zero_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
    ← Finsupp.mapDomain_comp, he]

omit [IsTopologicalGroup G] in
theorem inner_zero_left_module (x : V) : E.hilbert.inner 0 x = 0 := by
  rw [← E.hilbert.inner_star, show E.hilbert.inner x (0 : V) = 0 from
    map_zero (E.hilbert.innerLinear x), star_zero]

omit [IsTopologicalGroup G] in
theorem formPairing_zero_left (f : Algebraic (E := E) P) (q : V × Algebraic (E := E) P) :
    formPairing F hD (0, f) q =
      E.hilbert.inner (evaluation F hD f) q.1 + pairingFixed F hD f q.2 := by
  have h : formPairing F hD (0, f) q =
      E.hilbert.inner (0 : V) (q.1 + evaluation F hD q.2) +
        E.hilbert.inner (evaluation F hD f) q.1 + pairingFixed F hD f q.2 := rfl
  rw [h, inner_zero_left_module, zero_add]

omit [IsTopologicalGroup G] in
theorem formPairing_zero_right (p : V × Algebraic (E := E) P) (f : Algebraic (E := E) P) :
    formPairing F hD p (0, f) =
      E.hilbert.inner p.1 (evaluation F hD f) + pairingFixed F hD p.2 f := by
  have h : formPairing F hD p (0, f) =
      E.hilbert.inner p.1 (0 + evaluation F hD f) +
        E.hilbert.inner (evaluation F hD p.2) (0 : V) + pairingFixed F hD p.2 f := rfl
  rw [h, zero_add, show E.hilbert.inner (evaluation F hD p.2) (0 : V) = 0 from
    map_zero (E.hilbert.innerLinear _), add_zero]

omit [IsTopologicalGroup G] in
theorem pairingFixed_add_left (f g h : Algebraic (E := E) P) :
    pairingFixed F hD (f + g) h = pairingFixed F hD f h + pairingFixed F hD g h := by
  rw [← pairingFixed_star F hD h, map_add, star_add, pairingFixed_star, pairingFixed_star]

omit [IsTopologicalGroup G] in
theorem pairingFixed_single_left (h : CrossedElement P) (x : V) (f : Algebraic (E := E) P) :
    pairingFixed F hD (Finsupp.single h x) f =
      E.hilbert.inner x (evaluation F hD (Finsupp.mapDomain h.star.mul f)) := by
  have h1 : evaluation F hD (Finsupp.mapDomain h.star.mul f) =
      f.sum fun k y => (crossedValue F hD (h.star.mul k)).val y := by
    rw [evaluation, Finsupp.lsum_apply,
      Finsupp.sum_mapDomain_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
    rfl
  rw [pairingFixed_apply, h1]
  have h2 : E.hilbert.inner x (f.sum fun k y => (crossedValue F hD (h.star.mul k)).val y) =
      f.sum fun k y => E.hilbert.inner x ((crossedValue F hD (h.star.mul k)).val y) :=
    map_sum (E.hilbert.innerLinear x) _ _
  rw [h2]
  refine Finsupp.sum_congr fun k _ => ?_
  rw [Finsupp.sum_single_index]
  exact inner_zero_left_module _

omit [IsTopologicalGroup G] in
theorem pairingFixed_single_right (f : Algebraic (E := E) P) (h : CrossedElement P) (x : V) :
    pairingFixed F hD f (Finsupp.single h x) =
      E.hilbert.inner (evaluation F hD (Finsupp.mapDomain h.star.mul f)) x := by
  rw [← pairingFixed_star, pairingFixed_single_left, E.hilbert.inner_star]

omit [IsTopologicalGroup G] in
theorem pairingFixed_map (h : CrossedElement P) (f f' : Algebraic (E := E) P) :
    pairingFixed F hD (Finsupp.mapDomain h.mul f) f' =
      pairingFixed F hD f (Finsupp.mapDomain h.star.mul f') := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, ← pairingFixed_star, ← pairingFixed_star F hD
      (Finsupp.mapDomain h.star.mul f'), map_zero, map_zero]
  | add f g hf hg =>
    rw [Finsupp.mapDomain_add, pairingFixed_add_left, pairingFixed_add_left, hf, hg]
  | single k x =>
    have he : (h.mul k).star.mul = k.star.mul ∘ h.star.mul := by
      funext l
      rw [CrossedElement.star_mul, CrossedElement.mul_assoc]
      rfl
    rw [Finsupp.mapDomain_single, pairingFixed_single_left, pairingFixed_single_left,
      ← Finsupp.mapDomain_comp, he]

omit [IsTopologicalGroup G] in
theorem evaluation_left_inner (h : CrossedElement P) (p : V × Algebraic (E := E) P) (z : V) :
    E.hilbert.inner (evaluation F hD (Finsupp.single h p.1 + Finsupp.mapDomain h.mul p.2)) z =
      E.hilbert.inner p.1 ((crossedValue F hD h.star).val z) +
        pairingFixed F hD p.2 (Finsupp.single h.star z) := by
  have h1 : E.hilbert.inner (evaluation F hD (Finsupp.mapDomain h.mul p.2)) z =
      pairingFixed F hD p.2 (Finsupp.single h.star z) := by
    rw [pairingFixed_single_right, CrossedElement.star_star]
  rw [map_add, E.hilbert.inner_add_left, evaluation_single, crossedValue_adjoint, h1]

omit [IsTopologicalGroup G] in
theorem formPairing_leftMap (h : CrossedElement P) (p q : V × Algebraic (E := E) P) :
    formPairing F hD (leftMap h p) q = formPairing F hD p (leftMap h.star q) := by
  have h1 : pairingFixed F hD (Finsupp.single h p.1 + Finsupp.mapDomain h.mul p.2) q.2 =
      E.hilbert.inner p.1 (evaluation F hD (Finsupp.mapDomain h.star.mul q.2)) +
        pairingFixed F hD p.2 (Finsupp.mapDomain h.star.mul q.2) := by
    rw [pairingFixed_add_left, pairingFixed_single_left, pairingFixed_map]
  have h2 : E.hilbert.inner p.1
        (evaluation F hD (Finsupp.single h.star q.1 + Finsupp.mapDomain h.star.mul q.2)) =
      E.hilbert.inner p.1 ((crossedValue F hD h.star).val q.1) +
        E.hilbert.inner p.1 (evaluation F hD (Finsupp.mapDomain h.star.mul q.2)) := by
    rw [map_add, evaluation_single]
    exact E.hilbert.inner_add _ _ _
  have h3 : pairingFixed F hD p.2
        (Finsupp.single h.star q.1 + Finsupp.mapDomain h.star.mul q.2) =
      pairingFixed F hD p.2 (Finsupp.single h.star q.1) +
        pairingFixed F hD p.2 (Finsupp.mapDomain h.star.mul q.2) := map_add _ _ _
  rw [leftMap_apply, leftMap_apply, formPairing_zero_left, formPairing_zero_right,
    evaluation_left_inner, h1, h2, h3]
  abel

end Bost.Amenable.HigsonKasparov.ProperExtension
