module

public import Bost.Amenable.HigsonKasparovProperAction
public import Definitions.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)
  (d : Frame P)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance moduleOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance moduleStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem continuous_translation_fixed (g : G) : Continuous (translation F hD d g) := by
  let T : (essentialModule F hD).V →ₗ[ℂ] (essentialModule F hD).V :=
    { toFun := translation F hD d g
      map_add' := translation_add F hD d g
      map_smul' := translation_smul F hD d g }
  refine AddMonoidHomClass.continuous_of_bound T 1 fun z => ?_
  rw [one_mul]
  refine le_of_tendsto' (tendsto_translation F hD d g z).norm fun N => ?_
  refine ((leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val.le_opNorm _).trans ?_
  exact (mul_le_mul_of_nonneg_right (norm_move_unit_le F hD d g N) (norm_nonneg _)).trans_eq
    (one_mul _)

omit [IsTopologicalGroup G] in
theorem continuous_leftValue_value (g : G) (m : (stinespring F hD).V) :
    Continuous fun a : A => (leftAdjointable F hD ⟨g, a⟩).val m := by
  have hc : Continuous (leftLinear F hD g) :=
    AddMonoidHomClass.continuous_of_bound (leftLinear F hD g) 1 fun a => by
      rw [one_mul]
      exact norm_leftAdjointable_le F hD ⟨g, a⟩
  exact ((ContinuousLinearMap.apply ℂ (stinespring F hD).V m).continuous.comp
    continuous_subtype_val).comp hc

def leftVector (h : CrossedElement P) (m : (stinespring F hD).V) : (essentialModule F hD).V :=
  mkE F hD ((leftAdjointable F hD h).val m) (leftAdjointable_mem F hD d h m)

omit [IsTopologicalGroup G] in
theorem translation_leftVector (g : G) (h : CrossedElement P) (m : (stinespring F hD).V) :
    translation F hD d g (leftVector F hD d h m) = leftVector F hD d (move g h) m := by
  have hrep (N : ℕ) : rep F hD (d.unit N) * leftAdjointable F hD h =
      leftAdjointable F hD ⟨h.group, d.unit N * h.value⟩ := by
    rw [rep_eq, leftAdjointable_mul]
    congr 1
    unfold CrossedElement.mul
    rw [P.obj.alg.action.one_apply, one_mul]
  have h1 : Tendsto (fun N => leftVector F hD d ⟨h.group, d.unit N * h.value⟩ m) atTop
      (𝓝 (leftVector F hD d h m)) :=
    tendsto_subtype_rng.mpr (((continuous_leftValue_value F hD h.group m).tendsto _).comp
      (d.tendsto_left h.value))
  have h2 := ((continuous_translation_fixed F hD d g).tendsto _).comp h1
  have h3 (N : ℕ) : translation F hD d g
        (leftVector F hD d ⟨h.group, d.unit N * h.value⟩ m) =
      leftVector F hD d (move g ⟨h.group, d.unit N * h.value⟩) m := by
    refine inclusionE_injective F hD ?_
    rw [translation_rep F hD d g (d.unit N) ((leftAdjointable F hD h).val m) _ (by
      change (leftAdjointable F hD ⟨h.group, d.unit N * h.value⟩).val m =
        (rep F hD (d.unit N) * leftAdjointable F hD h).val m
      rw [hrep])]
    change (leftAdjointable F hD (move g ⟨1, d.unit N⟩) * leftAdjointable F hD h).val m =
      (leftAdjointable F hD (move g ⟨h.group, d.unit N * h.value⟩)).val m
    rw [leftAdjointable_mul]
    have he : (move g ⟨1, d.unit N⟩).mul h = move g ⟨h.group, d.unit N * h.value⟩ := by
      unfold move CrossedElement.mul
      change (⟨g * 1 * h.group,
          P.obj.alg.action g (d.unit N) * P.obj.alg.action (g * 1) h.value⟩ : CrossedElement P) =
        ⟨g * h.group, P.obj.alg.action g (d.unit N * h.value)⟩
      rw [mul_one, action_mul_apply]
    rw [he]
  have h4 : Tendsto (fun N => leftVector F hD d (move g ⟨h.group, d.unit N * h.value⟩) m) atTop
      (𝓝 (leftVector F hD d (move g h) m)) :=
    tendsto_subtype_rng.mpr (((continuous_leftValue_value F hD (g * h.group) m).tendsto _).comp
      (((P.obj.alg.action.continuous g).tendsto _).comp (d.tendsto_left h.value)))
  exact tendsto_nhds_unique h2 (h4.congr fun N => (h3 N).symm)

omit [IsTopologicalGroup G] in
theorem rep_leftVector (a : A) (h : CrossedElement P) (m : (stinespring F hD).V) :
    repValue F hD a (leftVector F hD d h m) =
      leftVector F hD d ((⟨1, a⟩ : CrossedElement P).mul h) m := by
  refine inclusionE_injective F hD ?_
  change (rep F hD a * leftAdjointable F hD h).val m =
    (leftAdjointable F hD ((⟨1, a⟩ : CrossedElement P).mul h)).val m
  rw [rep_eq, leftAdjointable_mul]

omit [IsTopologicalGroup G] in
theorem span_leftVector {C : (essentialModule F hD).V → Prop} (hC : IsClosed {y | C y})
    (h0 : C 0) (hadd : ∀ x y, C x → C y → C (x + y))
    (hsmul : ∀ (r : ℂ) x, C x → C (r • x))
    (h : ∀ k m, C (leftVector F hD d k m)) (x : (essentialModule F hD).V) : C x :=
  essentialModule_induction F hD hC h0 hadd hsmul (fun a m => h ⟨1, a⟩ m) x

omit [IsTopologicalGroup G] in
theorem translation_translation (g g' : G) (x : (essentialModule F hD).V) :
    translation F hD d g (translation F hD d g' x) = translation F hD d (g * g') x := by
  refine span_leftVector F hD d (C := fun x =>
    translation F hD d g (translation F hD d g' x) = translation F hD d (g * g') x)
    ?_ ?_ ?_ ?_ (fun k m => ?_) x
  · exact isClosed_eq ((continuous_translation_fixed F hD d g).comp
      (continuous_translation_fixed F hD d g')) (continuous_translation_fixed F hD d (g * g'))
  · have h (g : G) : translation F hD d g 0 = 0 := by
      have h := translation_smul F hD d g 0 0
      rwa [zero_smul, zero_smul] at h
    rw [h, h, h]
  · intro x y hx hy
    simp only [translation_add, hx, hy]
  · intro r x hx
    simp only [translation_smul, hx]
  rw [translation_leftVector, translation_leftVector, translation_leftVector, move_move]

omit [IsTopologicalGroup G] in
theorem translation_one (x : (essentialModule F hD).V) : translation F hD d 1 x = x := by
  refine span_leftVector F hD d (C := fun x => translation F hD d 1 x = x) ?_ ?_ ?_ ?_
    (fun k m => ?_) x
  · exact isClosed_eq (continuous_translation_fixed F hD d 1) continuous_id
  · have h := translation_smul F hD d 1 0 0
    rwa [zero_smul, zero_smul] at h
  · intro x y hx hy
    rw [translation_add, hx, hy]
  · intro r x hx
    rw [translation_smul, hx]
  rw [translation_leftVector, move_one]

omit [IsTopologicalGroup G] in
theorem norm_translation (g : G) (x : (essentialModule F hD).V) :
    ‖translation F hD d g x‖ = ‖x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [← (essentialModule F hD).inner_norm, ← (essentialModule F hD).inner_norm,
    inner_translation]

def translationEquiv (g : G) : (essentialModule F hD).V ≃ₗᵢ[ℂ] (essentialModule F hD).V where
  toFun := translation F hD d g
  map_add' := translation_add F hD d g
  map_smul' := translation_smul F hD d g
  invFun := translation F hD d g⁻¹
  left_inv x := by rw [translation_translation, inv_mul_cancel, translation_one]
  right_inv x := by rw [translation_translation, mul_inv_cancel, translation_one]
  norm_map' := norm_translation F hD d g

omit [IsTopologicalGroup G] in
theorem translation_right (g : G) (b : B) (x : (essentialModule F hD).V) :
    translation F hD d g ((essentialModule F hD).right b x) =
      (essentialModule F hD).right b (translation F hD d g x) := by
  refine translation_eq_of_tendsto F hD d g _ _ ?_
  have h := (((stinespring F hD).right b).continuous.tendsto _).comp
    (tendsto_translation F hD d g x)
  refine h.congr fun N => ?_
  exact (adjointable_right (stinespring F hD) (leftAdjointable F hD (move g ⟨1, d.unit N⟩))
    b _).symm

def essentialEquivariant : EquivariantHilbertModule.{max u v} D.alg.action where
  hilbert := essentialModule F hD
  act := translationEquiv F hD d
  act_one := translation_one F hD d
  act_mul g h x := (translation_translation F hD d g h x).symm
  act_right g x b := by
    rw [hD]
    exact translation_right F hD d g b x
  act_inner g x y := by
    rw [hD]
    exact inner_translation F hD d g x y

end Bost.Amenable.HigsonKasparov.ProperExtension
