module

public import Bost.Amenable.HigsonKasparovProperModuleAction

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

local instance conjugationOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance conjugationStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

omit [IsTopologicalGroup G] in
theorem translation_rep_value (g : G) (a : A) (y : (essentialModule F hD).V) :
    translation F hD d g (repValue F hD a y) =
      repValue F hD (P.obj.alg.action g a) (translation F hD d g y) := by
  refine span_leftVector F hD d (C := fun y => translation F hD d g (repValue F hD a y) =
    repValue F hD (P.obj.alg.action g a) (translation F hD d g y)) ?_ ?_ ?_ ?_ (fun k m => ?_) y
  · exact isClosed_eq ((continuous_translation_fixed F hD d g).comp (repValue F hD a).continuous)
      ((repValue F hD _).continuous.comp (continuous_translation_fixed F hD d g))
  · have h0 : translation F hD d g 0 = 0 := map_zero (translationEquiv F hD d g)
    rw [map_zero, h0, map_zero]
  · intro x y hx hy
    simp only [map_add, translation_add, hx, hy]
  · intro r x hx
    simp only [map_smul, translation_smul, hx]
  rw [rep_leftVector, translation_leftVector, translation_leftVector, rep_leftVector]
  congr 2
  unfold move CrossedElement.mul
  change (⟨g * (1 * k.group), P.obj.alg.action g (a * P.obj.alg.action 1 k.value)⟩ :
      CrossedElement P) =
    ⟨1 * (g * k.group),
      P.obj.alg.action g a * P.obj.alg.action 1 (P.obj.alg.action g k.value)⟩
  rw [one_mul, one_mul, P.obj.alg.action.one_apply, P.obj.alg.action.one_apply, action_mul_apply]

omit [IsTopologicalGroup G] in
theorem translation_compression (g : G) (N : ℕ) (x : (essentialModule F hD).V) :
    inclusionE F hD (translation F hD d g (mkE F hD
        ((compression F hD d 1 N).val (inclusionE F hD (translation F hD d g⁻¹ x)))
        (compression_mem F hD d 1 N _))) =
      (compression F hD d g N).val (inclusionE F hD x) := by
  have hz (n : ℕ) (y : (essentialModule F hD).V) :
      (star (frameLeft F hD d 1 n)).val (inclusionE F hD (translation F hD d g⁻¹ y)) =
        (star (frameLeft F hD d g n)).val (inclusionE F hD y) := by
    refine span_leftVector F hD d (C := fun y =>
      (star (frameLeft F hD d 1 n)).val (inclusionE F hD (translation F hD d g⁻¹ y)) =
        (star (frameLeft F hD d g n)).val (inclusionE F hD y)) ?_ ?_ ?_ ?_ (fun k m => ?_) y
    · have hc : Continuous (inclusionE F hD) := continuous_subtype_val
      exact isClosed_eq ((star (frameLeft F hD d 1 n)).val.continuous.comp
        (hc.comp (continuous_translation_fixed F hD d g⁻¹)))
        ((star (frameLeft F hD d g n)).val.continuous.comp hc)
    · have h0 : translation F hD d g⁻¹ 0 = 0 := map_zero (translationEquiv F hD d g⁻¹)
      rw [h0]
      change (star (frameLeft F hD d 1 n)).val 0 = (star (frameLeft F hD d g n)).val 0
      rw [map_zero, map_zero]
    · intro x y hx hy
      rw [translation_add]
      change (star (frameLeft F hD d 1 n)).val (_ + _) =
        (star (frameLeft F hD d g n)).val (_ + _)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
    · intro r x hx
      rw [translation_smul]
      change (star (frameLeft F hD d 1 n)).val (r • _) =
        (star (frameLeft F hD d g n)).val (r • _)
      rw [map_smul, map_smul]
      exact congrArg (r • ·) hx
    rw [translation_leftVector]
    change (star (frameLeft F hD d 1 n) * leftAdjointable F hD (move g⁻¹ k)).val m =
      (star (frameLeft F hD d g n) * leftAdjointable F hD k).val m
    rw [frameLeft_star, frameLeft_star, leftAdjointable_mul, leftAdjointable_mul]
    congr 3
    unfold move CrossedElement.mul
    change (⟨1⁻¹ * (g⁻¹ * k.group),
        d.vector n * P.obj.alg.action 1⁻¹ (P.obj.alg.action g⁻¹ k.value)⟩ : CrossedElement P) =
      ⟨g⁻¹ * k.group, d.vector n * P.obj.alg.action g⁻¹ k.value⟩
    rw [inv_one, one_mul, P.obj.alg.action.one_apply]
  have hsum (h : G) (y : (stinespring F hD).V) : (compression F hD d h N).val y =
      ∑ n ∈ Finset.range N, (frameLeft F hD d h n).val
        ((baseProjector F hD).val ((star (frameLeft F hD d h n)).val y)) := by
    have h1 : (compression F hD d h N).val = ∑ n ∈ Finset.range N,
        (frameLeft F hD d h n * baseProjector F hD * star (frameLeft F hD d h n)).val := by
      change ((stinespring F hD).adjointable.val) (compression F hD d h N) = _
      rw [compression, frameCompression, map_sum]
      rfl
    rw [h1, _root_.sum_apply]
    rfl
  have hterm (n : ℕ) (w : (stinespring F hD).V) :
      translation F hD d g (leftVector F hD d ⟨1, d.vector n⟩ w) =
        leftVector F hD d ⟨g, P.obj.alg.action g (d.vector n)⟩ w := by
    rw [translation_leftVector]
    congr 1
    unfold move
    change (⟨g * 1, _⟩ : CrossedElement P) = _
    rw [mul_one]
  have hf1 (n : ℕ) : frameLeft F hD d 1 n = leftAdjointable F hD ⟨1, d.vector n⟩ := by
    rw [frameLeft, P.obj.alg.action.one_apply]
  set y := inclusionE F hD (translation F hD d g⁻¹ x) with hy
  let w (n : ℕ) : (stinespring F hD).V :=
    (baseProjector F hD).val ((star (frameLeft F hD d 1 n)).val y)
  have h1 : mkE F hD ((compression F hD d 1 N).val y) (compression_mem F hD d 1 N _) =
      ∑ n ∈ Finset.range N, leftVector F hD d ⟨1, d.vector n⟩ (w n) := by
    refine inclusionE_injective F hD ?_
    have h2 : inclusionE F hD (∑ n ∈ Finset.range N,
          leftVector F hD d ⟨1, d.vector n⟩ (w n)) =
        ∑ n ∈ Finset.range N, inclusionE F hD (leftVector F hD d ⟨1, d.vector n⟩ (w n)) := by
      change (essential F hD).subtype (∑ n ∈ Finset.range N, _) = _
      exact map_sum (essential F hD).subtype _ _
    rw [h2]
    change (compression F hD d 1 N).val y = _
    rw [hsum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hf1]
    change _ = (leftAdjointable F hD ⟨1, d.vector n⟩).val (w n)
    simp only [w, hf1]
  have h3 : translation F hD d g (∑ n ∈ Finset.range N,
        leftVector F hD d ⟨1, d.vector n⟩ (w n)) =
      ∑ n ∈ Finset.range N, translation F hD d g (leftVector F hD d ⟨1, d.vector n⟩ (w n)) :=
    map_sum (translationEquiv F hD d g) _ _
  rw [h1, h3]
  simp only [hterm]
  have h4 : inclusionE F hD (∑ n ∈ Finset.range N,
        leftVector F hD d ⟨g, P.obj.alg.action g (d.vector n)⟩ (w n)) =
      ∑ n ∈ Finset.range N, inclusionE F hD
        (leftVector F hD d ⟨g, P.obj.alg.action g (d.vector n)⟩ (w n)) :=
    map_sum (essential F hD).subtype _ _
  rw [h4, hsum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change (frameLeft F hD d g n).val ((baseProjector F hD).val
      ((star (frameLeft F hD d 1 n)).val y)) = _
  rw [hy, hz]

omit [IsTopologicalGroup G] in
theorem translation_proper (g : G) (x : (essentialModule F hD).V) :
    translation F hD d g (properOperator F hD d 1 (translation F hD d g⁻¹ x)) =
      properOperator F hD d g x := by
  refine inclusionE_injective F hD ?_
  have h1 : Tendsto (fun N => mkE F hD
      ((compression F hD d 1 N).val (inclusionE F hD (translation F hD d g⁻¹ x)))
      (compression_mem F hD d 1 N _)) atTop
      (𝓝 (properOperator F hD d 1 (translation F hD d g⁻¹ x))) :=
    tendsto_subtype_rng.mpr (tendsto_properOperator F hD d 1 _)
  have h2 := ((continuous_translation_fixed F hD d g).tendsto _).comp h1
  have h3 := (show Continuous (inclusionE F hD) from continuous_subtype_val).tendsto _ |>.comp h2
  refine tendsto_nhds_unique h3 ((tendsto_properOperator F hD d g x).congr fun N => ?_)
  exact (translation_compression F hD d g N x).symm

end Bost.Amenable.HigsonKasparov.ProperExtension
