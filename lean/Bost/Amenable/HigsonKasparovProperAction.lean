module

public import Bost.Amenable.HigsonKasparovProperCompact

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

local instance actionOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance actionStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def move (g : G) (h : CrossedElement P) : CrossedElement P :=
  ⟨g * h.group, P.obj.alg.action g h.value⟩

omit [IsTopologicalGroup G] in
theorem move_star_move (g : G) (h k : CrossedElement P) :
    (move g h).star.mul (move g k) = h.star.mul k := by
  obtain ⟨x, a⟩ := h
  obtain ⟨y, b⟩ := k
  unfold move CrossedElement.mul CrossedElement.star
  congr 1
  · change (g * x)⁻¹ * (g * y) = x⁻¹ * y
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · change P.obj.alg.action (g * x)⁻¹ (star (P.obj.alg.action g a)) *
        P.obj.alg.action (g * x)⁻¹ (P.obj.alg.action g b) =
      P.obj.alg.action x⁻¹ (star a) * P.obj.alg.action x⁻¹ b
    have h (z : A) : P.obj.alg.action (g * x)⁻¹ (P.obj.alg.action g z) =
        P.obj.alg.action x⁻¹ z := by
      rw [← P.obj.alg.action.mul_apply, mul_inv_rev, inv_mul_cancel_right]
    rw [← action_star_apply, h, h]

omit [IsTopologicalGroup G] in
theorem move_move (g g' : G) (h : CrossedElement P) : move g (move g' h) = move (g * g') h := by
  unfold move
  rw [P.obj.alg.action.mul_apply, mul_assoc]

omit [IsTopologicalGroup G] in
theorem move_one (h : CrossedElement P) : move 1 h = h := by
  unfold move
  rw [P.obj.alg.action.one_apply, one_mul]

def translatedValue (g : G) (a : A) : (essentialModule F hD).V :=
  mkE F hD ((leftAdjointable F hD ⟨g, P.obj.alg.action g a⟩).val 0) (by
    rw [map_zero]
    exact (essential F hD).zero_mem)

omit [IsTopologicalGroup G] in
theorem inner_move (g : G) (a b : A) (m n : (stinespring F hD).V) :
    (stinespring F hD).inner ((leftAdjointable F hD (move g ⟨1, a⟩)).val m)
        ((leftAdjointable F hD (move g ⟨1, b⟩)).val n) =
      (stinespring F hD).inner ((rep F hD a).val m) ((rep F hD b).val n) := by
  have h (x y : CrossedElement P) :
      (stinespring F hD).inner ((leftAdjointable F hD x).val m)
          ((leftAdjointable F hD y).val n) =
        (stinespring F hD).inner m ((leftAdjointable F hD (x.star.mul y)).val n) := by
    have h1 := (stinespring F hD).isAdjoint_star (leftAdjointable F hD x) m
      ((leftAdjointable F hD y).val n)
    rw [leftAdjointable_star] at h1
    rw [h1, ← leftAdjointable_mul]
    rfl
  rw [rep_eq, rep_eq, h, h, move_star_move]

omit [IsTopologicalGroup G] in
theorem move_unit (g : G) (N : ℕ) (a : A) :
    (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val ((rep F hD a).val 0) =
      (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val 0 := by
  rw [map_zero]

omit [IsTopologicalGroup G] in
theorem leftAdjointable_move_rep (g : G) (b a : A) :
    leftAdjointable F hD (move g ⟨1, b⟩) * rep F hD a =
      leftAdjointable F hD (move g ⟨1, b * a⟩) := by
  rw [rep_eq, leftAdjointable_mul]
  congr 1
  unfold move CrossedElement.mul
  change (⟨g * 1 * 1, P.obj.alg.action g b * P.obj.alg.action (g * 1) a⟩ : CrossedElement P) =
    ⟨g * 1, P.obj.alg.action g (b * a)⟩
  rw [mul_one, mul_one, action_mul_apply]

omit [IsTopologicalGroup G] in
theorem tendsto_move_rep (g : G) (a : A) (m : (stinespring F hD).V) :
    Tendsto (fun N => (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val ((rep F hD a).val m))
      atTop (𝓝 ((leftAdjointable F hD (move g ⟨1, a⟩)).val m)) := by
  have h1 : Tendsto (fun N => leftAdjointable F hD (move g ⟨1, d.unit N * a⟩)) atTop
      (𝓝 (leftAdjointable F hD (move g ⟨1, a⟩))) := by
    have hc : Continuous (leftLinear F hD (g * 1)) :=
      AddMonoidHomClass.continuous_of_bound (leftLinear F hD (g * 1)) 1 fun y => by
        rw [one_mul]
        exact norm_leftAdjointable_le F hD ⟨g * 1, y⟩
    exact (hc.tendsto _).comp (((P.obj.alg.action.continuous g).tendsto _).comp
      (d.tendsto_left a))
  have h2 := (((ContinuousLinearMap.apply ℂ (stinespring F hD).V m).continuous.comp
    continuous_subtype_val).tendsto _).comp h1
  refine h2.congr fun N => ?_
  change (leftAdjointable F hD (move g ⟨1, d.unit N * a⟩)).val m =
    (leftAdjointable F hD (move g ⟨1, d.unit N⟩) * rep F hD a).val m
  rw [leftAdjointable_move_rep]

omit [IsTopologicalGroup G] in
theorem norm_move_unit_le (g : G) (N : ℕ) :
    ‖leftAdjointable F hD (move g ⟨1, d.unit N⟩)‖ ≤ 1 :=
  (norm_leftAdjointable_le F hD _).trans
    ((P.obj.alg.action.norm_apply g _).le.trans (d.norm_unit_le N))

omit [IsTopologicalGroup G] in
theorem exists_translation (g : G) (x : (essentialModule F hD).V) :
    ∃ y : (essentialModule F hD).V, Tendsto (fun N =>
      (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val (inclusionE F hD x)) atTop
      (𝓝 (inclusionE F hD y)) := by
  have hex : ∃ z : (stinespring F hD).V, Tendsto (fun N =>
      (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val (inclusionE F hD x)) atTop (𝓝 z) := by
    have hc : IsClosed {y : (stinespring F hD).V |
        CauchySeq fun N => (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val y} := by
      refine isClosed_of_closure_subset fun y hy => ?_
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz (ε / 3) (by positivity)
      refine ⟨N, fun k hk l hl => ?_⟩
      have hb (n : ℕ) : dist ((leftAdjointable F hD (move g ⟨1, d.unit n⟩)).val y)
          ((leftAdjointable F hD (move g ⟨1, d.unit n⟩)).val z) ≤ dist y z := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        refine ((leftAdjointable F hD (move g ⟨1, d.unit n⟩)).val.le_opNorm _).trans ?_
        exact (mul_le_mul_of_nonneg_right (norm_move_unit_le F hD d g n)
          (norm_nonneg _)).trans_eq (one_mul _)
      have h := dist_triangle4 ((leftAdjointable F hD (move g ⟨1, d.unit k⟩)).val y)
        ((leftAdjointable F hD (move g ⟨1, d.unit k⟩)).val z)
        ((leftAdjointable F hD (move g ⟨1, d.unit l⟩)).val z)
        ((leftAdjointable F hD (move g ⟨1, d.unit l⟩)).val y)
      rw [dist_comm ((leftAdjointable F hD (move g ⟨1, d.unit l⟩)).val z)] at h
      linarith [hb k, hb l, hN k hk l hl]
    have h : CauchySeq fun N =>
        (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val (inclusionE F hD x) := by
      refine essential_induction F hD (C := fun y =>
        CauchySeq fun N => (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val y) hc ?_ ?_ ?_ ?_
        (inclusionE_mem F hD x)
      · simp only [map_zero]
        exact cauchySeq_const 0
      · intro y z hy hz
        simp only [map_add]
        exact hy.add hz
      · intro r y hy
        simp only [map_smul]
        exact (uniformContinuous_const_smul r).comp_cauchySeq hy
      · intro a m
        exact (tendsto_move_rep F hD d g a m).cauchySeq
    exact cauchySeq_tendsto_of_complete h
  obtain ⟨z, hz⟩ := hex
  have hzm : z ∈ essential F hD := (isClosed_essential F hD).mem_of_tendsto hz
    (Eventually.of_forall fun N => leftAdjointable_mem F hD d _ _)
  exact ⟨mkE F hD z hzm, hz⟩

def translation (g : G) (x : (essentialModule F hD).V) : (essentialModule F hD).V :=
  (exists_translation F hD d g x).choose

omit [IsTopologicalGroup G] in
theorem tendsto_translation (g : G) (x : (essentialModule F hD).V) :
    Tendsto (fun N => (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val (inclusionE F hD x))
      atTop (𝓝 (inclusionE F hD (translation F hD d g x))) :=
  (exists_translation F hD d g x).choose_spec

omit [IsTopologicalGroup G] in
theorem translation_eq_of_tendsto (g : G) (x y : (essentialModule F hD).V)
    (h : Tendsto (fun N => (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val
      (inclusionE F hD x)) atTop (𝓝 (inclusionE F hD y))) : translation F hD d g x = y :=
  inclusionE_injective F hD (tendsto_nhds_unique (tendsto_translation F hD d g x) h)

omit [IsTopologicalGroup G] in
theorem translation_rep (g : G) (a : A) (m : (stinespring F hD).V)
    (x : (essentialModule F hD).V) (hx : inclusionE F hD x = (rep F hD a).val m) :
    inclusionE F hD (translation F hD d g x) =
      (leftAdjointable F hD (move g ⟨1, a⟩)).val m := by
  refine tendsto_nhds_unique (tendsto_translation F hD d g x) ?_
  rw [hx]
  exact tendsto_move_rep F hD d g a m

omit [IsTopologicalGroup G] in
theorem translation_add (g : G) (x y : (essentialModule F hD).V) :
    translation F hD d g (x + y) = translation F hD d g x + translation F hD d g y := by
  refine translation_eq_of_tendsto F hD d g _ _ ?_
  refine ((tendsto_translation F hD d g x).add (tendsto_translation F hD d g y)).congr
    fun N => ?_
  exact (map_add (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val _ _).symm

omit [IsTopologicalGroup G] in
theorem translation_smul (g : G) (r : ℂ) (x : (essentialModule F hD).V) :
    translation F hD d g (r • x) = r • translation F hD d g x := by
  refine translation_eq_of_tendsto F hD d g _ _ ?_
  refine ((tendsto_translation F hD d g x).const_smul r).congr fun N => ?_
  exact (map_smul (leftAdjointable F hD (move g ⟨1, d.unit N⟩)).val r _).symm

omit [IsTopologicalGroup G] in
theorem essentialModule_induction {C : (essentialModule F hD).V → Prop}
    (hC : IsClosed {y | C y}) (h0 : C 0) (hadd : ∀ x y, C x → C y → C (x + y))
    (hsmul : ∀ (r : ℂ) x, C x → C (r • x)) (h : ∀ a m, C (mkE F hD ((rep F hD a).val m)
      (rep_mem F hD a m))) (x : (essentialModule F hD).V) : C x := by
  have hx : ∀ y ∈ essential F hD, ∀ hy : y ∈ essential F hD, C (mkE F hD y hy) := by
    intro y hy
    have hdense : closure (Submodule.span ℂ (range fun p : A × (stinespring F hD).V =>
        (rep F hD p.1).val p.2) : Set (stinespring F hD).V) =
          (essential F hD : Set (stinespring F hD).V) := rfl
    let S : Set (stinespring F hD).V := {y | ∃ hy : y ∈ essential F hD, C (mkE F hD y hy)}
    have hS : IsClosed S := by
      have h1 : IsClosed (Subtype.val '' {z : essential F hD | C (mkE F hD z.val z.property)}) :=
        (isClosed_essential F hD).isClosedEmbedding_subtypeVal.isClosedMap _ hC
      have h2 : S = Subtype.val '' {z : essential F hD | C (mkE F hD z.val z.property)} := by
        ext z
        exact ⟨fun ⟨hz, hc⟩ => ⟨⟨z, hz⟩, hc, rfl⟩, fun ⟨w, hw, he⟩ => he ▸ ⟨w.property, hw⟩⟩
      rw [h2]
      exact h1
    have h3 : y ∈ S := by
      refine essential_induction F hD (C := fun y => y ∈ S) hS ⟨(essential F hD).zero_mem, h0⟩
        ?_ ?_ ?_ hy
      · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨(essential F hD).add_mem hx hy, hadd _ _ hx' hy'⟩
      · rintro r x ⟨hx, hx'⟩
        exact ⟨(essential F hD).smul_mem r hx, hsmul r _ hx'⟩
      · exact fun a m => ⟨rep_mem F hD a m, h a m⟩
    intro _
    exact h3.2
  exact hx _ (inclusionE_mem F hD x) (inclusionE_mem F hD x)

omit [IsTopologicalGroup G] in
theorem inner_translation (g : G) (x y : (essentialModule F hD).V) :
    (essentialModule F hD).inner (translation F hD d g x) (translation F hD d g y) =
      (essentialModule F hD).inner x y := by
  have hc : Continuous fun z => translation F hD d g z := by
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
  have hzero : translation F hD d g 0 = 0 := by
    have h := translation_smul F hD d g 0 0
    rwa [zero_smul, zero_smul] at h
  have hgen (a b : A) (m n : (stinespring F hD).V) :
      (essentialModule F hD).inner
          (translation F hD d g (mkE F hD ((rep F hD a).val m) (rep_mem F hD a m)))
          (translation F hD d g (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n))) =
        (essentialModule F hD).inner (mkE F hD ((rep F hD a).val m) (rep_mem F hD a m))
          (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n)) := by
    rw [inner_essential, inner_essential, translation_rep F hD d g a m _ rfl,
      translation_rep F hD d g b n _ rfl, inner_move]
    rfl
  have hsl (z w : (essentialModule F hD).V) (r : ℂ) :
      (essentialModule F hD).inner (r • z) w = star r • (essentialModule F hD).inner z w :=
    (essentialModule F hD).inner_smul_left r z w
  have h1 (b : A) (n : (stinespring F hD).V) (x : (essentialModule F hD).V) :
      (essentialModule F hD).inner (translation F hD d g x)
          (translation F hD d g (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n))) =
        (essentialModule F hD).inner x (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n)) := by
    refine essentialModule_induction F hD (C := fun x =>
      (essentialModule F hD).inner (translation F hD d g x)
          (translation F hD d g (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n))) =
        (essentialModule F hD).inner x (mkE F hD ((rep F hD b).val n) (rep_mem F hD b n)))
      ?_ ?_ ?_ ?_ (fun a m => hgen a b m n) x
    · exact isClosed_eq (((essentialModule F hD).continuous_inner_left _).comp hc)
        ((essentialModule F hD).continuous_inner_left _)
    · rw [hzero, (essentialModule F hD).inner_zero_left, (essentialModule F hD).inner_zero_left]
    · intro x y hx hy
      rw [translation_add, (essentialModule F hD).inner_add_left,
        (essentialModule F hD).inner_add_left, hx, hy]
    · intro r x hx
      rw [translation_smul, hsl, hsl, hx]
  refine essentialModule_induction F hD (C := fun y =>
    (essentialModule F hD).inner (translation F hD d g x) (translation F hD d g y) =
      (essentialModule F hD).inner x y) ?_ ?_ ?_ ?_ (fun b n => h1 b n x) y
  · exact isClosed_eq (((essentialModule F hD).innerCLM _).continuous.comp hc)
      ((essentialModule F hD).innerCLM _).continuous
  · have h0 (z : (essentialModule F hD).V) : (essentialModule F hD).inner z 0 = 0 :=
      map_zero ((essentialModule F hD).innerLinear z)
    rw [hzero, h0, h0]
  · intro y z hy hz
    rw [translation_add, (essentialModule F hD).inner_add, (essentialModule F hD).inner_add,
      hy, hz]
  · intro r y hy
    rw [translation_smul, (essentialModule F hD).inner_smul, (essentialModule F hD).inner_smul,
      hy]

end Bost.Amenable.HigsonKasparov.ProperExtension
