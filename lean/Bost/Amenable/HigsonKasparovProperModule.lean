module

public import Bost.Amenable.HigsonKasparovProjectionCompact
public import Bost.Amenable.HigsonKasparovFrameSum
public import Bost.Amenable.HigsonKasparovRestriction

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}
  (F : CrossedLift P E) (hD : ∀ (g : G) (b : D.alg.carrier), D.alg.action g b = b)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "M" => stinespring F hD

local instance properOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance properStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _
local instance properAdjointableOrder : PartialOrder (stinespring F hD).adjointable :=
  CStarAlgebra.spectralOrder _
local instance properAdjointableStarOrder : StarOrderedRing (stinespring F hD).adjointable :=
  CStarAlgebra.spectralOrderedRing _

structure Frame (P : ProperSupportedObject.{u,v} G) where
  vector : ℕ → P.obj.alg.carrier
  selfAdjoint (n : ℕ) : star (vector n) = vector n
  norm_le (s : Finset ℕ) : ‖∑ n ∈ s, vector n * vector n‖ ≤ 1
  tendsto (a : P.obj.alg.carrier) :
    Tendsto (fun N => (∑ n ∈ Finset.range N, vector n * vector n) * a) atTop (𝓝 a)

variable (d : Frame P)

def Frame.unit (N : ℕ) : A := ∑ n ∈ Finset.range N, d.vector n * d.vector n

omit [IsTopologicalGroup G] in
theorem Frame.unit_star (N : ℕ) : star (d.unit N) = d.unit N := by
  simp only [Frame.unit, star_sum, star_mul, d.selfAdjoint]

omit [IsTopologicalGroup G] in
theorem Frame.norm_unit_le (N : ℕ) : ‖d.unit N‖ ≤ 1 := d.norm_le _

omit [IsTopologicalGroup G] in
theorem Frame.tendsto_left (a : A) : Tendsto (fun N => d.unit N * a) atTop (𝓝 a) :=
  d.tendsto a

omit [IsTopologicalGroup G] in
theorem Frame.tendsto_right (a : A) : Tendsto (fun N => a * d.unit N) atTop (𝓝 a) := by
  have h := (d.tendsto_left (star a)).star
  simpa only [star_mul, star_star, d.unit_star] using h

omit [IsTopologicalGroup G] in
theorem Frame.tendsto_translate_right (g : G) (a : A) :
    Tendsto (fun N => a * P.obj.alg.action g (d.unit N)) atTop (𝓝 a) := by
  have h := ((P.obj.alg.action.continuous g).tendsto _).comp
    (d.tendsto_right (P.obj.alg.action g⁻¹ a))
  have he : P.obj.alg.action g (P.obj.alg.action g⁻¹ a) = a := by
    rw [← P.obj.alg.action.mul_apply, mul_inv_cancel, P.obj.alg.action.one_apply]
  rw [he] at h
  refine h.congr fun N => ?_
  change P.obj.alg.action g (P.obj.alg.action g⁻¹ a * d.unit N) = _
  rw [action_mul_apply, he]

omit [IsTopologicalGroup G] in
theorem Frame.tendsto_translate_left (g : G) (a : A) :
    Tendsto (fun N => P.obj.alg.action g (d.unit N) * a) atTop (𝓝 a) := by
  have h := (d.tendsto_translate_right g (star a)).star
  simpa only [star_mul, star_star, ← action_star_apply, d.unit_star] using h

def rep : A →⋆ₙₐ[ℂ] (stinespring F hD).adjointable := leftHom F hD

omit [IsTopologicalGroup G] in
theorem rep_eq (a : A) : rep F hD a = leftAdjointable F hD ⟨1, a⟩ := rfl

omit [IsTopologicalGroup G] in
theorem norm_rep_le (a : A) : ‖rep F hD a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le (rep F hD) a

omit [IsTopologicalGroup G] in
theorem continuous_rep : Continuous (rep F hD) :=
  AddMonoidHomClass.continuous_of_bound (rep F hD) 1 fun a => by
    rw [one_mul]
    exact norm_rep_le F hD a

omit [IsTopologicalGroup G] in
theorem norm_leftAdjointable_le (h : CrossedElement P) :
    ‖leftAdjointable F hD h‖ ≤ ‖h.value‖ := by
  change ‖leftValue F hD h‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun m => ?_
  refine state_closed F hD (C := fun m => ‖leftValue F hD h m‖ ≤ ‖h.value‖ * ‖m‖) ?_
    (fun p => ?_) m
  · exact isClosed_le (leftValue F hD h).continuous.norm (continuous_const.mul continuous_norm)
  rw [leftValue_state]
  exact norm_state_left F hD h p

def frameLeft (g : G) (n : ℕ) : (stinespring F hD).adjointable :=
  leftAdjointable F hD ⟨g, P.obj.alg.action g (d.vector n)⟩

omit [IsTopologicalGroup G] in
theorem frameLeft_star (g : G) (n : ℕ) :
    star (frameLeft F hD d g n) = leftAdjointable F hD ⟨g⁻¹, d.vector n⟩ := by
  rw [frameLeft, leftAdjointable_star]
  congr 1
  unfold CrossedElement.star
  change (⟨g⁻¹, P.obj.alg.action g⁻¹ (star (P.obj.alg.action g (d.vector n)))⟩ :
    CrossedElement P) = _
  rw [← action_star_apply, d.selfAdjoint, ← P.obj.alg.action.mul_apply, inv_mul_cancel,
    P.obj.alg.action.one_apply]

omit [IsTopologicalGroup G] in
theorem frameLeft_mul_star (g : G) (n : ℕ) :
    frameLeft F hD d g n * star (frameLeft F hD d g n) =
      rep F hD (P.obj.alg.action g (d.vector n * d.vector n)) := by
  rw [frameLeft_star, frameLeft, leftAdjointable_mul, rep_eq]
  congr 1
  unfold CrossedElement.mul
  rw [mul_inv_cancel, action_mul_apply]

omit [IsTopologicalGroup G] in
theorem frameUnit_eq (g : G) (N : ℕ) :
    frameUnit (frameLeft F hD d g) N = rep F hD (P.obj.alg.action g (d.unit N)) := by
  simp only [frameUnit, frameLeft_mul_star, Frame.unit, map_sum]

omit [IsTopologicalGroup G] in
theorem rowFrame (g : G) : RowFrame (frameLeft F hD d g) := by
  refine ⟨fun s => ?_⟩
  have h : ∑ n ∈ s, frameLeft F hD d g n * star (frameLeft F hD d g n) =
      rep F hD (P.obj.alg.action g (∑ n ∈ s, d.vector n * d.vector n)) := by
    simp only [frameLeft_mul_star, map_sum]
  have h0 : 0 ≤ ∑ n ∈ s, frameLeft F hD d g n * star (frameLeft F hD d g n) :=
    Finset.sum_nonneg fun n _ => mul_star_self_nonneg _
  refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ h0).mp ?_
  rw [h]
  refine (norm_rep_le F hD _).trans ?_
  rw [P.obj.alg.action.norm_apply]
  exact d.norm_le s

omit [IsTopologicalGroup G] in
theorem tendsto_rep_frameUnit (g : G) (a : A) :
    Tendsto (fun N => rep F hD a * frameUnit (frameLeft F hD d g) N) atTop
      (𝓝 (rep F hD a)) := by
  have h := ((continuous_rep F hD).tendsto _).comp (d.tendsto_translate_right g a)
  refine h.congr fun N => ?_
  rw [frameUnit_eq]
  exact map_mul (rep F hD) _ _

omit [IsTopologicalGroup G] in
theorem tendsto_frameUnit_rep (g : G) (a : A) :
    Tendsto (fun N => frameUnit (frameLeft F hD d g) N * rep F hD a) atTop
      (𝓝 (rep F hD a)) := by
  have h := ((continuous_rep F hD).tendsto _).comp (d.tendsto_translate_left g a)
  refine h.congr fun N => ?_
  rw [frameUnit_eq]
  exact map_mul (rep F hD) _ _

def compression (g : G) (N : ℕ) : (stinespring F hD).adjointable :=
  frameCompression (frameLeft F hD d g) (baseProjector F hD) N

def leftSeries (g : G) (a : A) : (stinespring F hD).adjointable :=
  ∑' n, leftTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a) n

def rightSeries (g : G) (a : A) : (stinespring F hD).adjointable :=
  ∑' n, rightTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a) n

omit [IsTopologicalGroup G] in
theorem summable_left (g : G) (a : A) : Summable
    (leftTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a)) :=
  summable_leftTerm (rowFrame F hD d g) _ (baseProjector_star F hD) (baseProjector_mul F hD) _
    (tendsto_rep_frameUnit F hD d g a)

omit [IsTopologicalGroup G] in
theorem summable_right (g : G) (a : A) : Summable
    (rightTerm (frameLeft F hD d g) (baseProjector F hD) (rep F hD a)) :=
  summable_rightTerm (rowFrame F hD d g) _ (baseProjector_star F hD) (baseProjector_mul F hD) _
    (tendsto_frameUnit_rep F hD d g a)

omit [IsTopologicalGroup G] in
theorem tendsto_rep_compression (g : G) (a : A) :
    Tendsto (fun N => rep F hD a * compression F hD d g N) atTop
      (𝓝 (rep F hD a * baseProjector F hD + leftSeries F hD d g a)) :=
  tendsto_mul_frameCompression (baseProjector F hD) _
    (tendsto_rep_frameUnit F hD d g a) (summable_left F hD d g a)

omit [IsTopologicalGroup G] in
theorem tendsto_compression_rep (g : G) (a : A) :
    Tendsto (fun N => compression F hD d g N * rep F hD a) atTop
      (𝓝 (rep F hD a * baseProjector F hD + rightSeries F hD d g a)) :=
  tendsto_frameCompression_mul (baseProjector F hD) _
    (tendsto_frameUnit_rep F hD d g a) (summable_right F hD d g a)

omit [IsTopologicalGroup G] in
theorem norm_compression_le (g : G) (N : ℕ) : ‖compression F hD d g N‖ ≤ 1 :=
  norm_frameCompression_le (rowFrame F hD d g) _ (baseProjector_star F hD)
    (baseProjector_mul F hD) N

omit [IsTopologicalGroup G] in
theorem compression_star (g : G) (N : ℕ) :
    star (compression F hD d g N) = compression F hD d g N :=
  frameCompression_star _ (baseProjector_star F hD) N

def essential : Submodule ℂ (stinespring F hD).V :=
  (Submodule.span ℂ (range fun p : A × (stinespring F hD).V =>
    (rep F hD p.1).val p.2)).topologicalClosure

omit [IsTopologicalGroup G] in
theorem isClosed_essential : IsClosed (essential F hD : Set (stinespring F hD).V) :=
  Submodule.isClosed_topologicalClosure _

omit [IsTopologicalGroup G] in
theorem rep_mem (a : A) (m : (stinespring F hD).V) : (rep F hD a).val m ∈ essential F hD :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(a, m), rfl⟩)

omit [IsTopologicalGroup G] in
theorem essential_induction {C : (stinespring F hD).V → Prop} (hC : IsClosed {y | C y})
    (h0 : C 0) (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (r : ℂ) x, C x → C (r • x))
    (h : ∀ a m, C ((rep F hD a).val m)) {y} (hy : y ∈ essential F hD) : C y := by
  refine closure_minimal (s := (Submodule.span ℂ (range fun p : A × (stinespring F hD).V =>
    (rep F hD p.1).val p.2) : Set (stinespring F hD).V)) (fun x hx => ?_) hC hy
  refine Submodule.span_induction (p := fun x _ => C x) ?_ h0 (fun x y _ _ => hadd x y)
    (fun r x _ => hsmul r x) hx
  rintro x ⟨⟨a, m⟩, rfl⟩
  exact h a m

omit [IsTopologicalGroup G] in
theorem essential_right (b : B) (x) (hx : x ∈ essential F hD) :
    (M).right b x ∈ essential F hD := by
  refine essential_induction F hD (C := fun y => (M).right b y ∈ essential F hD)
    ((isClosed_essential F hD).preimage ((M).right b).continuous) ?_ ?_ ?_ ?_ hx
  · rw [map_zero]
    exact (essential F hD).zero_mem
  · intro x y hx hy
    rw [map_add]
    exact (essential F hD).add_mem hx hy
  · intro r x hx
    rw [map_smul]
    exact (essential F hD).smul_mem r hx
  · intro a m
    rw [← adjointable_right]
    exact rep_mem F hD a _

omit [IsTopologicalGroup G] in
theorem leftAdjointable_mem (d : Frame P) (h : CrossedElement P) (m : (stinespring F hD).V) :
    (leftAdjointable F hD h).val m ∈ essential F hD := by
  have hlim : Tendsto (fun N => (leftAdjointable F hD ⟨h.group, d.unit N * h.value⟩).val m)
      atTop (𝓝 ((leftAdjointable F hD h).val m)) := by
    have h1 : Tendsto (fun N => leftLinear F hD h.group (d.unit N * h.value)) atTop
        (𝓝 (leftLinear F hD h.group h.value)) := by
      have hc : Continuous (leftLinear F hD h.group) :=
        AddMonoidHomClass.continuous_of_bound (leftLinear F hD h.group) 1 fun a => by
          rw [one_mul]
          exact norm_leftAdjointable_le F hD ⟨h.group, a⟩
      exact (hc.tendsto _).comp (d.tendsto_left h.value)
    exact ((ContinuousLinearMap.apply ℂ (stinespring F hD).V m).continuous.comp
      continuous_subtype_val).tendsto _ |>.comp h1
  refine (isClosed_essential F hD).mem_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  have he : leftAdjointable F hD ⟨h.group, d.unit N * h.value⟩ =
      rep F hD (d.unit N) * leftAdjointable F hD h := by
    rw [rep_eq, leftAdjointable_mul]
    congr 1
    unfold CrossedElement.mul
    rw [P.obj.alg.action.one_apply, one_mul]
  rw [he]
  exact rep_mem F hD _ _

omit [IsTopologicalGroup G] in
theorem compression_mem (g : G) (N : ℕ) (m : (stinespring F hD).V) :
    (compression F hD d g N).val m ∈ essential F hD := by
  have h : (compression F hD d g N).val m = ∑ n ∈ Finset.range N,
      (frameLeft F hD d g n).val ((baseProjector F hD *
        star (frameLeft F hD d g n)).val m) := by
    have h1 : (compression F hD d g N).val =
        ∑ n ∈ Finset.range N, (frameLeft F hD d g n * baseProjector F hD *
          star (frameLeft F hD d g n)).val := by
      change ((stinespring F hD).adjointable.val) (compression F hD d g N) = _
      rw [compression, frameCompression, map_sum]
      rfl
    rw [h1, _root_.sum_apply]
    rfl
  rw [h]
  exact (essential F hD).sum_mem fun n _ => leftAdjointable_mem F hD d _ _

end Bost.Amenable.HigsonKasparov.ProperExtension
