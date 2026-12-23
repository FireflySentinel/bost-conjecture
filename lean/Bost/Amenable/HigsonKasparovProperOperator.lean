module

public import Bost.Amenable.HigsonKasparovProperModule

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
  (d : Frame P)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier

local instance operatorOrder : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
local instance operatorStarOrder : StarOrderedRing D.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def essentialModule : HilbertModule.{0, u, max u v} ℂ D.alg.carrier :=
  submoduleHilbert (stinespring F hD) (essential F hD) (isClosed_essential F hD)
    (essential_right F hD)

def restrictOperator (T : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (hT : ∀ x ∈ essential F hD, T x ∈ essential F hD) :
    (essentialModule F hD).V →L[ℂ] (essentialModule F hD).V :=
  (show essential F hD →L[ℂ] essential F hD from
    (T.comp (essential F hD).subtypeL).codRestrict (essential F hD) fun x => hT _ x.property)

def inclusionE (x : (essentialModule F hD).V) : (stinespring F hD).V :=
  (show essential F hD from x).val

def mkE (m : (stinespring F hD).V) (hm : m ∈ essential F hD) : (essentialModule F hD).V :=
  (⟨m, hm⟩ : essential F hD)

omit [IsTopologicalGroup G] in
theorem inclusionE_mem (x : (essentialModule F hD).V) : inclusionE F hD x ∈ essential F hD :=
  (show essential F hD from x).property

omit [IsTopologicalGroup G] in
theorem inclusionE_injective : Function.Injective (inclusionE F hD) :=
  fun _ _ h => Subtype.ext h

omit [IsTopologicalGroup G] in
theorem inner_essential (x y : (essentialModule F hD).V) :
    (essentialModule F hD).inner x y =
      (stinespring F hD).inner (inclusionE F hD x) (inclusionE F hD y) := rfl

omit [IsTopologicalGroup G] in
theorem inclusionE_restrict (T : (stinespring F hD).V →L[ℂ] (stinespring F hD).V)
    (hT : ∀ x ∈ essential F hD, T x ∈ essential F hD) (x : (essentialModule F hD).V) :
    inclusionE F hD (restrictOperator F hD T hT x) = T (inclusionE F hD x) := rfl

omit [IsTopologicalGroup G] in
theorem norm_inclusionE (x : (essentialModule F hD).V) : ‖inclusionE F hD x‖ = ‖x‖ := rfl

def repValue (a : A) : (essentialModule F hD).V →L[ℂ] (essentialModule F hD).V :=
  restrictOperator F hD (rep F hD a).val fun _ _ => rep_mem F hD a _

omit [IsTopologicalGroup G] in
theorem inclusionE_repValue (a : A) (x : (essentialModule F hD).V) :
    inclusionE F hD (repValue F hD a x) = (rep F hD a).val (inclusionE F hD x) := rfl

omit [IsTopologicalGroup G] in
theorem repValue_isAdjoint (a : A) :
    (essentialModule F hD).IsAdjoint (repValue F hD a) (repValue F hD (star a)) := by
  intro x y
  change (stinespring F hD).inner ((rep F hD a).val (inclusionE F hD x)) (inclusionE F hD y) =
    (stinespring F hD).inner (inclusionE F hD x) ((rep F hD (star a)).val (inclusionE F hD y))
  rw [map_star]
  exact (stinespring F hD).isAdjoint_star (rep F hD a) _ _

def repE : A →⋆ₙₐ[ℂ] (essentialModule F hD).adjointable where
  toFun a := ⟨repValue F hD a, repValue F hD (star a), repValue_isAdjoint F hD a⟩
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun x => inclusionE_injective F hD (by
    change (rep F hD 0).val (inclusionE F hD x) = 0
    rw [map_zero]
    rfl))
  map_add' a b := Subtype.ext (ContinuousLinearMap.ext fun x => inclusionE_injective F hD (by
    change (rep F hD (a + b)).val (inclusionE F hD x) =
      (rep F hD a).val (inclusionE F hD x) + (rep F hD b).val (inclusionE F hD x)
    rw [map_add]
    rfl))
  map_smul' r a := Subtype.ext (ContinuousLinearMap.ext fun x => inclusionE_injective F hD (by
    change (rep F hD (r • a)).val (inclusionE F hD x) =
      r • (rep F hD a).val (inclusionE F hD x)
    rw [map_smul]
    rfl))
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun x => inclusionE_injective F hD (by
    change (rep F hD (a * b)).val (inclusionE F hD x) =
      (rep F hD a).val ((rep F hD b).val (inclusionE F hD x))
    rw [map_mul]
    rfl))
  map_star' a := by
    refine Subtype.ext (((essentialModule F hD).isAdjoint_star _).unique ?_).symm
    exact repValue_isAdjoint F hD a

omit [IsTopologicalGroup G] in
theorem exists_compressionLimit (g : G) (x : (essentialModule F hD).V) :
    ∃ y : (essentialModule F hD).V, Tendsto (fun N => mkE F hD
      ((compression F hD d g N).val (inclusionE F hD x)) (compression_mem F hD d g N _))
      atTop (𝓝 y) := by
  have hex : ∃ z : (stinespring F hD).V,
      Tendsto (fun N => (compression F hD d g N).val (inclusionE F hD x)) atTop (𝓝 z) := by
    have hc : IsClosed {y : (stinespring F hD).V |
        CauchySeq fun N => (compression F hD d g N).val y} := by
      refine isClosed_of_closure_subset fun y hy => ?_
      refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
      obtain ⟨z, hz, hyz⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by positivity)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz (ε / 3) (by positivity)
      refine ⟨N, fun k hk l hl => ?_⟩
      have hb (n : ℕ) : dist ((compression F hD d g n).val y)
          ((compression F hD d g n).val z) ≤ dist y z := by
        rw [dist_eq_norm, dist_eq_norm, ← map_sub]
        refine ((compression F hD d g n).val.le_opNorm _).trans ?_
        exact (mul_le_mul_of_nonneg_right (norm_compression_le F hD d g n)
          (norm_nonneg _)).trans_eq (one_mul _)
      have h := dist_triangle4 ((compression F hD d g k).val y)
        ((compression F hD d g k).val z) ((compression F hD d g l).val z)
        ((compression F hD d g l).val y)
      rw [dist_comm ((compression F hD d g l).val z)] at h
      linarith [hb k, hb l, hN k hk l hl]
    have h : CauchySeq fun N => (compression F hD d g N).val (inclusionE F hD x) := by
      refine essential_induction F hD (C := fun y =>
        CauchySeq fun N => (compression F hD d g N).val y) hc ?_ ?_ ?_ ?_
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
        have h := (((ContinuousLinearMap.apply ℂ (stinespring F hD).V m).continuous.comp
          continuous_subtype_val).tendsto _).comp (tendsto_compression_rep F hD d g a)
        exact h.cauchySeq
    exact cauchySeq_tendsto_of_complete h
  obtain ⟨z, hz⟩ := hex
  have hzm : z ∈ essential F hD := (isClosed_essential F hD).mem_of_tendsto hz
    (Eventually.of_forall fun N => compression_mem F hD d g N _)
  exact ⟨mkE F hD z hzm, tendsto_subtype_rng.mpr hz⟩

def properValue (g : G) (x : (essentialModule F hD).V) : (essentialModule F hD).V :=
  (exists_compressionLimit F hD d g x).choose

omit [IsTopologicalGroup G] in
theorem tendsto_properValue (g : G) (x : (essentialModule F hD).V) :
    Tendsto (fun N => (compression F hD d g N).val (inclusionE F hD x)) atTop
      (𝓝 (inclusionE F hD (properValue F hD d g x))) :=
  tendsto_subtype_rng.mp (exists_compressionLimit F hD d g x).choose_spec

def properOperator (g : G) : (essentialModule F hD).V →L[ℂ] (essentialModule F hD).V :=
  LinearMap.mkContinuous
    { toFun := properValue F hD d g
      map_add' := fun x y => by
        refine inclusionE_injective F hD (tendsto_nhds_unique
          (tendsto_properValue F hD d g (x + y)) ?_)
        refine ((tendsto_properValue F hD d g x).add
          (tendsto_properValue F hD d g y)).congr fun N => ?_
        exact (map_add (compression F hD d g N).val _ _).symm
      map_smul' := fun r x => by
        refine inclusionE_injective F hD (tendsto_nhds_unique
          (tendsto_properValue F hD d g (r • x)) ?_)
        refine ((tendsto_properValue F hD d g x).const_smul r).congr fun N => ?_
        exact (map_smul (compression F hD d g N).val r _).symm }
    1 fun x => by
      rw [one_mul]
      refine le_of_tendsto' (tendsto_properValue F hD d g x).norm fun N => ?_
      refine ((compression F hD d g N).val.le_opNorm _).trans ?_
      exact (mul_le_mul_of_nonneg_right (norm_compression_le F hD d g N)
        (norm_nonneg _)).trans_eq (one_mul _)

omit [IsTopologicalGroup G] in
theorem tendsto_properOperator (g : G) (x : (essentialModule F hD).V) :
    Tendsto (fun N => (compression F hD d g N).val (inclusionE F hD x)) atTop
      (𝓝 (inclusionE F hD (properOperator F hD d g x))) :=
  tendsto_properValue F hD d g x

omit [IsTopologicalGroup G] in
theorem properOperator_isAdjoint (g : G) :
    (essentialModule F hD).IsAdjoint (properOperator F hD d g) (properOperator F hD d g) := by
  intro x y
  refine tendsto_nhds_unique
    ((((stinespring F hD).continuous_inner_left (inclusionE F hD y)).tendsto _).comp
      (tendsto_properOperator F hD d g x)) ?_
  refine ((((stinespring F hD).innerCLM (inclusionE F hD x)).continuous.tendsto _).comp
    (tendsto_properOperator F hD d g y)).congr fun N => ?_
  have h := (stinespring F hD).isAdjoint_star (compression F hD d g N) (inclusionE F hD x)
    (inclusionE F hD y)
  rw [compression_star] at h
  exact h.symm

def properAdjointable (g : G) : (essentialModule F hD).adjointable :=
  ⟨properOperator F hD d g, properOperator F hD d g, properOperator_isAdjoint F hD d g⟩

omit [IsTopologicalGroup G] in
theorem properAdjointable_star (g : G) :
    star (properAdjointable F hD d g) = properAdjointable F hD d g :=
  Subtype.ext (((essentialModule F hD).isAdjoint_star _).unique
    (properOperator_isAdjoint F hD d g))

omit [IsTopologicalGroup G] in
theorem inclusionE_rep_proper (g : G) (a : A) (x : (essentialModule F hD).V) :
    inclusionE F hD (repValue F hD a (properOperator F hD d g x)) =
      (rep F hD a * baseProjector F hD + leftSeries F hD d g a).val (inclusionE F hD x) := by
  refine tendsto_nhds_unique
    ((((rep F hD a).val.continuous).tendsto _).comp (tendsto_properOperator F hD d g x)) ?_
  exact ((((ContinuousLinearMap.apply ℂ (stinespring F hD).V (inclusionE F hD x)).continuous.comp
    continuous_subtype_val).tendsto _).comp (tendsto_rep_compression F hD d g a))

omit [IsTopologicalGroup G] in
theorem inclusionE_proper_rep (g : G) (a : A) (x : (essentialModule F hD).V) :
    inclusionE F hD (properOperator F hD d g (repValue F hD a x)) =
      (rep F hD a * baseProjector F hD + rightSeries F hD d g a).val (inclusionE F hD x) := by
  refine tendsto_nhds_unique (tendsto_properOperator F hD d g (repValue F hD a x)) ?_
  exact ((((ContinuousLinearMap.apply ℂ (stinespring F hD).V (inclusionE F hD x)).continuous.comp
    continuous_subtype_val).tendsto _).comp (tendsto_compression_rep F hD d g a))

end Bost.Amenable.HigsonKasparov.ProperExtension
