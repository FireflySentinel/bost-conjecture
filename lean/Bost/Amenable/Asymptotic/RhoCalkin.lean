module

public import Bost.Amenable.Asymptotic.RhoTwoEntry
public import Bost.Amenable.Asymptotic.ScalarRadius
public import Bost.Amenable.Asymptotic.Radius
public import Bost.Amenable.Asymptotic.PathLift

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G}

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem negligible_of_inclusion (E : HilbertObj B)
    {f : openCube 1 →ᵇ E.module.hilbert.adjointable} (d : openCube 1 → E.compacts.alg.carrier)
    (h : ∀ x, f x = E.compactsInclusion (d x)) (hd : Tendsto d (cocompact (openCube 1)) (𝓝 0)) :
    Negligible E f := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [h]
    exact E.compactsInclusion_mem _
  · exact (E.tendsto_compactsInclusion hd).congr fun x => (h x).symm

variable (c : ModuleCycle (Obj.unit (G := G) : Obj.{u} ℂ G).susp.susp B)

local instance : CStarAlgebra c.target.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable c.target.module.hilbert

local instance : PartialOrder (openCube 1 →ᵇ c.target.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance : StarOrderedRing (openCube 1 →ᵇ c.target.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

local instance : CStarAlgebra (Calkin c.target) :=
  OAI.Pureness.ClosedStarIdeal.quotientCStarAlgebra (negligibleClosedIdeal c.target)

theorem negligible_rhoEntry_smul (z : ℂ) (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Negligible c.target (rhoEntry c (z • a) - z • rhoEntry c a) := by
  refine negligible_of_inclusion c.target (fun x => rhoElem (rhoMorphismTwo c) (z • a) x -
    z • rhoElem (rhoMorphismTwo c) a x) (fun x => ?_) ?_
  · rw [map_sub, map_smul]
    rfl
  · obtain ⟨M₁, h1⟩ := (rhoMorphismTwo c).bounded (z • a)
    obtain ⟨M₂, h2⟩ := (rhoMorphismTwo c).bounded a
    refine (tendsto_rhoWeight_linear (fun t => (rhoMorphismTwo c).map t (z • a) -
      z • (rhoMorphismTwo c).map t a) ⟨M₁ + ‖z‖ * M₂, fun t => ?_⟩
      ((rhoMorphismTwo c).asymptotic_smul z a)).congr fun x => ?_
    · refine (norm_sub_le _ _).trans (add_le_add (h1 t) ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (h2 t) (norm_nonneg z)
    · rw [rhoElem_apply, rhoElem_apply, smul_sub, smul_comm (rhoWeight x) z]

theorem negligible_rhoEntry_add (a b : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Negligible c.target (rhoEntry c (a + b) - (rhoEntry c a + rhoEntry c b)) := by
  refine negligible_of_inclusion c.target (fun x => rhoElem (rhoMorphismTwo c) (a + b) x -
    (rhoElem (rhoMorphismTwo c) a x + rhoElem (rhoMorphismTwo c) b x)) (fun x => ?_) ?_
  · rw [map_sub, map_add]
    rfl
  · obtain ⟨M₁, h1⟩ := (rhoMorphismTwo c).bounded (a + b)
    obtain ⟨M₂, h2⟩ := (rhoMorphismTwo c).bounded a
    obtain ⟨M₃, h3⟩ := (rhoMorphismTwo c).bounded b
    refine (tendsto_rhoWeight_linear (fun t => (rhoMorphismTwo c).map t (a + b) -
      (rhoMorphismTwo c).map t a - (rhoMorphismTwo c).map t b) ⟨M₁ + M₂ + M₃, fun t => ?_⟩
      ((rhoMorphismTwo c).asymptotic_add a b)).congr fun x => ?_
    · exact (norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add (h1 t) (h2 t))) (h3 t))
    · rw [rhoElem_apply, rhoElem_apply, rhoElem_apply, smul_sub, smul_sub, sub_sub]

theorem negligible_rhoEntry_star (a : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Negligible c.target (rhoEntry c (star a) - star (rhoEntry c a)) := by
  refine negligible_of_inclusion c.target (fun x => rhoElem (rhoMorphismTwo c) (star a) x -
    star (rhoElem (rhoMorphismTwo c) a x)) (fun x => ?_) ?_
  · rw [map_sub, map_star]
    rfl
  · obtain ⟨M₁, h1⟩ := (rhoMorphismTwo c).bounded (star a)
    obtain ⟨M₂, h2⟩ := (rhoMorphismTwo c).bounded a
    refine (tendsto_rhoWeight_linear (fun t => (rhoMorphismTwo c).map t (star a) -
      star ((rhoMorphismTwo c).map t a)) ⟨M₁ + M₂, fun t => ?_⟩
      ((rhoMorphismTwo c).asymptotic_star a)).congr fun x => ?_
    · refine (norm_sub_le _ _).trans (add_le_add (h1 t) ?_)
      rw [norm_star]
      exact h2 t
    · rw [rhoElem_apply, rhoElem_apply, smul_sub, star_smul, star_trivial (rhoWeight x)]

theorem negligible_rhoEntry_mul (a b : C₀(openCube 1, C₀(openCube 1, ℂ))) :
    Negligible c.target (rhoEntry c (a * b) - rhoEntry c a * rhoEntry c b) := by
  refine negligible_of_inclusion c.target (fun x => rhoElem (rhoMorphismTwo c) (a * b) x -
    rhoElem (rhoMorphismTwo c) a x * rhoElem (rhoMorphismTwo c) b x) (fun x => ?_) ?_
  · rw [map_sub, map_mul]
    rfl
  · obtain ⟨M₁, h1⟩ := (rhoMorphismTwo c).bounded (a * b)
    obtain ⟨M₂, h2⟩ := (rhoMorphismTwo c).bounded a
    obtain ⟨M₃, h3⟩ := (rhoMorphismTwo c).bounded b
    have h4 (t : Set.Ici (1 : ℝ)) :
        ‖(rhoMorphismTwo c).map t a * (rhoMorphismTwo c).map t b‖ ≤ M₂ * M₃ :=
      (norm_mul_le _ _).trans (mul_le_mul (h2 t) (h3 t) (norm_nonneg _)
        ((norm_nonneg _).trans (h2 t)))
    have hA := tendsto_rhoWeight_linear (fun t => (rhoMorphismTwo c).map t (a * b) -
      (rhoMorphismTwo c).map t a * (rhoMorphismTwo c).map t b)
      ⟨M₁ + M₂ * M₃, fun t => (norm_sub_le _ _).trans (add_le_add (h1 t) (h4 t))⟩
      ((rhoMorphismTwo c).asymptotic_mul a b)
    have hB : Tendsto (fun x => (rhoWeight x * (1 - rhoWeight x)) •
        ((rhoMorphismTwo c).map (rhoTime x) a * (rhoMorphismTwo c).map (rhoTime x) b))
        (cocompact (openCube 1)) (𝓝 0) := by
      have h := (tendsto_weight_defect).mul_const (M₂ * M₃)
      rw [zero_mul] at h
      refine squeeze_zero_norm (fun x => ?_) h
      have hm := rhoWeight_mem x
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))]
      exact mul_le_mul_of_nonneg_left (h4 _) (mul_nonneg hm.1 (sub_nonneg.mpr hm.2))
    have h := hA.add hB
    rw [add_zero] at h
    refine h.congr fun x => ?_
    rw [rhoElem_apply, rhoElem_apply, rhoElem_apply, smul_mul_smul_comm, smul_sub, mul_sub,
      mul_one, sub_smul]
    abel

def rhoCalkin : C₀(openCube 1, C₀(openCube 1, ℂ)) →⋆ₙₐ[ℂ] Calkin c.target where
  toFun a := calkinMap c.target (rhoEntry c a)
  map_smul' z a := by
    rw [MonoidHom.id_apply, ← map_smul]
    exact (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_smul c z a)
  map_zero' := by
    have h := (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_smul c 0 0)
    rw [zero_smul ℂ (0 : C₀(openCube 1, C₀(openCube 1, ℂ)))] at h
    refine h.trans ?_
    rw [map_smul, zero_smul]
  map_add' a b := by
    rw [← map_add]
    exact (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_add c a b)
  map_mul' a b := by
    rw [← map_mul]
    exact (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_mul c a b)
  map_star' a := by
    rw [← map_star]
    exact (calkinMap_eq_iff c.target _ _).mpr (negligible_rhoEntry_star c a)

theorem continuous_rhoCalkin : Continuous (rhoCalkin c) :=
  AddMonoidHomClass.continuous_of_bound (rhoCalkin c) 1 fun a => by
    rw [one_mul]
    exact NonUnitalStarAlgHom.norm_apply_le (rhoCalkin c) a

theorem exists_rhoEntry_lift (a : C(I, C₀(openCube 1, C₀(openCube 1, ℂ)))) :
    ∃ W : C(I, openCube 1 →ᵇ c.target.module.hilbert.adjointable),
      ∀ s, Negligible c.target (W s - rhoEntry c (a s)) := by
  obtain ⟨W, hW⟩ := exists_continuous_lift (calkinMap c.target)
    (negligibleClosedIdeal c.target).quotientMap_surjective
    ⟨fun s => rhoCalkin c (a s), (continuous_rhoCalkin c).comp a.continuous⟩
  exact ⟨W, fun s => (calkinMap_eq_iff c.target _ _).mp (hW s)⟩

end Bost.Asymptotic
