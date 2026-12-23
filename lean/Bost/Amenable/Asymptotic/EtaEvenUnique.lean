module

public import Bost.Amenable.Asymptotic.EvenLift
public import Bost.Amenable.Asymptotic.UnitHomotopy
public import Bost.Amenable.Asymptotic.CircleGenerate
public import Bost.Amenable.Asymptotic.CfcVanishing
public import Bost.Amenable.Asymptotic.SuspensionMorphism
public import Bost.Analytic.HilbertModuleComplete
public import Bost.KK.Object

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
  (B : GAlgebra.{u} ℂ G) [B.action.StronglyContinuous]
  (αM : IsometricAction ℂ G N.adjointable) [αM.PreservesStar]
  (ι : B.carrier →⋆ₙₐ[ℂ] N.adjointable)

theorem eqvGen_homotopy_even {A : Type*} [NonUnitalCStarAlgebra A] (hι : Function.Injective ι)
    (hideal : ∀ (m : N.adjointable) (k : B.carrier), ∃ k' : B.carrier, ι k' = m * ι k)
    (hιg : ∀ g k, ι (B.action g k) = αM g (ι k)) (αA : IsometricAction ℂ G A)
    [αA.StronglyContinuous] [αA.PreservesStar] (π : A →⋆ₙₐ[ℂ] N.adjointable)
    (hπg : ∀ g a, αM g (π a) = π (αA g a)) (F : N.adjointable)
    (hiso : ∀ a, π a * (star F * F - 1) ∈ range ι)
    (hcoiso : ∀ a, π a * (F * star F - 1) ∈ range ι)
    (htr : ∀ g a, π a * (αM g F - F) ∈ range ι) (hcomm : ∀ a, π a * F - F * π a ∈ range ι)
    (hcont : ∀ a, Continuous fun g : G => π a * (αM g F - F))
    (s s' : Susp 1 A → N.adjointable)
    (hs : (∀ x y, s (x * y) - s x * s y ∈ range ι) ∧
      (∀ x y, s (x + y) - (s x + s y) ∈ range ι) ∧
      (∀ (c : ℂ) x, s (c • x) - c • s x ∈ range ι) ∧
      (∀ x, s (star x) - star (s x) ∈ range ι) ∧
      ∀ a, s (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι)
    (hs' : (∀ x y, s' (x * y) - s' x * s' y ∈ range ι) ∧
      (∀ x y, s' (x + y) - (s' x + s' y) ∈ range ι) ∧
      (∀ (c : ℂ) x, s' (c • x) - c • s' x ∈ range ι) ∧
      (∀ x, s' (star x) - star (s' x) ∈ range ι) ∧
      ∀ a, s' (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι)
    (w : QuasicentralUnit B.action ι (range π ∪ range s))
    (w' : QuasicentralUnit B.action ι (range π ∪ range s'))
    (φ φ' : AsymptoticMorphism (suspensionAction (suspensionAction αA 1) 1) B.action)
    (h : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t =>
      ι (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (ι (w.unit t)) * s x) atTop (𝓝 0))
    (h' : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t =>
      ι (φ'.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (ι (w'.unit t)) * s' x) atTop (𝓝 0)) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ φ' := by
  obtain ⟨s0, hsc, hmul, hadd, hsmul, hstar, hequiv, hgen⟩ := exists_evenLift αM ι hι hideal
    (fun g k => ⟨B.action g k, hιg g k⟩) αA π hπg F hiso hcoiso htr hcomm hcont
  have hιn (k : B.carrier) : ‖ι k‖ = ‖k‖ := NonUnitalStarAlgHom.norm_map ι hι k
  have hιc : Continuous ι := (AddMonoidHomClass.isometry_of_norm ι hιn).continuous
  have move (t : Susp 1 A → N.adjointable)
      (ht : (∀ x y, t (x * y) - t x * t y ∈ range ι) ∧
        (∀ x y, t (x + y) - (t x + t y) ∈ range ι) ∧
        (∀ (c : ℂ) x, t (c • x) - c • t x ∈ range ι) ∧
        (∀ x, t (star x) - star (t x) ∈ range ι) ∧
        ∀ a, t (scalarCoefficientSection circleGenerator a) - (F - 1) * π a ∈ range ι)
      (v : QuasicentralUnit B.action ι (range π ∪ range t))
      (ψ : AsymptoticMorphism (suspensionAction (suspensionAction αA 1) 1) B.action)
      (hψ : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t' =>
        ι (ψ.map t' (scalarCoefficientSection f x)) -
          cfc (extendZero cubeCoordinate f) (ι (v.unit t')) * t x) atTop (𝓝 0)) :
      ∃ v0 : QuasicentralUnit B.action ι (range π ∪ range s0),
        ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 A), Tendsto (fun t' =>
          ι (ψ.map t' (scalarCoefficientSection f x)) -
            cfc (extendZero cubeCoordinate f) (ι (v0.unit t')) * s0 x) atTop (𝓝 0) := by
    have hd (x : Susp 1 A) : t x - s0 x ∈ range ι :=
      sub_mem_range_of_circleGenerator ι hι hideal t s0 ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 hmul hadd
        hsmul hstar (fun a => by
          obtain ⟨k, hk⟩ := ht.2.2.2.2 a
          obtain ⟨l, hl⟩ := hgen a
          exact ⟨k - l, by rw [map_sub, hk, hl, sub_sub_sub_cancel_right]⟩) x
    have hsa (t' : Set.Ici (1 : ℝ)) : IsSelfAdjoint (v.unit t') := by
      obtain ⟨b, hb⟩ := v.positive t'
      rw [hb]
      exact IsSelfAdjoint.star_mul_self b
    have hleft (k : B.carrier) :
        Tendsto (fun t' => ι (v.unit t') * ι k - ι k) atTop (𝓝 0) := by
      have h := (hιc.tendsto 0).comp (v.approximate k)
      rw [map_zero] at h
      refine h.congr fun t' => ?_
      change ι (v.unit t' * k - k) = _
      rw [map_sub, map_mul]
    have hright (k : B.carrier) :
        Tendsto (fun t' => ι k * ι (v.unit t') - ι k) atTop (𝓝 0) := by
      have h := (hleft (star k)).star
      rw [star_zero] at h
      refine h.congr fun t' => ?_
      rw [star_sub, star_mul, ← map_star ι, ← map_star ι, star_star, (hsa t').star_eq]
    have hcen (x : Susp 1 A) :
        Tendsto (fun t' => ι (v.unit t') * s0 x - s0 x * ι (v.unit t')) atTop (𝓝 0) := by
      obtain ⟨k, hk⟩ := hd x
      have h1 := v.central (t x) (Or.inr (mem_range_self x))
      have h2 := (hleft k).sub (hright k)
      rw [sub_zero] at h2
      have h3 := h1.sub h2
      rw [sub_zero] at h3
      refine h3.congr fun t' => ?_
      have e : s0 x = t x - ι k := by
        rw [hk]
        abel
      rw [e, mul_sub, sub_mul]
      abel
    refine ⟨{ unit := v.unit
              continuous_unit := v.continuous_unit
              positive := v.positive
              norm_le_one := v.norm_le_one
              approximate := v.approximate
              central := fun m hm => by
                rcases hm with hm | ⟨x, rfl⟩
                · exact v.central m (Or.inl hm)
                · exact hcen x
              invariant := v.invariant }, fun f x => ?_⟩
    obtain ⟨k, hk⟩ := hd x
    have h1 := tendsto_cfc_mul_of_approximate (fun t' => ι (v.unit t'))
      (hιc.comp v.continuous_unit) (fun t' => (hsa t').map ι)
      (fun t' => (hιn _).trans_le (v.norm_le_one t')) (ι k) (hleft k)
      (extendZero cubeCoordinate f)
      (continuous_extendZero cubeCoordinate isOpenEmbedding_cubeCoordinate f) (by
        change Function.extend cubeCoordinate f 0 (1 : ℂ).re = 0
        exact extend_eq_zero cubeCoordinate f one_notMem_range_cubeCoordinate)
    have h2 := (hψ f x).add h1
    rw [add_zero] at h2
    refine h2.congr fun t' => ?_
    change _ = ι (ψ.map t' (scalarCoefficientSection f x)) -
      cfc (extendZero cubeCoordinate f) (ι (v.unit t')) * s0 x
    have e : t x = s0 x + ι k := by
      rw [hk]
      abel
    rw [e, mul_add]
    abel
  obtain ⟨v, hv⟩ := move s hs w φ h
  obtain ⟨v', hv'⟩ := move s' hs' w' φ' h'
  exact eqvGen_homotopy_of_centralUnits B.action αM ι hι hideal hιg s0 hsc hmul hadd hsmul hstar
    (suspensionAction αA 1) hequiv (S := range π ∪ range s0) subset_union_right v v' φ φ' hv hv'

end Bost.Asymptotic
