module

public import Bost.Amenable.Asymptotic.WeightCycle
public import Bost.Amenable.Asymptotic.EndpointEven
public import Bost.Amenable.Asymptotic.Rho
public import Bost.Amenable.Asymptotic.CubeReflection

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

variable {B : Obj.{u} ℂ G} (E : HilbertObj B) (F : E.module.hilbert.adjointable)
  (hF : ScalarFredholm E F)

local instance etaAdjointCoefficient : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

theorem isEta_scalarCycle_star
    (φ : AsymptoticMorphism (suspensionAction (suspensionAction
      (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1) E.compacts.alg.action)
    (hφ : (scalarCycle E F hF).IsEta φ) :
    (scalarCycle E (star F) hF.adjoint).IsEta
      (φ.precomp (reflectValues (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier)
        (suspensionAction (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
        (continuous_reflectValues _)
        fun _ _ => rfl) := by
  obtain ⟨s₀, w, hmul₀, hadd₀, hsmul₀, hstar₀, hcircle₀, hlim₀⟩ := hφ
  let s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier →
      E.module.hilbert.adjointable := s₀
  have hmul : ∀ x y, s (x * y) - s x * s y ∈ range E.compactsInclusion := hmul₀
  have hadd : ∀ x y, s (x + y) - (s x + s y) ∈ range E.compactsInclusion := hadd₀
  have hsmul : ∀ (c : ℂ) x, s (c • x) - c • s x ∈ range E.compactsInclusion := hsmul₀
  have hstar : ∀ x, s (star x) - star (s x) ∈ range E.compactsInclusion := hstar₀
  have hcircle : ∀ a, s (scalarCoefficientSection circleGenerator a) -
      (F - 1) * scalarRepresentation E a ∈ range E.compactsInclusion := hcircle₀
  have hlim : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x) atTop (𝓝 0) :=
    hlim₀
  let R := reflectHom (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier
  let w' : QuasicentralUnit E.compacts.alg.action E.compactsInclusion (range fun x => s (R x)) :=
    w.restrict ((range_comp_subset_range R s).trans subset_union_right)
  refine isEta_scalarCycle E (star F) hF.adjoint (fun x => s (R x)) (fun x y => ?_)
    (fun x y => ?_) (fun c x => ?_) (fun x => ?_) (fun a => ?_) _ w' fun f x => ?_
  · rw [map_mul R]
    exact hmul _ _
  · rw [map_add R]
    exact hadd _ _
  · rw [map_smul R]
    exact hsmul _ _
  · rw [map_star R]
    exact hstar _
  · have h1 := hstar (scalarCoefficientSection circleGenerator (star a))
    have h2 := hcircle (star a)
    obtain ⟨k₁, hk₁⟩ := h1
    obtain ⟨k₂, hk₂⟩ := h2
    refine ⟨k₁ + star k₂, ?_⟩
    have hπ : star ((F - 1) * scalarRepresentation E (star a)) =
        (star F - 1) * scalarRepresentation E a := by
      rw [star_mul, star_sub, star_one, ← map_star, star_star]
      exact sub_eq_zero.mp (scalarRepresentation_commute E a (star F - 1))
    rw [map_add, map_star, hk₁, hk₂, star_sub, hπ,
      show R (scalarCoefficientSection circleGenerator a) =
        star (scalarCoefficientSection circleGenerator (star a)) from
          reflectHom_circleGenerator _ a]
    exact sub_add_sub_cancel _ _ _
  · have h := hlim f (R x)
    refine h.congr fun t => ?_
    change E.compactsInclusion (φ.map t (scalarCoefficientSection f (R x))) - _ =
      E.compactsInclusion (φ.map t (reflectValues _ (scalarCoefficientSection f x))) - _
    rw [reflectValues_scalarCoefficientSection]
    rfl

end Bost.Asymptotic
