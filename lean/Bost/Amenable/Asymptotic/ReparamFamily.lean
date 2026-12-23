module

public import Bost.Amenable.Asymptotic.Reparametrization
public import Bost.Amenable.Asymptotic.SuspensionMorphism

@[expose] public noncomputable section

open Set Filter Topology
open scoped ZeroAtInfty

namespace Bost.Asymptotic

open Statement

local notation "T" => Set.Ici (1 : ℝ)

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : Bost.IsometricAction ℂ G A} {β : Bost.IsometricAction ℂ G B}

def AsymptoticMorphism.ofFamily (ρ : T → A →⋆ₙₐ[ℂ] B) (hc : ∀ a, Continuous fun t => ρ t a)
    (hα : ∀ g a, α g a = a) (hβ : ∀ t g a, β g (ρ t a) = ρ t a) : AsymptoticMorphism α β where
  map t a := ρ t a
  bounded a := ⟨‖a‖, fun t => NonUnitalStarAlgHom.norm_apply_le (ρ t) a⟩
  continuous_time := hc
  equicontinuous_orbit := by
    rintro ⟨g₀, a₀⟩
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have h : ∀ᶠ p : G × A in 𝓝 (g₀, a₀), dist p.2 a₀ < ε :=
      (continuous_snd.tendsto (g₀, a₀)).eventually (Metric.ball_mem_nhds a₀ hε)
    filter_upwards [h] with p hp t
    rw [hβ, hβ, dist_eq_norm, ← map_sub]
    refine (NonUnitalStarAlgHom.norm_apply_le (ρ t) _).trans_lt ?_
    rwa [← dist_eq_norm, dist_comm]
  asymptotic_mul a b := tendsto_const_nhds.congr fun t => by rw [map_mul, sub_self]
  asymptotic_add a b := tendsto_const_nhds.congr fun t => by
    rw [map_add, add_sub_cancel_left, sub_self]
  asymptotic_smul c a := tendsto_const_nhds.congr fun t => by rw [map_smul, sub_self]
  asymptotic_star a := tendsto_const_nhds.congr fun t => by rw [map_star, sub_self]
  asymptotic_equivariant g a := tendsto_const_nhds.congr fun t => by rw [hα, hβ, sub_self]

def AsymptoticMorphism.reparametrize (φ : AsymptoticMorphism α β) (r : T → T)
    (hr : Continuous r) (h : Tendsto r atTop atTop) : AsymptoticMorphism α β where
  map t a := φ.map (r t) a
  bounded a := by
    obtain ⟨C, hC⟩ := φ.bounded a
    exact ⟨C, fun t => hC (r t)⟩
  continuous_time a := (φ.continuous_time a).comp hr
  equicontinuous_orbit x U hU := by
    filter_upwards [φ.equicontinuous_orbit x U hU] with p hp t
    exact hp (r t)
  asymptotic_mul a b := (φ.asymptotic_mul a b).comp h
  asymptotic_add a b := (φ.asymptotic_add a b).comp h
  asymptotic_smul c a := (φ.asymptotic_smul c a).comp h
  asymptotic_star a := (φ.asymptotic_star a).comp h
  asymptotic_equivariant g a := (φ.asymptotic_equivariant g a).comp h

def suspendedStarHom (f : A →⋆ₙₐ[ℂ] B) : Susp 1 A →⋆ₙₐ[ℂ] Susp 1 B :=
  have hc : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le f a).trans_eq (one_mul _).symm
  have h0 : Tendsto f (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto 0
    rwa [map_zero] at h
  { toFun := fun x => ⟨⟨fun z => f (x z), hc.comp x.continuous⟩,
      h0.comp (ZeroAtInftyContinuousMapClass.zero_at_infty x)⟩
    map_smul' := fun c x => ZeroAtInftyContinuousMap.ext fun z => map_smul f c (x z)
    map_zero' := ZeroAtInftyContinuousMap.ext fun _ => map_zero f
    map_add' := fun x y => ZeroAtInftyContinuousMap.ext fun z => map_add f (x z) (y z)
    map_mul' := fun x y => ZeroAtInftyContinuousMap.ext fun z => map_mul f (x z) (y z)
    map_star' := fun x => ZeroAtInftyContinuousMap.ext fun z => map_star f (x z) }

end Bost.Asymptotic
