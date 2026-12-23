module

public import Bost.Amenable.Asymptotic.Morphism
public import Bost.Amenable.Asymptotic.ContinuousFunctions
public import Bost.Analytic.C0CoefficientTensor
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped unitInterval ZeroAtInfty TensorProduct

namespace Bost.Asymptotic

open Analytic OAI.Pureness

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

local notation "T" => Set.Ici (1 : ℝ)

def trivialUnitAction (M : Type*) [CStarAlgebra M] : IsometricAction ℂ PUnit.{1} M where
  toMonoidHom := 1
  norm_toMonoidHom _ _ := rfl
  smul_toMonoidHom _ _ _ := rfl

instance (M : Type*) [CStarAlgebra M] : (trivialUnitAction M).PreservesStar where
  map_star _ _ := rfl

theorem AsymptoticMorphism.eventually_norm_lt (φ : AsymptoticMorphism α β) (a : A) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ t in atTop, ‖φ.map t a‖ < ‖a‖ + ε := by
  let M := Unitization ℂ B
  let γ := trivialUnitAction M
  have hc (F : T →ᵇ M) : F ∈ contFns γ :=
    show Continuous fun g : PUnit.{1} => translateFun γ g F from continuous_of_discreteTopology
  have hn (b : B) : ‖(b : M)‖ = ‖b‖ := Unitization.norm_inr b
  let lift (x : A) : contFns γ :=
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (φ.map t x : M))
      ((Unitization.isometry_inr (𝕜 := ℂ) (A := B)).continuous.comp (φ.continuous_time x))
      (φ.bounded x).choose fun t => (hn _).trans_le ((φ.bounded x).choose_spec t), hc _⟩
  let K := vanishing γ
  let q := K.quotientStarHom
  have hq {x y : contFns γ} (h : Tendsto (fun t => x.val t - y.val t) atTop (𝓝 0)) : q x = q y := by
    rw [← sub_eq_zero, ← map_sub, K.quotientStarHom_eq_zero]
    exact (mem_vanishing γ _).mpr h
  have hl (e : T → B) (he : Tendsto e atTop (𝓝 0)) :
      Tendsto (fun t => (e t : M)) atTop (𝓝 0) := by
    have h := ((Unitization.isometry_inr (𝕜 := ℂ) (A := B)).continuous.tendsto (0 : B)).comp he
    rwa [Unitization.inr_zero] at h
  let π : A →⋆ₙₐ[ℂ] K.Quotient :=
    { toFun := fun x => q (lift x)
      map_smul' := fun c x => by
        refine (hq (y := c • lift x) ?_).trans (map_smul q c _)
        refine (hl _ (φ.asymptotic_smul c x)).congr fun t => ?_
        change ((φ.map t (c • x) - c • φ.map t x : B) : M) =
          (φ.map t (c • x) : M) - c • (φ.map t x : M)
        rw [Unitization.inr_sub, Unitization.inr_smul]
      map_zero' := by
        refine (hq (y := 0) ?_).trans (map_zero q)
        refine (hl _ (φ.asymptotic_smul 0 0)).congr fun t => ?_
        change ((φ.map t ((0 : ℂ) • (0 : A)) - (0 : ℂ) • φ.map t 0 : B) : M) = (φ.map t 0 : M) - 0
        rw [zero_smul, zero_smul, sub_zero, sub_zero]
      map_add' := fun x y => by
        refine (hq (y := lift x + lift y) ?_).trans (map_add q _ _)
        refine (hl _ (φ.asymptotic_add x y)).congr fun t => ?_
        change ((φ.map t (x + y) - φ.map t x - φ.map t y : B) : M) =
          (φ.map t (x + y) : M) - ((φ.map t x : M) + (φ.map t y : M))
        rw [Unitization.inr_sub, Unitization.inr_sub, sub_sub]
      map_mul' := fun x y => by
        refine (hq (y := lift x * lift y) ?_).trans (map_mul q _ _)
        refine (hl _ (φ.asymptotic_mul x y)).congr fun t => ?_
        change ((φ.map t (x * y) - φ.map t x * φ.map t y : B) : M) =
          (φ.map t (x * y) : M) - (φ.map t x : M) * (φ.map t y : M)
        rw [Unitization.inr_sub, Unitization.inr_mul]
      map_star' := fun x => by
        refine (hq (y := star (lift x)) ?_).trans (map_star q _)
        refine (hl _ (φ.asymptotic_star x)).congr fun t => ?_
        change ((φ.map t (star x) - star (φ.map t x) : B) : M) =
          (φ.map t (star x) : M) - star (φ.map t x : M)
        rw [Unitization.inr_sub, Unitization.inr_star] }
  obtain ⟨u, hu, hun⟩ := K.quotient_norm_lt_rep (π a) (half_pos hε)
  have hπ : ‖π a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le π a
  have h : Tendsto (fun t => (u - lift a).val t) atTop (𝓝 0) := by
    refine (mem_vanishing γ _).mp (K.quotientStarHom_eq_zero.mp ?_)
    rw [map_sub]
    exact sub_eq_zero.mpr hu
  filter_upwards [Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε)] with t ht
  rw [dist_zero_right] at ht
  change ‖u.val t - (φ.map t a : M)‖ < ε / 2 at ht
  have h1 : ‖u.val t‖ ≤ ‖u‖ := u.val.norm_coe_le_norm t
  have h2 := norm_le_norm_add_norm_sub (u.val t) (φ.map t a : M)
  rw [hn] at h2
  linarith

theorem asymptoticEquivalent_of_dense (φ ψ : AsymptoticMorphism α β) {s : Set A}
    (hs : Dense (Submodule.span ℂ s : Set A))
    (h : ∀ a ∈ s, Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0)) :
    AsymptoticEquivalent φ ψ := by
  have hadd (a b : A) (ha : Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0))
      (hb : Tendsto (fun t => φ.map t b - ψ.map t b) atTop (𝓝 0)) :
      Tendsto (fun t => φ.map t (a + b) - ψ.map t (a + b)) atTop (𝓝 0) := by
    have h := ((φ.asymptotic_add a b).sub (ψ.asymptotic_add a b)).add (ha.add hb)
    simp only [sub_zero, add_zero] at h
    exact h.congr fun t => by abel
  have hsmul (c : ℂ) (a : A) (ha : Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0)) :
      Tendsto (fun t => φ.map t (c • a) - ψ.map t (c • a)) atTop (𝓝 0) := by
    have h := ((φ.asymptotic_smul c a).sub (ψ.asymptotic_smul c a)).add (ha.const_smul c)
    simp only [sub_zero, smul_zero, add_zero] at h
    exact h.congr fun t => by rw [smul_sub]; abel
  have hspan (a : A) (ha : a ∈ Submodule.span ℂ s) :
      Tendsto (fun t => φ.map t a - ψ.map t a) atTop (𝓝 0) := by
    induction ha using Submodule.span_induction with
    | mem a ha => exact h a ha
    | zero =>
      have h0 := hsmul 0 0
      rw [zero_smul] at h0
      have h1 := (φ.asymptotic_smul 0 0).sub (ψ.asymptotic_smul 0 0)
      simp only [zero_smul, sub_zero] at h1
      exact h1
    | add a b _ _ ha hb => exact hadd a b ha hb
    | smul c a _ ha => exact hsmul c a ha
  intro a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp (hs a) (ε / 8) (by positivity)
  rw [dist_eq_norm] at hab
  have h1 := φ.eventually_norm_lt (a - b) (show 0 < ε / 8 by positivity)
  have h2 := ψ.eventually_norm_lt (a - b) (show 0 < ε / 8 by positivity)
  have h3 := Metric.tendsto_nhds.mp (hspan b hb) (ε / 8) (by positivity)
  have h4 := Metric.tendsto_nhds.mp (φ.asymptotic_add (a - b) b) (ε / 8) (by positivity)
  have h5 := Metric.tendsto_nhds.mp (ψ.asymptotic_add (a - b) b) (ε / 8) (by positivity)
  filter_upwards [h1, h2, h3, h4, h5] with t h1 h2 h3 h4 h5
  rw [dist_zero_right] at h3 h4 h5 ⊢
  rw [sub_add_cancel] at h4 h5
  have he : φ.map t a - ψ.map t a =
      (φ.map t a - φ.map t (a - b) - φ.map t b) - (ψ.map t a - ψ.map t (a - b) - ψ.map t b) +
        (φ.map t (a - b) - ψ.map t (a - b)) + (φ.map t b - ψ.map t b) := by abel
  rw [he]
  have h6 := norm_add₃_le
    (a := (φ.map t a - φ.map t (a - b) - φ.map t b) - (ψ.map t a - ψ.map t (a - b) - ψ.map t b))
    (b := φ.map t (a - b) - ψ.map t (a - b)) (c := φ.map t b - ψ.map t b)
  have h7 := norm_sub_le (φ.map t a - φ.map t (a - b) - φ.map t b)
    (ψ.map t a - ψ.map t (a - b) - ψ.map t b)
  have h8 := norm_sub_le (φ.map t (a - b)) (ψ.map t (a - b))
  linarith

theorem asymptoticEquivalent_of_scalarSections {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {α : IsometricAction ℂ G C₀(X, A)}
    (φ ψ : AsymptoticMorphism α β)
    (h : ∀ (f : C₀(X, ℂ)) (a : A), Tendsto (fun t =>
      φ.map t (scalarCoefficientSection f a) - ψ.map t (scalarCoefficientSection f a))
      atTop (𝓝 0)) : AsymptoticEquivalent φ ψ := by
  refine asymptoticEquivalent_of_dense φ ψ
    (s := {x | ∃ (f : C₀(X, ℂ)) (a : A), x = scalarCoefficientSection f a}) ?_ ?_
  · refine (denseRange_c0CoefficientTensor (𝕜 := ℂ) (X := X) (V := A)).mono ?_
    rintro _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul f a =>
      rw [c0CoefficientTensor_tmul]
      exact Submodule.subset_span ⟨f, a, rfl⟩
    | add v w hv hw =>
      rw [map_add]
      exact add_mem hv hw
  · rintro _ ⟨f, a, rfl⟩
    exact h f a

end Bost.Asymptotic
