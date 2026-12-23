module

public import Bost.Amenable.Asymptotic.Extension
public import Bost.Amenable.Asymptotic.QuasicentralExistence
public import Bost.Amenable.Asymptotic.UnitizationAction

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

open Analytic Statement

variable {G K E A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [NonUnitalCStarAlgebra K] [SeparableSpace K] [NonUnitalCStarAlgebra E] [SeparableSpace E]
  [NonUnitalCStarAlgebra A]

theorem exists_extensionCentralMorphism (αK : IsometricAction ℂ G K) [αK.StronglyContinuous]
    (αE : IsometricAction ℂ G E) [αE.StronglyContinuous] [αE.PreservesStar]
    (αA : IsometricAction ℂ G A) (κ : K →⋆ₙₐ[ℂ] E) (hκ : Function.Injective κ)
    (q : E →⋆ₙₐ[ℂ] A) (hq : Function.Surjective q) (hex : ∀ x, q x = 0 ↔ x ∈ range κ)
    (hκg : ∀ g k, κ (αK g k) = αE g (κ k)) (hqg : ∀ g x, q (αE g x) = αA g (q x)) :
    ∃ (lift : A → E)
      (w : QuasicentralUnit αK ((Unitization.inrNonUnitalStarAlgHom ℂ E).comp κ)
        (range fun a => (lift a : Unitization ℂ E)))
      (φ : AsymptoticMorphism (suspensionAction αA 1) αK),
      (∀ a, q (lift a) = a) ∧
      ∀ (f : C₀(openCube 1, ℂ)) (a : A), Tendsto (fun t =>
        (Unitization.inrNonUnitalStarAlgHom ℂ E).comp κ
            (φ.map t (scalarCoefficientSection f a)) -
          cfc (extendZero cubeCoordinate f)
              ((Unitization.inrNonUnitalStarAlgHom ℂ E).comp κ (w.unit t)) *
            (lift a : Unitization ℂ E)) atTop (𝓝 0) := by
  let ι : K →⋆ₙₐ[ℂ] Unitization ℂ E := (Unitization.inrNonUnitalStarAlgHom ℂ E).comp κ
  have hιa (k : K) : ι k = (κ k : Unitization ℂ E) := rfl
  have hι : Function.Injective ι := Unitization.inr_injective.comp hκ
  let lift := Function.surjInv hq
  have hl (a) : q (lift a) = a := Function.surjInv_eq hq a
  have hker (x : E) (hx : q x = 0) : (x : Unitization ℂ E) ∈ range ι := by
    obtain ⟨k, hk⟩ := (hex x).mp hx
    exact ⟨k, (hιa k).trans (congrArg Unitization.inr hk)⟩
  have hq0 (k) : q (κ k) = 0 := (hex _).mpr ⟨k, rfl⟩
  have hideal (m : Unitization ℂ E) (k : K) : ∃ k', ι k' = m * ι k := by
    have hm : q (m.fst • κ k + m.snd * κ k) = 0 := by
      rw [map_add, map_smul, map_mul, hq0, smul_zero, mul_zero, add_zero]
    obtain ⟨k', hk'⟩ := (hex _).mp hm
    refine ⟨k', ?_⟩
    rw [hιa, hιa, hk']
    conv_rhs => rw [← Unitization.inl_fst_add_inr_snd_eq m]
    rw [add_mul, Unitization.inl_mul_inr, ← Unitization.inr_mul, ← Unitization.inr_add]
  have hig (g : G) (k) : ι (αK g k) = unitizationAction αE g (ι k) := by
    rw [hιa, hιa, unitizationAction_inr, hκg]
  let s (a : A) : Unitization ℂ E := (lift a : Unitization ℂ E)
  have hsc (a) : Continuous fun g => unitizationAction αE g (s a) := by
    have h : Continuous fun g => (αE g (lift a) : Unitization ℂ E) :=
      Unitization.continuous_inr.comp
        (IsometricAction.StronglyContinuous.continuous_orbit (α := αE) (lift a))
    exact h.congr fun g => (unitizationAction_inr αE g (lift a)).symm
  have hmul (a b) : s (a * b) - s a * s b ∈ range ι := by
    change (lift (a * b) : Unitization ℂ E) - (lift a : Unitization ℂ E) * (lift b) ∈ range ι
    rw [← Unitization.inr_mul, ← Unitization.inr_sub]
    exact hker _ (by rw [map_sub, map_mul, hl, hl, hl, sub_self])
  have hadd (a b) : s (a + b) - (s a + s b) ∈ range ι := by
    change (lift (a + b) : Unitization ℂ E) - ((lift a : Unitization ℂ E) + (lift b)) ∈ range ι
    rw [← Unitization.inr_add, ← Unitization.inr_sub]
    exact hker _ (by rw [map_sub, map_add, hl, hl, hl, sub_self])
  have hsmul (c : ℂ) (a) : s (c • a) - c • s a ∈ range ι := by
    change (lift (c • a) : Unitization ℂ E) - c • (lift a : Unitization ℂ E) ∈ range ι
    rw [← Unitization.inr_smul, ← Unitization.inr_sub]
    exact hker _ (by rw [map_sub, map_smul, hl, hl, sub_self])
  have hstar (a) : s (star a) - star (s a) ∈ range ι := by
    change (lift (star a) : Unitization ℂ E) - star (lift a : Unitization ℂ E) ∈ range ι
    rw [← Unitization.inr_star, ← Unitization.inr_sub]
    exact hker _ (by rw [map_sub, map_star, hl, hl, sub_self])
  have hsg (g : G) (a) : unitizationAction αE g (s a) - s (αA g a) ∈ range ι := by
    change unitizationAction αE g (lift a : Unitization ℂ E) -
      (lift (αA g a) : Unitization ℂ E) ∈ range ι
    rw [unitizationAction_inr, ← Unitization.inr_sub]
    exact hker _ (by rw [map_sub, hqg, hl, hl, sub_self])
  have hS : IsSeparable (range s) := by
    have h : IsSeparable (range fun x : E => (x : Unitization ℂ E)) :=
      isSeparable_range Unitization.continuous_inr
    refine h.mono ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨lift a, rfl⟩
  obtain ⟨w⟩ := exists_quasicentralUnit αK (unitizationAction αE) ι hι hideal hig (range s) hS
    (by
      rintro _ ⟨a, rfl⟩
      exact hsc a)
  obtain ⟨φ, hφ⟩ := exists_centralAsymptoticMorphism αK (unitizationAction αE) ι hι hideal hig s
    hsc hmul hadd hsmul hstar αA hsg w
  exact ⟨lift, w, φ, hl, hφ⟩

end Bost.Asymptotic
