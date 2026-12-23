module

public import Bost.Amenable.Asymptotic.FiberPathClass
public import Bost.Amenable.Asymptotic.CompositionHomotopy

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

local notation "T" => Set.Ici (1 : ℝ)

namespace ModuleFiber

variable {B : Obj.{u} ℂ G}

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  {P : HilbertObj B.path} {s : I} {E : HilbertObj B} (F : ModuleFiber P s E)
  {D X Y : Type*} [NonUnitalCStarAlgebra D] [NonUnitalCStarAlgebra X] [NonUnitalCStarAlgebra Y]
  {αD : IsometricAction ℂ G D} {αX : IsometricAction ℂ G X} {αY : IsometricAction ℂ G Y}
  [αD.StronglyContinuous] [αX.StronglyContinuous] [αY.StronglyContinuous]

local instance fiberCompositeCompacts : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance fiberCompositePathCompacts : NonUnitalCStarAlgebra P.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra P.compacts.alg

theorem exists_composite_eqvGen_fiber (ev : Y →⋆ₙₐ[ℂ] X)
    (β : AsymptoticMorphism αD αY) (ρ : AsymptoticMorphism αD αX) (d : ℕ → D) (hd : DenseRange d)
    (hρ : ∀ n, Tendsto (fun t => ρ.map t (d n) - ev (β.map t (d n))) atTop (𝓝 0))
    (φ : AsymptoticMorphism αY P.compacts.alg.action)
    (α γ : AsymptoticMorphism αX E.compacts.alg.action)
    (ψ : AsymptoticMorphism αY E.compacts.alg.action) (hψ : ∀ t y, ψ.map t y = γ.map t (ev y))
    (hαγ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) α γ)
    (hφψ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y))
      (F.morphism φ) ψ) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧
      ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ (χ : AsymptoticMorphism αD E.compacts.alg.action)
        (χ' : AsymptoticMorphism αD P.compacts.alg.action),
        IsComposite ρ α d r χ → IsComposite β φ d r χ' →
          Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ
            (F.morphism χ') := by
  have : E.compacts.alg.action.StronglyContinuous := E.compacts.continuous
  have : E.compacts.alg.action.PreservesStar := E.compacts.admissible.1
  have hev : Continuous ev := AddMonoidHomClass.continuous_of_bound ev 1 fun y =>
    (NonUnitalStarAlgHom.norm_apply_le ev y).trans_eq (one_mul _).symm
  obtain ⟨r₁, b₁, h₁⟩ := exists_composite_eqvGen_right ρ α γ hαγ d hd
  obtain ⟨r₂, b₂, h₂⟩ := exists_reparam_sub γ (fun n t => ρ.map t (d n))
    (fun n t => ev (β.map t (d n))) (fun n => ρ.continuous_time _)
    (fun n => hev.comp (β.continuous_time _)) hρ
  obtain ⟨r₃, b₃, h₃⟩ := exists_composition_bounded ρ γ d hd
  obtain ⟨r₄, b₄, h₄⟩ := exists_composite_eqvGen_right β
    (F.morphism φ) ψ hφψ d hd
  obtain ⟨r₅, b₅, h₅⟩ := exists_composition_bounded β ψ d hd
  refine ⟨fun t => max (max (max (r₁ t) (r₂ t)) (max (r₃ t) (r₄ t))) (r₅ t),
    ((b₁.max b₂).max (b₃.max b₄)).max b₅, fun r hr hle χ χ' hχ hχ' => ?_⟩
  have le₁ (t : T) : r₁ t ≤ r t :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hle t)
  have le₂ (t : T) : r₂ t ≤ r t :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hle t)
  have le₃ (t : T) : r₃ t ≤ r t :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hle t)
  have le₄ (t : T) : r₄ t ≤ r t :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hle t)
  have le₅ (t : T) : r₅ t ≤ r t := (le_max_right _ _).trans (hle t)
  obtain ⟨χ₁, hχ₁⟩ := h₃ r hr le₃
  obtain ⟨χ₂, hχ₂⟩ := h₅ r hr le₅
  have e₁ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ χ₁ :=
    h₁ r hr le₁ χ χ₁ hχ hχ₁
  have e₂ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ₁ χ₂ := by
    refine eqvGen_of_tendsto_dense χ₁ χ₂ d hd fun n => ?_
    have h := ((hχ₁ (.gen n)).sub (hχ₂ (.gen n))).add (h₂ r le₂ n)
    rw [sub_zero, add_zero] at h
    refine h.congr fun t => ?_
    change χ₁.map t (d n) - γ.map (r t) (ρ.map t (d n)) -
      (χ₂.map t (d n) - ψ.map (r t) (β.map t (d n))) +
      (γ.map (r t) (ρ.map t (d n)) - γ.map (r t) (ev (β.map t (d n)))) =
      χ₁.map t (d n) - χ₂.map t (d n)
    rw [hψ]
    abel
  have hcomp : IsComposite β (F.morphism φ) d r
      (F.morphism χ') := by
    intro x
    have h := (F.continuous_compactsHom.tendsto 0).comp (hχ' x)
    rw [map_zero] at h
    refine h.congr fun t => ?_
    exact map_sub F.compactsHom _ _
  have e₃ : Relation.EqvGen (fun x y => Nonempty (Homotopy x y))
      (F.morphism χ') χ₂ :=
    h₄ r hr le₄ _ χ₂ hcomp hχ₂
  exact e₁.trans _ _ _ (e₂.trans _ _ _ (e₃.symm _ _))

end ModuleFiber

end Bost.Asymptotic
