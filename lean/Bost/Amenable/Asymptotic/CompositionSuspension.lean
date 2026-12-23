module

public import Bost.Amenable.Asymptotic.CompositionHomotopy
public import Bost.Amenable.Asymptotic.SuspensionMorphism

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

local notation "T" => Set.Ici (1 : ℝ)

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C] [TopologicalSpace.SeparableSpace A]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [α.PreservesStar]
  [β.PreservesStar] [γ.PreservesStar]

def IsSuspensionOf (φ : AsymptoticMorphism α β)
    (σs : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1)) : Prop :=
  ∀ (f : Susp 1 A), ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, ‖σs.map t f x - φ.map t (f x)‖ < ε

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  [TopologicalSpace.SeparableSpace A] [α.StronglyContinuous] [β.StronglyContinuous]
  [α.PreservesStar] [β.PreservesStar] in
theorem IsSuspensionOf.tendsto_sub {φ : AsymptoticMorphism α β}
    {s s' : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1)}
    (hs : IsSuspensionOf φ s) (hs' : IsSuspensionOf φ s') (f : Susp 1 A) :
    Tendsto (fun t => s.map t f - s'.map t f) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs f (ε / 3) (by positivity), hs' f (ε / 3) (by positivity)] with t h1 h2
  rw [dist_zero_right]
  have h : ‖s.map t f - s'.map t f‖ ≤ 2 * ε / 3 := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
    change ‖s.map t f x - s'.map t f x‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (φ.map t (f x)) _).trans ?_
    rw [norm_sub_rev (φ.map t (f x))]
    linarith [h1 x, h2 x]
  linarith

omit [TopologicalSpace.SeparableSpace A] [α.PreservesStar] in
theorem exists_composite_eqvGen_left (φ₀ φ₁ : AsymptoticMorphism α β)
    (h : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) φ₀ φ₁)
    (ψ : AsymptoticMorphism (suspensionAction β 1) γ)
    (s₀ s₁ : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1))
    (hs₀ : IsSuspensionOf φ₀ s₀) (hs₁ : IsSuspensionOf φ₁ s₁) (d : ℕ → Susp 1 A)
    (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ₀ χ₁ : AsymptoticMorphism (suspensionAction α 1) γ,
        IsComposite s₀ ψ d r χ₀ → IsComposite s₁ ψ d r χ₁ →
          Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ₀ χ₁ := by
  have : (suspensionAction β 1).StronglyContinuous := inferInstance
  have same (φ : AsymptoticMorphism α β)
      (s s' : AsymptoticMorphism (suspensionAction α 1) (suspensionAction β 1))
      (hs : IsSuspensionOf φ s) (hs' : IsSuspensionOf φ s') :
      ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, (∀ t, r₀ t ≤ r t) →
        ∀ χ χ' : AsymptoticMorphism (suspensionAction α 1) γ,
          IsComposite s ψ d r χ → IsComposite s' ψ d r χ' →
            Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ χ' := by
    obtain ⟨r₀, hrb, hr₀⟩ := exists_reparam_sub ψ (fun n t => s.map t (d n))
      (fun n t => s'.map t (d n)) (fun n => s.continuous_time _) (fun n => s'.continuous_time _)
      (fun n => hs.tendsto_sub hs' (d n))
    refine ⟨r₀, hrb, fun r hr χ χ' hχ hχ' => eqvGen_of_tendsto_dense χ χ' d hd fun n => ?_⟩
    have h := ((hχ (.gen n)).sub (hχ' (.gen n))).add (hr₀ r hr n)
    rw [sub_zero, add_zero] at h
    refine h.congr fun t => ?_
    change χ.map t (d n) - ψ.map (r t) (s.map t (d n)) -
      (χ'.map t (d n) - ψ.map (r t) (s'.map t (d n))) +
      (ψ.map (r t) (s.map t (d n)) - ψ.map (r t) (s'.map t (d n))) = _
    abel
  induction h generalizing s₀ s₁ with
  | refl φ =>
    obtain ⟨r₀, hrb, hr₀⟩ := same φ s₀ s₁ hs₀ hs₁
    exact ⟨r₀, hrb, fun r _ hr χ₀ χ₁ h₀ h₁ => hr₀ r hr χ₀ χ₁ h₀ h₁⟩
  | symm φ φ' _ ih =>
    obtain ⟨r₀, hrb, hr₀⟩ := ih s₁ s₀ hs₁ hs₀
    exact ⟨r₀, hrb, fun r hr hr' χ₀ χ₁ h₀ h₁ =>
      Relation.EqvGen.symm _ _ (hr₀ r hr hr' χ₁ χ₀ h₁ h₀)⟩
  | trans φ φm φ' _ _ ih1 ih2 =>
    obtain ⟨sm, hsm⟩ := exists_suspensionMorphism φm
    obtain ⟨r₁, hb1, h1⟩ := ih1 s₀ sm hs₀ hsm
    obtain ⟨r₂, hb2, h2⟩ := ih2 sm s₁ hsm hs₁
    obtain ⟨rm, hbm, hm⟩ := exists_composition_bounded sm ψ d hd
    refine ⟨fun t => max (max (r₁ t) (r₂ t)) (rm t), (hb1.max hb2).max hbm,
      fun r hr hr' χ₀ χ₁ h₀ h₁ => ?_⟩
    obtain ⟨χm, hχm⟩ := hm r hr fun t => (le_max_right _ _).trans (hr' t)
    exact Relation.EqvGen.trans _ _ _
      (h1 r hr (fun t => ((le_max_left _ _).trans (le_max_left _ _)).trans (hr' t)) χ₀ χm h₀ hχm)
      (h2 r hr (fun t => ((le_max_right _ _).trans (le_max_left _ _)).trans (hr' t)) χm χ₁ hχm h₁)
  | rel φ φ' hH =>
    obtain ⟨H⟩ := hH
    have : (sectionAction (J := I) β).StronglyContinuous := sectionAction_continuous β
    have : (sectionAction (J := I) γ).StronglyContinuous := sectionAction_continuous γ
    have : (sectionAction (J := I) (suspensionAction β 1)).StronglyContinuous :=
      sectionAction_continuous _
    obtain ⟨sH, hsH⟩ := exists_suspensionMorphism H.path
    let sH' := sH.compHom (intervalSwap B) (γ := sectionAction (J := I) (suspensionAction β 1))
      (fun _ _ => rfl)
    obtain ⟨Ψ, hΨ⟩ := exists_intervalMorphism ψ
    obtain ⟨rH, hbH, hrH⟩ := exists_composition_bounded sH' Ψ d hd
    let ev (ρ : I) : C(I, Susp 1 B) →⋆ₙₐ[ℂ] Susp 1 B :=
      { toFun := fun x => x ρ
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    let evC (ρ : I) : C(I, C) →⋆ₙₐ[ℂ] C :=
      { toFun := fun x => x ρ
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    let sρ (ρ : I) := sH'.compHom (ev ρ) (γ := suspensionAction β 1) (fun _ _ => rfl)
    have hsρ (ρ : I) (ξ : AsymptoticMorphism α β) (hξ : ∀ t a, H.path.map t a ρ = ξ.map t a) :
        IsSuspensionOf ξ (sρ ρ) := by
      intro f ε hε
      filter_upwards [hsH f ε hε] with t ht x
      rw [← hξ]
      refine lt_of_le_of_lt ?_ (ht x)
      exact (sH.map t f x - H.path.map t (f x)).norm_coe_le_norm ρ
    obtain ⟨ra, hba, ha⟩ := same φ s₀ (sρ 0) hs₀ (hsρ 0 φ H.start)
    obtain ⟨rb, hbb, hb⟩ := same φ' (sρ 1) s₁ (hsρ 1 φ' H.finish) hs₁
    refine ⟨fun t => max (max (ra t) (rb t)) (rH t), (hba.max hbb).max hbH,
      fun r hr hr' χ₀ χ₁ h₀ h₁ => ?_⟩
    obtain ⟨χH, hχH⟩ := hrH r hr fun t => (le_max_right _ _).trans (hr' t)
    let χ (ρ : I) := χH.compHom (evC ρ) (γ := γ) (fun _ _ => rfl)
    have hcomp (ρ : I) : IsComposite (sρ ρ) ψ d r (χ ρ) := by
      intro x
      have h := ((continuous_eval_const ρ).tendsto (0 : C(I, C))).comp (hχH x)
      rw [ContinuousMap.zero_apply] at h
      refine h.congr fun t => ?_
      change χH.map t (x.eval d) ρ - Ψ.map (r t) (sH'.map t (x.eval d)) ρ = _
      rw [hΨ]
      rfl
    have h01 : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) (χ 0) (χ 1) :=
      Relation.EqvGen.rel _ _ ⟨{ path := χH, start := fun _ _ => rfl, finish := fun _ _ => rfl }⟩
    exact Relation.EqvGen.trans _ _ _
      (ha r (fun t => ((le_max_left _ _).trans (le_max_left _ _)).trans (hr' t)) χ₀ (χ 0) h₀
        (hcomp 0))
      (Relation.EqvGen.trans _ _ _ h01
        (hb r (fun t => ((le_max_right _ _).trans (le_max_left _ _)).trans (hr' t)) (χ 1) χ₁
          (hcomp 1) h₁))

end Bost.Asymptotic
