module

public import Bost.Amenable.Asymptotic.Composition
public import Bost.Amenable.Asymptotic.CompactUniform
public import Bost.Amenable.Asymptotic.IntervalMorphism
public import Bost.Amenable.Asymptotic.Reparametrization
public import Bost.Amenable.Asymptotic.LinearHomotopy
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.Equivalence
public import Bost.Amenable.Asymptotic.UnitHomotopy

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval ZeroAtInfty

namespace Bost.Asymptotic

open Analytic Statement

local notation "T" => Set.Ici (1 : ℝ)

def intervalSwap (A : Type*) [NonUnitalCStarAlgebra A] :
    C₀(openCube 1, C(I, A)) →⋆ₙₐ[ℂ] C(I, C₀(openCube 1, A)) := by
  let val (f : C₀(openCube 1, C(I, A))) (ρ : I) : C₀(openCube 1, A) :=
    ⟨⟨fun x => f x ρ, (continuous_eval_const ρ).comp f.continuous⟩, by
      have h := ((continuous_eval_const (F := C(I, A)) ρ).tendsto 0).comp (zero_at_infty f)
      rwa [ContinuousMap.zero_apply] at h⟩
  have hc (f : C₀(openCube 1, C(I, A))) : Continuous (val f) := by
    refine continuous_iff_continuousAt.mpr fun ρ₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
    have h := (isCompact_insert_zero_range f).eventually_forall_of_forall_eventually
      (x₀ := ρ₀) (P := fun ρ (g : C(I, A)) => dist (g ρ) (g ρ₀) < ε / 2) fun g _ => by
      have h1 : Tendsto (fun z : I × C(I, A) => dist (z.2 z.1) (z.2 ρ₀)) (𝓝 (ρ₀, g))
          (𝓝 (dist (g ρ₀) (g ρ₀))) := by
        refine Tendsto.dist ?_ ?_
        · exact (continuous_eval.comp (continuous_snd.prodMk continuous_fst)).tendsto _
        · exact ((continuous_eval_const ρ₀).comp continuous_snd).tendsto _
      rw [dist_self] at h1
      exact h1.eventually_lt_const (half_pos hε)
    filter_upwards [h] with ρ hρ
    rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun x => ?_)
      (half_lt_self hε)
    change ‖f x ρ - f x ρ₀‖ ≤ _
    rw [← dist_eq_norm]
    exact (hρ (f x) (Or.inr ⟨x, rfl⟩)).le
  exact
    { toFun := fun f => ⟨val f, hc f⟩
      map_smul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      map_star' := fun _ => rfl }

variable {G A B C : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra C]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C}
  [α.StronglyContinuous] [β.StronglyContinuous] [γ.StronglyContinuous] [β.PreservesStar]
  [γ.PreservesStar]

def IsComposite (φ : AsymptoticMorphism α β) (ψ : AsymptoticMorphism β γ) (d : ℕ → A) (r : T → T)
    (χ : AsymptoticMorphism α γ) : Prop :=
  ∀ x : StarExpr, Tendsto (fun t =>
    χ.map t (x.eval d) - ψ.map (r t) (φ.map t (x.eval d))) atTop (𝓝 0)

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  [α.StronglyContinuous] [γ.StronglyContinuous] [γ.PreservesStar] in
theorem eqvGen_of_tendsto_dense (χ χ' : AsymptoticMorphism α γ) (d : ℕ → A) (hd : DenseRange d)
    (h : ∀ n, Tendsto (fun t => χ.map t (d n) - χ'.map t (d n)) atTop (𝓝 0)) :
    Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ χ' := by
  refine Relation.EqvGen.rel _ _ (AsymptoticEquivalent.nonempty_homotopy
    (asymptoticEquivalent_of_dense χ χ' (s := range d) (hd.mono Submodule.subset_span) ?_))
  rintro _ ⟨n, rfl⟩
  exact h n

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
  [β.PreservesStar] [γ.PreservesStar] in
theorem exists_reparam_sub (ψ : AsymptoticMorphism β γ) (z w : ℕ → T → B)
    (hz : ∀ n, Continuous (z n)) (hw : ∀ n, Continuous (w n))
    (h : ∀ n, Tendsto (fun t => z n t - w n t) atTop (𝓝 0)) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, (∀ t, r₀ t ≤ r t) → ∀ n,
      Tendsto (fun t => ψ.map (r t) (z n t) - ψ.map (r t) (w n t)) atTop (𝓝 0) := by
  let F (s : T) (p : B × B) : C := ψ.map s p.1 - ψ.map s p.2
  have hF : Equicontinuous F := by
    refine equicontinuous_of_norm_sub_le F (fun s p => ψ.map s p.1) (fun s p => ψ.map s p.2)
      (fun p U hU => (continuous_fst.tendsto p).eventually (ψ.equicontinuous p.1 U hU))
      (fun p U hU => (continuous_snd.tendsto p).eventually (ψ.equicontinuous p.2 U hU))
      (fun _ => 1) (fun _ => 1) fun p => Eventually.of_forall fun p' s => ?_
    rw [one_mul, one_mul]
    change ‖(ψ.map s p.1 - ψ.map s p.2) - (ψ.map s p'.1 - ψ.map s p'.2)‖ ≤ _
    rw [sub_sub_sub_comm]
    exact norm_sub_le _ _
  have hg : Continuous fun p : B × B => ‖p.1 - p.2‖ := (continuous_fst.sub continuous_snd).norm
  have hpt (p : B × B) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in atTop, ‖F s p‖ ≤ ‖p.1 - p.2‖ + ε :=
    ψ.eventually_norm_sub_le p.1 p.2 hε
  let e (n : ℕ) (s t : T) : ℝ := ‖F s (z n t, w n t)‖ - ‖z n t - w n t‖
  have hbound : ∀ (n k : ℕ), ∀ ε > (0 : ℝ), ∀ᶠ s in atTop, ∀ t : T, (t : ℝ) ≤ k →
      e n s t ≤ ε := by
    intro n k ε hε
    filter_upwards [eventually_norm_le_of_isCompact F hF _ hg hpt
      ((fun t => (z n t, w n t)) '' {t : T | (t : ℝ) ≤ k})
      ((isCompact_time_window k).image ((hz n).prodMk (hw n))) ε hε] with s hs t ht
    exact sub_le_iff_le_add'.mpr (hs _ ⟨t, ht, rfl⟩)
  obtain ⟨r₀, hrb, hr₀⟩ := exists_reparametrization e hbound
  refine ⟨r₀, hrb, fun r hr n => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have h2 := (h n).norm
  rw [norm_zero] at h2
  filter_upwards [hr₀ r hr n (ε / 3) (by positivity),
    h2.eventually_le_const (show (0 : ℝ) < ε / 3 by positivity)] with t h3 h4
  rw [dist_zero_right]
  have h5 := sub_le_iff_le_add.mp h3
  exact lt_of_le_of_lt h5 (by linarith)

omit [β.PreservesStar] in
theorem exists_composite_eqvGen_right (φ : AsymptoticMorphism α β)
    (ψ₀ ψ₁ : AsymptoticMorphism β γ)
    (h : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) ψ₀ ψ₁) (d : ℕ → A)
    (hd : DenseRange d) :
    ∃ r₀ : T → ℝ, HasContinuousBound r₀ ∧ ∀ r : T → T, Continuous r → (∀ t, r₀ t ≤ r t) →
      ∀ χ₀ χ₁ : AsymptoticMorphism α γ, IsComposite φ ψ₀ d r χ₀ → IsComposite φ ψ₁ d r χ₁ →
        Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ₀ χ₁ := by
  have same (ψ : AsymptoticMorphism β γ) (r : T → T) (χ χ' : AsymptoticMorphism α γ)
      (hχ : IsComposite φ ψ d r χ) (hχ' : IsComposite φ ψ d r χ') :
      Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) χ χ' := by
    refine eqvGen_of_tendsto_dense χ χ' d hd fun n => ?_
    have h := (hχ (.gen n)).sub (hχ' (.gen n))
    rw [sub_zero] at h
    exact h.congr fun t => sub_sub_sub_cancel_right _ _ _
  induction h with
  | rel ψ ψ' hH =>
    obtain ⟨H⟩ := hH
    have : (sectionAction (J := I) γ).StronglyContinuous := sectionAction_continuous γ
    obtain ⟨rH, hbH, hrH⟩ := exists_composition_bounded φ H.path d hd
    refine ⟨rH, hbH, fun r hr hrH₀ χ₀ χ₁ h₀ h₁ => ?_⟩
    obtain ⟨χH, hχH⟩ := hrH r hr hrH₀
    let ev (ρ : I) : C(I, C) →⋆ₙₐ[ℂ] C :=
      { toFun := fun x => x ρ
        map_smul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        map_star' := fun _ => rfl }
    let χ (ρ : I) := χH.compHom (ev ρ) (γ := γ) (fun _ _ => rfl)
    have hcomp (ρ : I) (ψρ : AsymptoticMorphism β γ) (hρ : ∀ t b, H.path.map t b ρ = ψρ.map t b) :
        IsComposite φ ψρ d r (χ ρ) := by
      intro x
      have h := ((continuous_eval_const ρ).tendsto (0 : C(I, C))).comp (hχH x)
      rw [ContinuousMap.zero_apply] at h
      refine h.congr fun t => ?_
      change χH.map t (x.eval d) ρ - H.path.map (r t) (φ.map t (x.eval d)) ρ = _
      rw [hρ]
      rfl
    have h01 : Relation.EqvGen (fun x y => Nonempty (Homotopy x y)) (χ 0) (χ 1) :=
      Relation.EqvGen.rel _ _ ⟨{ path := χH, start := fun _ _ => rfl, finish := fun _ _ => rfl }⟩
    exact Relation.EqvGen.trans _ _ _ (same ψ r χ₀ (χ 0) h₀ (hcomp 0 ψ H.start))
      (Relation.EqvGen.trans _ _ _ h01 (same ψ' r (χ 1) χ₁ (hcomp 1 ψ' H.finish) h₁))
  | refl ψ =>
    exact ⟨fun _ => 0, hasContinuousBound_zero, fun r _ _ χ₀ χ₁ h₀ h₁ => same ψ r χ₀ χ₁ h₀ h₁⟩
  | symm ψ ψ' _ ih =>
    obtain ⟨r₀, hrb, hr₀⟩ := ih
    exact ⟨r₀, hrb, fun r hr hr' χ₀ χ₁ h₀ h₁ =>
      Relation.EqvGen.symm _ _ (hr₀ r hr hr' χ₁ χ₀ h₁ h₀)⟩
  | trans ψ ψm ψ' _ _ ih1 ih2 =>
    obtain ⟨r₁, hb1, h1⟩ := ih1
    obtain ⟨r₂, hb2, h2⟩ := ih2
    obtain ⟨rm, hbm, hm⟩ := exists_composition_bounded φ ψm d hd
    refine ⟨fun t => max (max (r₁ t) (r₂ t)) (rm t), (hb1.max hb2).max hbm,
      fun r hr hr' χ₀ χ₁ h₀ h₁ => ?_⟩
    obtain ⟨χm, hχm⟩ := hm r hr fun t => (le_max_right _ _).trans (hr' t)
    exact Relation.EqvGen.trans _ _ _
      (h1 r hr (fun t => ((le_max_left _ _).trans (le_max_left _ _)).trans (hr' t)) χ₀ χm h₀ hχm)
      (h2 r hr (fun t => ((le_max_right _ _).trans (le_max_left _ _)).trans (hr' t)) χm χ₁ hχm h₁)

end Bost.Asymptotic
