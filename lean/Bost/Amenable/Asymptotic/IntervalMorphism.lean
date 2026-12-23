module

public import Bost.Amenable.Asymptotic.UniformAsymptotics
public import Bost.Analytic.KasparovPathAction

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace Bost.Asymptotic

open Analytic

local notation "T" => Set.Ici (1 : ℝ)

theorem equicontinuous_of_norm_sub_le {ι Z X Y W : Type*} [TopologicalSpace Z]
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y] [SeminormedAddCommGroup W]
    (D : ι → Z → W) (F : ι → Z → X) (H : ι → Z → Y) (hF : Equicontinuous F)
    (hH : Equicontinuous H) (M N : Z → ℝ)
    (h : ∀ z, ∀ᶠ z' in 𝓝 z, ∀ i, ‖D i z - D i z'‖ ≤
      M z * ‖F i z - F i z'‖ + N z * ‖H i z - H i z'‖) : Equicontinuous D := by
  intro z
  refine Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  have h1 (C : ℝ) : 0 < ε / (2 * (|C| + 1)) := by positivity
  filter_upwards [h z,
    Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hF z) _ (h1 (M z)),
    Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp (hH z) _ (h1 (N z))]
    with z' hz hz1 hz2 i
  have key (C a : ℝ) (ha : 0 ≤ a) (hlt : a < ε / (2 * (|C| + 1))) : C * a < ε / 2 := by
    have hC : C ≤ |C| + 1 := (le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC ha) ?_
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by positivity)) (le_of_eq ?_)
    field_simp
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (hz i) ?_
  rw [← add_halves ε]
  refine add_lt_add (key _ _ (norm_nonneg _) ?_) (key _ _ (norm_nonneg _) ?_)
  · rw [← dist_eq_norm]
    exact hz1 i
  · rw [← dist_eq_norm]
    exact hz2 i

variable {G A B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra B] {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B}

theorem AsymptoticMorphism.tendsto_interval {Z : Type*} [TopologicalSpace Z]
    (F : T → Z → B) (hF : Equicontinuous F) (h : ∀ z, Tendsto (fun t => F t z) atTop (𝓝 0))
    (x : C(I, Z)) (y : T → C(I, B)) (hy : ∀ t ρ, y t ρ = F t (x ρ)) :
    Tendsto y atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_forall_norm_lt_of_equicontinuous hF (isCompact_range x.continuous)
    (fun z _ => h z) (half_pos hε)] with t ht
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun ρ => ?_)
    (half_lt_self hε)
  rw [hy]
  exact (ht _ ⟨ρ, rfl⟩).le

theorem exists_intervalMorphism [α.StronglyContinuous] [β.StronglyContinuous]
    [α.PreservesStar] [β.PreservesStar] (φ : AsymptoticMorphism α β) :
    ∃ Φ : AsymptoticMorphism (sectionAction (J := I) α) (sectionAction (J := I) β),
      ∀ t x ρ, Φ.map t x ρ = φ.map t (x ρ) := by
  have he := φ.equicontinuous
  let val (t : T) (x : C(I, A)) : C(I, B) :=
    ⟨fun ρ => φ.map t (x ρ), φ.continuous_uncurry.comp (continuous_const.prodMk x.continuous)⟩
  have hbounded (x : C(I, A)) : ∃ M : ℝ, ∀ t, ‖val t x‖ ≤ M := by
    have h (a : A) := φ.exists_bound_nhds a
    choose M hM using h
    obtain ⟨S, -, hS⟩ := (isCompact_range x.continuous).elim_nhds_subcover
      (fun a => {y | ∀ t, ‖φ.map t y‖ ≤ M a}) fun a _ => hM a
    refine ⟨∑ a ∈ S, |M a|, fun t => (ContinuousMap.norm_le _ (Finset.sum_nonneg
      fun _ _ => abs_nonneg _)).mpr fun ρ => ?_⟩
    obtain ⟨a, ha, hm⟩ := mem_iUnion₂.mp (hS ⟨ρ, rfl⟩)
    exact (hm t).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |M a|) (fun _ _ => abs_nonneg _) ha))
  have hct (x : C(I, A)) : Continuous fun t => val t x := by
    have h : Continuous fun z : T × I => φ.map z.1 (x z.2) :=
      φ.continuous_uncurry.comp (continuous_fst.prodMk (x.continuous.comp continuous_snd))
    exact (ContinuousMap.curry ⟨_, h⟩).continuous
  have horbit : Equicontinuous fun (t : T) (p : G × C(I, A)) =>
      sectionAction (J := I) β p.1 (val t p.2) := by
    rintro ⟨g₀, x₀⟩
    refine Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    have hpt (ρ₀ : I) : ∀ᶠ z : (G × C(I, A)) × I in 𝓝 ((g₀, x₀), ρ₀), ∀ t,
        dist (β g₀ (φ.map t (x₀ z.2))) (β z.1.1 (φ.map t (z.1.2 z.2))) < ε / 2 := by
      have h0 := Metric.uniformity_basis_dist.equicontinuousAt_iff_right.mp
        (φ.equicontinuous_orbit (g₀, x₀ ρ₀)) (ε / 4) (by positivity)
      have c1 : Tendsto (fun z : (G × C(I, A)) × I => (g₀, x₀ z.2)) (𝓝 ((g₀, x₀), ρ₀))
          (𝓝 (g₀, x₀ ρ₀)) :=
        tendsto_const_nhds.prodMk_nhds ((x₀.continuous.comp continuous_snd).tendsto _)
      have c2 : Tendsto (fun z : (G × C(I, A)) × I => (z.1.1, z.1.2 z.2))
          (𝓝 ((g₀, x₀), ρ₀)) (𝓝 (g₀, x₀ ρ₀)) :=
        ((continuous_fst.comp continuous_fst).prodMk (continuous_eval.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).tendsto _
      filter_upwards [c1.eventually h0, c2.eventually h0] with z h1 h2 t
      refine lt_of_le_of_lt (dist_triangle_left _ _ (β g₀ (φ.map t (x₀ ρ₀)))) ?_
      linarith [h1 t, h2 t]
    have h := (isCompact_univ (X := I)).eventually_forall_of_forall_eventually
      (x₀ := (g₀, x₀)) (P := fun p ρ => ∀ t,
        dist (β g₀ (φ.map t (x₀ ρ))) (β p.1 (φ.map t (p.2 ρ))) < ε / 2) fun ρ _ => hpt ρ
    filter_upwards [h] with p hp t
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr fun ρ => ?_)
      (half_lt_self hε)
    change ‖β g₀ (φ.map t (x₀ ρ)) - β p.1 (φ.map t (p.2 ρ))‖ ≤ _
    rw [← dist_eq_norm]
    exact (hp ρ (mem_univ ρ) t).le
  have hprod : Equicontinuous fun (t : T) (z : A × A) => φ.map t z.1 * φ.map t z.2 := by
    have h1 : Equicontinuous fun (t : T) (z : A × A) => φ.map t z.1 := fun z =>
      fun U hU => (continuous_fst.tendsto z).eventually (he z.1 U hU)
    have h2 : Equicontinuous fun (t : T) (z : A × A) => φ.map t z.2 := fun z =>
      fun U hU => (continuous_snd.tendsto z).eventually (he z.2 U hU)
    choose M hM using fun a => φ.exists_bound_nhds a
    choose N hN using fun a => φ.bounded a
    refine equicontinuous_of_norm_sub_le _ _ _ h1 h2 (fun z => M z.2) (fun z => N z.1)
      fun z => ?_
    filter_upwards [(continuous_snd.tendsto z).eventually (hM z.2)] with z' hz' t
    have e : φ.map t z.1 * φ.map t z.2 - φ.map t z'.1 * φ.map t z'.2 =
        (φ.map t z.1 - φ.map t z'.1) * φ.map t z'.2 +
          φ.map t z.1 * (φ.map t z.2 - φ.map t z'.2) := by
      rw [sub_mul, mul_sub]
      abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [mul_comm (M z.2)]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hz' t) (norm_nonneg _))
    · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hN z.1 t) (norm_nonneg _))
  have hsub {Z : Type _} [TopologicalSpace Z] (F H : T → Z → B) (hF : Equicontinuous F)
      (hH : Equicontinuous H) : Equicontinuous fun t z => F t z - H t z := by
    refine equicontinuous_of_norm_sub_le _ F H hF hH (fun _ => 1) (fun _ => 1) fun z =>
      Eventually.of_forall fun z' t => ?_
    rw [one_mul, one_mul, sub_sub_sub_comm]
    exact norm_sub_le _ _
  have hcomp {Z : Type _} [TopologicalSpace Z] (f : Z → A) (hf : Continuous f) :
      Equicontinuous fun (t : T) (z : Z) => φ.map t (f z) := fun z U hU =>
    (hf.tendsto z).eventually (he (f z) U hU)
  have hlip {Z : Type _} [TopologicalSpace Z] (f : B → B) (C : ℝ)
      (hf : ∀ b b', ‖f b - f b'‖ ≤ C * ‖b - b'‖) (F : T → Z → B) (hF : Equicontinuous F) :
      Equicontinuous fun t z => f (F t z) := by
    refine equicontinuous_of_norm_sub_le _ F F hF hF (fun _ => C) (fun _ => 0) fun z =>
      Eventually.of_forall fun z' t => ?_
    rw [zero_mul, add_zero]
    exact hf _ _
  have key {Z : Type _} [TopologicalSpace Z] (F : T → Z → B) (hF : Equicontinuous F)
      (h : ∀ z, Tendsto (fun t => F t z) atTop (𝓝 0)) (x : C(I, Z)) (y : T → C(I, B))
      (hy : ∀ t ρ, y t ρ = F t (x ρ)) := AsymptoticMorphism.tendsto_interval F hF h x y hy
  refine ⟨
    { map := val
      bounded := hbounded
      continuous_time := hct
      equicontinuous_orbit := horbit
      asymptotic_mul := fun a b => by
        refine key (fun t (z : A × A) => φ.map t (z.1 * z.2) - φ.map t z.1 * φ.map t z.2)
          (hsub _ _ (hcomp _ (continuous_fst.mul continuous_snd)) hprod)
          (fun z => φ.asymptotic_mul z.1 z.2) (a.prodMk b) _ fun t ρ => rfl
      asymptotic_add := fun a b => by
        refine key (fun t (z : A × A) => φ.map t (z.1 + z.2) - φ.map t z.1 - φ.map t z.2)
          (hsub _ _ (hsub _ _ (hcomp _ (continuous_fst.add continuous_snd))
            (hcomp _ continuous_fst)) (hcomp _ continuous_snd))
          (fun z => φ.asymptotic_add z.1 z.2) (a.prodMk b) _ fun t ρ => rfl
      asymptotic_smul := fun c a => by
        refine key (fun t (z : A) => φ.map t (c • z) - c • φ.map t z)
          (hsub _ _ (hcomp _ (continuous_const_smul c))
            (hlip (fun b => c • b) ‖c‖ (fun b b' => by rw [← smul_sub, norm_smul]) _ he))
          (fun z => φ.asymptotic_smul c z) a _ fun t ρ => rfl
      asymptotic_star := fun a => by
        refine key (fun t (z : A) => φ.map t (star z) - star (φ.map t z))
          (hsub _ _ (hcomp _ continuous_star)
            (hlip (fun b => star b) 1 (fun b b' => by rw [← star_sub, norm_star, one_mul]) _ he))
          (fun z => φ.asymptotic_star z) a _ fun t ρ => rfl
      asymptotic_equivariant := fun g a => by
        have hαc : Continuous fun z : A => α g z :=
          (AddMonoidHomClass.isometry_of_norm (α g) (α.norm_toMonoidHom g)).continuous
        refine key (fun t (z : A) => φ.map t (α g z) - β g (φ.map t z))
          (hsub _ _ (hcomp _ hαc) (hlip (fun b => β g b) 1 (fun b b' => by
            rw [← map_sub, β.norm_toMonoidHom, one_mul]) _ he))
          (fun z => φ.asymptotic_equivariant g z) a _ fun t ρ => rfl },
    fun _ _ _ => rfl⟩

end Bost.Asymptotic
