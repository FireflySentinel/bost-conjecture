module

public import Bost.Almost.GraphLift
public import Bost.Almost.GraphCovariance
public import Bost.Almost.GraphSeparation
public import Bost.Lafforgue.Homotopy.Perturb

@[expose] public section

noncomputable section
open Filter Topology ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA s 0 p) (hq : q ≠ ∞)

local notation "hr" => C.region_of_regionA_zero hz
local notation "E" => C.augmentedPair (q := q) hz
local notation "U" => C.augmentedCovariance hz hq
local notation "X" => (ℂ × C.wLp s p)
local notation "Y" => (ℂ × C.wLp (-s) q)

abbrev augmentedPairJ : (E).Operator := by
  change (C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q) × (C.EhatA s 0 p →L[ℂ] C.EhatA s 0 p)
  exact (C.augmentedLeftContraction hz,C.augmentedRightContraction hz)

abbrev augmentedPairD : (E).Operator := by
  change (C.EhatLA s 0 p q →L[ℂ] C.EhatLA s 0 p q) × (C.EhatA s 0 p →L[ℂ] C.EhatA s 0 p)
  exact (C.augmentedLeftDifferential hz,C.augmentedRightDifferential hz)

def augmentedFirstR : (E).Right →ₗ[ℂ] X := (LinearMap.fst ℂ X X).comp (C.EhatA s 0 p).subtype

def augmentedFirstL : (E).Left →ₗ[ℂ] Y := (LinearMap.fst ℂ Y Y).comp (C.EhatLA s 0 p q).subtype

theorem augmentedFirstR_injective : Function.Injective (C.augmentedFirstR (q := q) hz) :=
  graph_first_injective (C.EhatA s 0 p) (C.EhatA_vertical_zero hz)

theorem augmentedFirstL_injective : Function.Injective (C.augmentedFirstL (q := q) hz) := by
  change Function.Injective (fun y : C.EhatLA s 0 p q => y.val.1)
  apply graph_first_injective
  intro y hy
  apply graphDual_vertical_zero (C.hatBilinear (t := s) (p := p) (q := q)) (C.EhatA s 0 p)
    (C.hatBilinear_injective hr) (C.EhatA_zero_first_dense hr)
  rw [← C.augmentedLeft_eq_pairingDualGraph]
  exact hy

abbrev augmentedBilinearLin : Y →ₗ[ℂ] X →ₗ[ℂ] ℂ := LinearMap.mk₂ ℂ
  (fun y x => C.hatBilinear (t := s) (p := p) (q := q) y x)
  (fun y z x => by simp [map_add]) (fun a y x => by simp [map_smul])
  (fun y x z => by simp [map_add]) (fun a y x => by simp [map_smul])

theorem augmentedPairJ_module : (E).IsModuleOperator (C.augmentedPairJ hz) := by
  constructor
  · intro a y
    change C.augmentedLeftContraction hz (a • y) = a • C.augmentedLeftContraction hz y
    exact map_smul _ _ _
  · intro a x
    change C.augmentedRightContraction hz (a • x) = a • C.augmentedRightContraction hz x
    exact map_smul _ _ _
  · intro (y : C.EhatLA s 0 p q) (x : C.EhatA s 0 p)
    change (1/2 : ℂ) * C.hatPair (C.JAtop s 0 p q y.val.1) x.val.1 =
      (1/2 : ℂ) * C.hatPair y.val.1 (C.JAop s 0 p x.val.1)
    exact congrArg ((1/2 : ℂ) * ·) (C.JAtop_pair hz y.val.1 x.val.1)

theorem augmentedPairD_module : (E).IsModuleOperator (C.augmentedPairD hz) := by
  constructor
  · intro a y
    change C.augmentedLeftDifferential hz (a • y) = a • C.augmentedLeftDifferential hz y
    exact map_smul _ _ _
  · intro a x
    change C.augmentedRightDifferential hz (a • x) = a • C.augmentedRightDifferential hz x
    exact map_smul _ _ _
  · intro (y : C.EhatLA s 0 p q) (x : C.EhatA s 0 p)
    change (1/2 : ℂ) * C.hatPair y.val.2 x.val.1 = (1/2 : ℂ) * C.hatPair y.val.1 x.val.2
    exact congrArg ((1/2 : ℂ) * ·) (y.property x.val x.property)

abbrev augmentedJDefect (g : Q) : (E).Operator := (U).group.translate g (C.augmentedPairJ hz) - C.augmentedPairJ hz

theorem scalar_translate_module {B : Type*} [Group B] [TopologicalSpace B] {L : ContinuousLength B}
    (M : BanachPair ℂ ℂ) (hL : ∀ a x, M.left a x = a • x) (hR : ∀ a x, M.right a x = a • x)
    (v : WeightedBanachPairAction L M (IsometricAction.trivial : IsometricAction ℂ B ℂ).toMonoidHom)
    (T : M.Operator) (hT : M.IsModuleOperator T) (g : B) : M.IsModuleOperator (v.translate g T) := by
  constructor
  · intro a x
    rw [hL,hL,map_smul]
  · intro a x
    rw [hR,hR,map_smul]
  · intro y x
    change M.pairing (v.leftAction.action g (T.1 (v.leftAction.action g⁻¹ y))) x =
      M.pairing y (v.rightAction.action g (T.2 (v.rightAction.action g⁻¹ x)))
    have hpair (k : B) (y : M.Left) (x : M.Right) :
        M.pairing (v.leftAction.action k y) (v.rightAction.action k x) = M.pairing y x := v.pairing_compatible k y x
    have hcancelR (k : B) (x : M.Right) := act_act_inv v.rightAction k x
    have hcancelL (k : B) (y : M.Left) := act_act_inv v.leftAction k y
    calc
      _ = M.pairing (v.leftAction.action g (T.1 (v.leftAction.action g⁻¹ y))) (v.rightAction.action g (v.rightAction.action g⁻¹ x)) :=
        congrArg (M.pairing _) (hcancelR g x).symm
      _ = M.pairing (T.1 (v.leftAction.action g⁻¹ y)) (v.rightAction.action g⁻¹ x) := hpair g _ _
      _ = M.pairing (v.leftAction.action g⁻¹ y) (T.2 (v.rightAction.action g⁻¹ x)) := hT.pairing _ _
      _ = M.pairing (v.leftAction.action g (v.leftAction.action g⁻¹ y)) (v.rightAction.action g (T.2 (v.rightAction.action g⁻¹ x))) := (hpair g _ _).symm
      _ = _ := by rw [hcancelL]

theorem augmentedJDefect_module (g : Q) : (E).IsModuleOperator (C.augmentedJDefect hz hq g) :=
  isModuleOperator_sub (scalar_translate_module (E) (fun _ _ => rfl) (fun _ _ => rfl) (U).group
    (C.augmentedPairJ hz) (C.augmentedPairJ_module hz) g) (C.augmentedPairJ_module hz)

theorem augmentedJDefect_embedR (g : Q) (x : C.EhatA s 0 p) :
    C.hatEmbed s p ((C.augmentedJDefect hz hq g).2 x).val.1 =
    C.conjOp (C.JAAmb 0) g (C.hatEmbed s p x.val.1) - C.JAAmb 0 (C.hatEmbed s p x.val.1) := by
  have hJ (u : X) : C.hatEmbed s p (C.JAop s 0 p u) = C.JAAmb 0 (C.hatEmbed s p u) :=
    Prod.ext (C.JAop_apply hz u).1 (C.JAop_apply hz u).2
  change C.hatEmbed s p (C.hatAct s p g (C.JAop s 0 p (C.hatAct s p g⁻¹ x.val.1)) - C.JAop s 0 p x.val.1) = _
  rw [map_sub]
  exact congrArg₂ Sub.sub (C.hatConjEmbed (C.JAop s 0 p).toLinearMap (C.JAAmb 0) hJ g x.val.1) (hJ x.val.1)

theorem augmentedJDefect_embedL (g : Q) (y : C.EhatLA s 0 p q) :
    C.hatEmbed (-s) q ((C.augmentedJDefect hz hq g).1 y).val.1 =
    C.conjOp (C.JAtAmb s 0 p q) g (C.hatEmbed (-s) q y.val.1) - C.JAtAmb s 0 p q (C.hatEmbed (-s) q y.val.1) := by
  have hJ (u : Y) : C.hatEmbed (-s) q (C.JAtop s 0 p q u) = C.JAtAmb s 0 p q (C.hatEmbed (-s) q u) :=
    (C.JAtAmb_apply u).symm
  change C.hatEmbed (-s) q (C.hatAct (-s) q g (C.JAtop s 0 p q (C.hatAct (-s) q g⁻¹ y.val.1)) - C.JAtop s 0 p q y.val.1) = _
  rw [map_sub]
  exact congrArg₂ Sub.sub (C.hatConjEmbed (C.JAtop s 0 p q).toLinearMap (C.JAtAmb s 0 p q) hJ g y.val.1) (hJ y.val.1)

theorem augmentedJDefect_localApprox (g : Q) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K ∈ (E).compactOperators, ∃ W ∈ 𝓝 g, ∀ h ∈ W, ‖C.augmentedJDefect hz hq h-K‖ ≤ δ := by
  let z : ℝ × ℝ × ℝ≥0∞ := (s,0,p)
  have hreg : ∀ w ∈ ({z} : Set (ℝ × ℝ × ℝ≥0∞)), C.regionA w.1 w.2.1 w.2.2 := by
    intro w hw
    rw [Set.mem_singleton_iff.mp hw]
    exact hz
  obtain ⟨N,a,b,c,hab,hc,W,hW,happrox⟩ := C.JA_compact_pair {z} isCompact_singleton hreg g (δ/2) (half_pos hδ)
  let aR : Fin N → X := fun i => C.hatTest s p (a i) (hab i).1
  let bL : Fin N → Y := fun i => C.hatTest (-s) q (b i) (hab i).2
  let d : Fin N → ℂ := fun i => c i z
  let A : X →ₗ[ℂ] X := C.hatRankLin aR bL d
  let B : Y →ₗ[ℂ] Y := C.hatRankDualLin aR bL d
  have hAB : ∀ y x, C.augmentedBilinearLin (s := s) (p := p) (q := q) (B y) x =
      C.augmentedBilinearLin (s := s) (p := p) (q := q) y (A x) := by
    intro y x
    change (1/2 : ℂ) * C.hatPair (B y) x = (1/2 : ℂ) * C.hatPair y (A x)
    exact congrArg ((1/2 : ℂ) * ·) (C.hatRankLin_pair aR bL d x y).symm
  have hspan (x : X) : A x ∈ Submodule.span ℂ (Set.range aR) := by
    change C.hatRankLin aR bL d x ∈ _
    rw [C.hatRankLin_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))
  have hRx (h : Q) (hh : h ∈ W) (x : (E).Right) : ∃ w : (E).Right,
      C.augmentedFirstR hz w = C.augmentedFirstR hz ((C.augmentedJDefect hz hq h).2 x)-A (C.augmentedFirstR hz x) ∧
      ‖w‖ ≤ δ * ‖x‖ := by
    obtain ⟨w,hw,he,hb⟩ := (happrox h hh z (Set.mem_singleton z) inferInstance).1 x.val x.property
    refine ⟨⟨w,hw⟩,C.hatEmbed_injective s p ?_,?_⟩
    · rw [map_sub]
      change C.hatEmbed s p w.1 = C.hatEmbed s p ((C.augmentedJDefect hz hq h).2 x).val.1 - C.hatEmbed s p (A x.val.1)
      rw [C.augmentedJDefect_embedR hz hq,C.hatRankLin_embed a b (fun i => (hab i).1) (fun i => (hab i).2)]
      exact he
    · change ‖w‖ ≤ δ * ‖x.val‖
      have e : 2 * (δ/2) = δ := by ring
      simpa only [e] using hb
  have hLx (h : Q) (hh : h ∈ W) (y : (E).Left) : ∃ w : (E).Left,
      C.augmentedFirstL hz w = C.augmentedFirstL hz ((C.augmentedJDefect hz hq h).1 y)-B (C.augmentedFirstL hz y) ∧
      ‖w‖ ≤ δ * ‖y‖ := by
    obtain ⟨w,hw,he,hb⟩ := (happrox h hh z (Set.mem_singleton z) inferInstance).2 q inferInstance inferInstance y.val y.property
    refine ⟨⟨w,hw⟩,C.hatEmbed_injective (-s) q ?_,?_⟩
    · rw [map_sub]
      change C.hatEmbed (-s) q w.1 = C.hatEmbed (-s) q ((C.augmentedJDefect hz hq h).1 y).val.1 - C.hatEmbed (-s) q (B y.val.1)
      rw [C.augmentedJDefect_embedL hz hq,C.hatRankDualLin_embed a b (fun i => (hab i).1) (fun i => (hab i).2)]
      exact he
    · change ‖w‖ ≤ δ * ‖y.val‖
      have e : 2 * (δ/2) = δ := by ring
      simpa only [e] using hb
  have happroxK (h : Q) (hh : h ∈ W) := pairedResidualApprox E (fun _ _ => rfl) (fun _ _ => rfl)
    (C.augmentedPair_right_separates hz) (C.augmentedPair_left_separates hz)
    (C.augmentedFirstR hz) (C.augmentedFirstR_injective hz) (C.augmentedFirstL hz) (C.augmentedFirstL_injective hz)
    (C.augmentedBilinearLin (s := s) (p := p) (q := q)) (fun _ _ => rfl)
    (C.augmentedJDefect hz hq h) (C.augmentedJDefect_module hz hq h) A B hAB aR hspan δ hδ.le (hRx h hh) (hLx h hh)
  obtain ⟨K,hK,hKg,hKr,hKl⟩ := happroxK g (mem_of_mem_nhds hW)
  refine ⟨K,hK,W,hW,fun h hh => ?_⟩
  obtain ⟨K',hK',hK'h,hK'r,hK'l⟩ := happroxK h hh
  have he : K' = K := by
    apply Prod.ext <;> apply ContinuousLinearMap.ext
    · intro y
      apply C.augmentedFirstL_injective hz
      rw [hK'l,hKl]
    · intro x
      apply C.augmentedFirstR_injective hz
      rw [hK'r,hKr]
  rwa [he] at hK'h

theorem augmentedJDefect_compact (g : Q) : C.augmentedJDefect hz hq g ∈ (E).compactOperators := by
  apply (E).isClosed_compactOperators.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨K,hK,W,hW,happrox⟩ := C.augmentedJDefect_localApprox hz hq g (ε/2) (half_pos hε)
  refine ⟨K,hK,?_⟩
  rw [dist_eq_norm]
  exact (happrox g (mem_of_mem_nhds hW)).trans_lt (half_lt_self hε)

theorem augmentedJDefect_continuous : Continuous (C.augmentedJDefect hz hq) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,W,hW,happrox⟩ := C.augmentedJDefect_localApprox hz hq g (ε/3) (by positivity)
  filter_upwards [hW] with h hh
  rw [dist_eq_norm]
  calc
    ‖C.augmentedJDefect hz hq h-C.augmentedJDefect hz hq g‖ ≤
      ‖C.augmentedJDefect hz hq h-K‖ + ‖C.augmentedJDefect hz hq g-K‖ := by
        rw [norm_sub_rev (C.augmentedJDefect hz hq g) K]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε/3+ε/3 := add_le_add (happrox h hh) (happrox g (mem_of_mem_nhds hW))
    _ < ε := by linarith

end Bost.Lafforgue.Chart
