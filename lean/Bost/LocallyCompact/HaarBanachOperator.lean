module

public import Bost.LocallyCompact.HaarBanachPair

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure ContinuousLinearMap Filter
open scoped ENNReal
open Bost.Analytic

namespace Bost.Analytic.BanachPair

variable {𝕜 B : Type*} [RCLike 𝕜] [NonUnitalNormedRing B] [NormedSpace 𝕜 B]

structure IsModuleOperator (E : BanachPair 𝕜 B) (T : E.Operator) : Prop where
  left_linear (a : B) (x : E.Left) : T.1 (E.left a x) = E.left a (T.1 x)
  right_linear (a : B) (x : E.Right) : T.2 (E.right a x) = E.right a (T.2 x)
  pairing (x : E.Left) (y : E.Right) : E.pairing (T.1 x) y = E.pairing x (T.2 y)

theorem rankOne_isModuleOperator (E : BanachPair 𝕜 B) (x : E.Right) (y : E.Left) :
    E.IsModuleOperator (E.rankOne x y) where
  left_linear a z := by rw [E.rankOne_left, E.rankOne_left, E.pairing_left, E.left_mul]
  right_linear a z := by rw [E.rankOne_right, E.rankOne_right, E.pairing_right, E.right_mul]
  pairing := E.rankOne_pairing x y

theorem isClosed_isModuleOperator (E : BanachPair 𝕜 B) : IsClosed {T : E.Operator | E.IsModuleOperator T} := by
    have he : {T : E.Operator | E.IsModuleOperator T} =
        {T | ∀ a x, T.1 (E.left a x) = E.left a (T.1 x)} ∩
        {T | ∀ a x, T.2 (E.right a x) = E.right a (T.2 x)} ∩
        {T | ∀ x y, E.pairing (T.1 x) y = E.pairing x (T.2 y)} := by
      ext T
      exact ⟨fun h => ⟨⟨h.left_linear, h.right_linear⟩, h.pairing⟩,
        fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
    rw [he]
    refine (IsClosed.inter ?_ ?_).inter ?_
    · rw [show {T : E.Operator | ∀ a x, T.1 (E.left a x) = E.left a (T.1 x)} =
        ⋂ a : B, ⋂ x : E.Left, {T : E.Operator | T.1 (E.left a x) = E.left a (T.1 x)} from by ext; simp]
      refine isClosed_iInter fun a => isClosed_iInter fun x => isClosed_eq ?_ ?_
      · exact (ContinuousLinearMap.apply 𝕜 _ _).continuous.comp continuous_fst
      · exact (E.left a).continuous.comp ((ContinuousLinearMap.apply 𝕜 _ _).continuous.comp continuous_fst)
    · rw [show {T : E.Operator | ∀ a x, T.2 (E.right a x) = E.right a (T.2 x)} =
        ⋂ a : B, ⋂ x : E.Right, {T : E.Operator | T.2 (E.right a x) = E.right a (T.2 x)} from by ext; simp]
      refine isClosed_iInter fun a => isClosed_iInter fun x => isClosed_eq ?_ ?_
      · exact (ContinuousLinearMap.apply 𝕜 _ _).continuous.comp continuous_snd
      · exact (E.right a).continuous.comp ((ContinuousLinearMap.apply 𝕜 _ _).continuous.comp continuous_snd)
    · rw [show {T : E.Operator | ∀ x y, E.pairing (T.1 x) y = E.pairing x (T.2 y)} =
        ⋂ x : E.Left, ⋂ y : E.Right, {T : E.Operator | E.pairing (T.1 x) y = E.pairing x (T.2 y)} from by ext; simp]
      refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ ?_
      · exact (E.pairing.flip y).continuous.comp ((ContinuousLinearMap.apply 𝕜 _ x).continuous.comp continuous_fst)
      · exact (E.pairing x).continuous.comp ((ContinuousLinearMap.apply 𝕜 _ y).continuous.comp continuous_snd)
theorem compact_isModuleOperator (E : BanachPair 𝕜 B) {T : E.Operator}
    (hT : T ∈ E.compactOperators) : E.IsModuleOperator T := by
  apply closure_minimal _ E.isClosed_isModuleOperator hT
  intro S hS
  induction hS using Submodule.span_induction with
  | mem R hR =>
    obtain ⟨⟨x,y⟩, rfl⟩ := hR
    exact E.rankOne_isModuleOperator x y
  | zero =>
    constructor <;> intro a x <;> simp
  | add R S _ _ hR hS =>
    constructor
    · intro a x
      change R.1 (E.left a x) + S.1 (E.left a x) = E.left a (R.1 x + S.1 x)
      rw [map_add, hR.left_linear, hS.left_linear]
    · intro a x
      change R.2 (E.right a x) + S.2 (E.right a x) = E.right a (R.2 x + S.2 x)
      rw [map_add, hR.right_linear, hS.right_linear]
    · intro x y
      change E.pairing (R.1 x + S.1 x) y = E.pairing x (R.2 y + S.2 y)
      simp only [map_add, _root_.add_apply, hR.pairing, hS.pairing]
  | smul r R _ hR =>
    constructor
    · intro a x
      change r • R.1 (E.left a x) = E.left a (r • R.1 x)
      rw [map_smul, hR.left_linear]
    · intro a x
      change r • R.2 (E.right a x) = E.right a (r • R.2 x)
      rw [map_smul, hR.right_linear]
    · intro x y
      change E.pairing (r • R.1 x) y = E.pairing x (r • R.2 y)
      simp only [map_smul, _root_.smul_apply, hR.pairing]

def composeOperator {E : BanachPair 𝕜 B} (T S : E.Operator) : E.Operator :=
  (S.1 * T.1, T.2 * S.2)

def composeOperatorLeft {E : BanachPair 𝕜 B} (T : E.Operator) : E.Operator →L[𝕜] E.Operator :=
  ((ContinuousLinearMap.mul 𝕜 _).flip T.1).prodMap (ContinuousLinearMap.mul 𝕜 _ T.2)

def composeOperatorRight {E : BanachPair 𝕜 B} (T : E.Operator) : E.Operator →L[𝕜] E.Operator :=
  (ContinuousLinearMap.mul 𝕜 _ T.1).prodMap ((ContinuousLinearMap.mul 𝕜 _).flip T.2)

theorem composeOperator_norm_le {E : BanachPair 𝕜 B} (T S : E.Operator) :
    ‖composeOperator T S‖ ≤ ‖T‖ * ‖S‖ := by
  change max ‖S.1 * T.1‖ ‖T.2 * S.2‖ ≤ max ‖T.1‖ ‖T.2‖ * max ‖S.1‖ ‖S.2‖
  apply max_le
  · refine (norm_mul_le _ _).trans ?_
    rw [mul_comm ‖S.1‖]
    exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_left _ _))
  · exact (norm_mul_le _ _).trans
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (le_trans (norm_nonneg _) (le_max_right _ _)))

theorem compose_isModuleOperator {E : BanachPair 𝕜 B} {T S : E.Operator}
    (hT : E.IsModuleOperator T) (hS : E.IsModuleOperator S) : E.IsModuleOperator (composeOperator T S) where
  left_linear a x := by simp only [composeOperator, mul_apply_eq_comp, hT.left_linear, hS.left_linear]
  right_linear a x := by simp only [composeOperator, mul_apply_eq_comp, hT.right_linear, hS.right_linear]
  pairing x y := by simp only [composeOperator, mul_apply_eq_comp, hT.pairing, hS.pairing]

theorem compose_rankOne_left {E : BanachPair 𝕜 B} {T : E.Operator} (hT : E.IsModuleOperator T)
    (x : E.Right) (y : E.Left) : composeOperator T (E.rankOne x y) = E.rankOne (T.2 x) y := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · change (E.rankOne x y).1 (T.1 z) = _
    rw [E.rankOne_left, E.rankOne_left, hT.pairing]
  · change T.2 ((E.rankOne x y).2 z) = _
    rw [E.rankOne_right, E.rankOne_right, hT.right_linear]

theorem compose_rankOne_right {E : BanachPair 𝕜 B} {T : E.Operator} (hT : E.IsModuleOperator T)
    (x : E.Right) (y : E.Left) : composeOperator (E.rankOne x y) T = E.rankOne x (T.1 y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext <;> intro z
  · change T.1 ((E.rankOne x y).1 z) = _
    rw [E.rankOne_left, E.rankOne_left, hT.left_linear]
  · change (E.rankOne x y).2 (T.2 z) = _
    rw [E.rankOne_right, E.rankOne_right, hT.pairing]

private theorem map_compact_if_rankOne {E : BanachPair 𝕜 B} (F : E.Operator →L[𝕜] E.Operator)
    (hF : ∀ x y, F (E.rankOne x y) ∈ E.compactOperators) {T : E.Operator} (hT : T ∈ E.compactOperators) :
    F T ∈ E.compactOperators := by
  apply (closure_minimal _ (E.isClosed_compactOperators.preimage F.continuous)) hT
  intro z hz
  change z ∈ Submodule.span 𝕜 (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) at hz
  change F z ∈ E.compactOperators
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x,y⟩, rfl⟩ := hz
    exact hF x y
  | zero => rw [map_zero]; exact E.compactOperators.zero_mem
  | add T S _ _ hT hS => rw [map_add]; exact E.compactOperators.add_mem hT hS
  | smul a T _ hT => rw [map_smul]; exact E.compactOperators.smul_mem a hT

theorem compose_compact_left {E : BanachPair 𝕜 B} {T S : E.Operator} (hT : E.IsModuleOperator T)
    (hS : S ∈ E.compactOperators) : composeOperator T S ∈ E.compactOperators := by
  let F := composeOperatorLeft T
  refine map_compact_if_rankOne F (fun x y => ?_) hS
  change composeOperator T (E.rankOne x y) ∈ E.compactOperators
  rw [compose_rankOne_left hT]
  exact E.rankOne_mem_compact (T.2 x) y

theorem compose_compact_right {E : BanachPair 𝕜 B} {T S : E.Operator} (hT : E.IsModuleOperator T)
    (hS : S ∈ E.compactOperators) : composeOperator S T ∈ E.compactOperators := by
  let F := composeOperatorRight T
  refine map_compact_if_rankOne F (fun x y => ?_) hS
  change composeOperator (E.rankOne x y) T ∈ E.compactOperators
  rw [compose_rankOne_right hT]
  exact E.rankOne_mem_compact x (T.1 y)

end Bost.Analytic.BanachPair

namespace Bost.LocallyCompact

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [NormedSpace ℝ B] [CompleteSpace B]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [IsScalarTower ℝ 𝕜 B]
    [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]
    (β : IsometricAction 𝕜 G B) [β.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ] (L : ContinuousLength G)
    (E : BanachPair 𝕜 B)
    [NormedSpace ℝ E.Left] [NormedSpace ℝ E.Right] [IsScalarTower ℝ 𝕜 E.Left] [IsScalarTower ℝ 𝕜 E.Right]

def haarDescendedBanachOperator (T : E.Operator) : (haarDescendedBanachPair β μ L E).Operator :=
  (T.1.compLpL 1 μ, T.2.compLpL 1 μ)

theorem haarDescendedBanachOperator_norm_le (T : E.Operator) :
    ‖haarDescendedBanachOperator β μ L E T‖ ≤ ‖T‖ := by
  change max ‖T.1.compLpL 1 μ‖ ‖T.2.compLpL 1 μ‖ ≤ max ‖T.1‖ ‖T.2‖
  exact max_le_max T.1.norm_compLpL_le T.2.norm_compLpL_le

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem compLpL_mul_oneExponent {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (R S : V →L[𝕜] V) :
    (R * S).compLpL 1 μ = R.compLpL 1 μ * S.compLpL 1 μ := by
  ext1 f
  apply Lp.ext
  change (R * S).compLp f =ᵐ[μ] R.compLp (S.compLp f)
  filter_upwards [(R * S).coeFn_compLp' f, R.coeFn_compLp' (S.compLp f), S.coeFn_compLp' f] with g h₁ h₂ h₃
  rw [h₁, h₂, h₃, mul_apply_eq_comp]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem compLpL_sub_oneExponent {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    (R S : V →L[𝕜] V) :
    (R - S).compLpL 1 μ = R.compLpL 1 μ - S.compLpL 1 μ := by
  ext1 f
  rw [_root_.sub_apply]
  apply Lp.ext
  change ⇑((R - S).compLp f : Lp V 1 μ) =ᵐ[μ] ⇑(R.compLp f - S.compLp f : Lp V 1 μ)
  filter_upwards [(R - S).coeFn_compLp' f, R.coeFn_compLp' f, S.coeFn_compLp' f,
    Lp.coeFn_sub (R.compLp f) (S.compLp f)] with g h₁ h₂ h₃ h₄
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃, _root_.sub_apply]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [SFinite μ] in
private theorem compLpL_id_oneExponent (V : Type*) [NormedAddCommGroup V] [NormedSpace 𝕜 V] :
    (ContinuousLinearMap.id 𝕜 V).compLpL 1 μ = ContinuousLinearMap.id 𝕜 (Lp V 1 μ) := by
  ext1 f
  exact Lp.ext ((ContinuousLinearMap.id 𝕜 V).coeFn_compLp' f)

theorem haarDescendedBanachOperator_compose (T S : E.Operator) :
    haarDescendedBanachOperator β μ L E (BanachPair.composeOperator T S) =
      BanachPair.composeOperator (haarDescendedBanachOperator β μ L E T) (haarDescendedBanachOperator β μ L E S) := by
  apply Prod.ext
  · exact compLpL_mul_oneExponent μ S.1 T.1
  · exact compLpL_mul_oneExponent μ T.2 S.2

theorem haarDescendedBanachOperator_sub (T S : E.Operator) :
    haarDescendedBanachOperator β μ L E (T - S) =
      haarDescendedBanachOperator β μ L E T - haarDescendedBanachOperator β μ L E S := by
  apply Prod.ext
  · exact compLpL_sub_oneExponent μ T.1 S.1
  · exact compLpL_sub_oneExponent μ T.2 S.2

theorem haarDescendedBanachOperator_id :
    haarDescendedBanachOperator β μ L E (ContinuousLinearMap.id 𝕜 E.Left, ContinuousLinearMap.id 𝕜 E.Right) =
      (ContinuousLinearMap.id 𝕜 (Lp E.Left 1 μ), ContinuousLinearMap.id 𝕜 (Lp E.Right 1 μ)) := by
  apply Prod.ext
  · exact compLpL_id_oneExponent μ E.Left
  · exact compLpL_id_oneExponent μ E.Right

theorem haarDescendedBanachOperator_isModuleOperator {T : E.Operator} (hT : E.IsModuleOperator T) :
    (haarDescendedBanachPair β μ L E).IsModuleOperator (haarDescendedBanachOperator β μ L E T) := by
  have hId (a : Lp B 1 μ) : (ContinuousLinearMap.id 𝕜 B).compLpL 1 μ a = a :=
    Lp.ext ((ContinuousLinearMap.id 𝕜 B).coeFn_compLp' a)
  constructor
  · intro a x
    let F := haarLeftKernel β E
    let a' : Lp B 1 μ := a
    change T.1.compLpL 1 μ (F.convolution μ L a' x) = F.convolution μ L a' (T.1.compLpL 1 μ x)
    have h (g k : G) (a : B) (x : E.Left) : T.1 (F.action (g, k) a x) =
        F.action (g, k) (ContinuousLinearMap.id 𝕜 B a) (T.1 x) :=
      hT.left_linear (β (g * k)⁻¹ a) x
    simpa only [hId] using F.convolution_intertwine μ L (ContinuousLinearMap.id 𝕜 B) T.1 T.1 h a' x
  · intro a x
    let F := haarRightKernel β E
    let a' : Lp B 1 μ := a
    change T.2.compLpL 1 μ (F.convolution μ L x a') = F.convolution μ L (T.2.compLpL 1 μ x) a'
    have h (g k : G) (x : E.Right) (a : B) : T.2 (F.action (g, k) x a) =
        F.action (g, k) (T.2 x) (ContinuousLinearMap.id 𝕜 B a) :=
      hT.right_linear (β g a) x
    simpa only [hId] using F.convolution_intertwine μ L T.2 (ContinuousLinearMap.id 𝕜 B) T.2 h x a'
  · intro x y
    let F := haarPairKernel β E
    change F.convolution μ L (T.1.compLpL 1 μ x) y = F.convolution μ L x (T.2.compLpL 1 μ y)
    exact F.convolution_interchange μ L T.1 T.2 (fun g k x y => congrArg (β g) (hT.pairing x y)) x y

end Bost.LocallyCompact
