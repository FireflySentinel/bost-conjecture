module

public import Bost.Lafforgue.Homotopy.Path
public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

noncomputable section
open scoped unitInterval ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Actions

variable {G V : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}
  [NormedAddCommGroup V] [NormedSpace ℂ V]

def mkWeightedAction (f : G → (V →L[ℂ] V)) (h₁ : f 1 = 1) (hmul : ∀ g h, f (g * h) = f g * f h)
    (hcont : ∀ v, Continuous fun g => f g v) (hgrowth : ∀ g v, ‖f g v‖ ≤ L.weight g * ‖v‖) :
    WeightedAction (𝕜 := ℂ) L V where
  action :=
    { toFun := fun g => ContinuousLinearEquiv.equivOfInverse (f g) (f g⁻¹)
        (fun v => by
          change (f g⁻¹ * f g) v = v
          rw [← hmul, inv_mul_cancel, h₁]
          rfl)
        (fun v => by
          change (f g * f g⁻¹) v = v
          rw [← hmul, mul_inv_cancel, h₁]
          rfl)
      map_one' := ContinuousLinearEquiv.ext (by
        funext v
        change f 1 v = v
        rw [h₁]
        rfl)
      map_mul' := fun g h => ContinuousLinearEquiv.ext (by
        funext v
        change f (g * h) v = f g (f h v)
        rw [hmul]
        rfl) }
  continuous_orbit := hcont
  growth := hgrowth

@[simp] theorem mkWeightedAction_apply (f : G → (V →L[ℂ] V)) (h₁ : f 1 = 1)
    (hmul : ∀ g h, f (g * h) = f g * f h) (hcont : ∀ v, Continuous fun g => f g v)
    (hgrowth : ∀ g v, ‖f g v‖ ≤ L.weight g * ‖v‖) (g : G) (v : V) :
    (mkWeightedAction f h₁ hmul hcont hgrowth).action g v = f g v := rfl

end Actions

section L1

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℂ X₂]

def l1Equiv (X₁ X₂ : Type*) [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] : WithLp 1 (X₁ × X₂) ≃L[ℂ] X₁ × X₂ :=
  WithLp.prodContinuousLinearEquiv 1 ℂ X₁ X₂

theorem l1_ext {ξ ζ : WithLp 1 (X₁ × X₂)} (h₁ : ξ.fst = ζ.fst) (h₂ : ξ.snd = ζ.snd) : ξ = ζ :=
  (l1Equiv X₁ X₂).injective (Prod.ext h₁ h₂)

omit [NormedSpace ℂ X₁] [NormedSpace ℂ X₂] in
theorem l1_norm (ξ : WithLp 1 (X₁ × X₂)) : ‖ξ‖ = ‖ξ.fst‖ + ‖ξ.snd‖ := WithLp.prod_norm_eq_of_L1 ξ

def l1Map : ((X₁ →L[ℂ] X₁) × (X₂ →L[ℂ] X₂)) →L[ℂ] (WithLp 1 (X₁ × X₂) →L[ℂ] WithLp 1 (X₁ × X₂)) :=
  (((l1Equiv X₁ X₂).symm.arrowCongr (l1Equiv X₁ X₂).symm : (X₁ × X₂ →L[ℂ] X₁ × X₂) ≃L[ℂ] _) :
    (X₁ × X₂ →L[ℂ] X₁ × X₂) →L[ℂ] _).comp (ContinuousLinearMap.prodMapL ℂ X₁ X₁ X₂ X₂)

@[simp] theorem l1Map_fst (T : (X₁ →L[ℂ] X₁) × (X₂ →L[ℂ] X₂)) (ξ : WithLp 1 (X₁ × X₂)) :
    (l1Map T ξ).fst = T.1 ξ.fst := rfl

@[simp] theorem l1Map_snd (T : (X₁ →L[ℂ] X₁) × (X₂ →L[ℂ] X₂)) (ξ : WithLp 1 (X₁ × X₂)) :
    (l1Map T ξ).snd = T.2 ξ.snd := rfl

theorem norm_l1Map_le (T : (X₁ →L[ℂ] X₁) × (X₂ →L[ℂ] X₂)) : ‖l1Map T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ => by
    rw [l1_norm, l1_norm, l1Map_fst, l1Map_snd, mul_add]
    exact add_le_add ((T.1.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_fst_le T) (norm_nonneg _)))
      ((T.2.le_opNorm _).trans (mul_le_mul_of_nonneg_right (norm_snd_le T) (norm_nonneg _)))

theorem norm_prodMap_le (T : (X₁ →L[ℂ] X₁) × (X₂ →L[ℂ] X₂)) :
    ‖ContinuousLinearMap.prodMapL ℂ X₁ X₁ X₂ X₂ T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun y => by
    refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
    · exact (T.1.le_opNorm _).trans (mul_le_mul (norm_fst_le T) (norm_fst_le y) (norm_nonneg _) (norm_nonneg _))
    · exact (T.2.le_opNorm _).trans (mul_le_mul (norm_snd_le T) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _))

def l1Inl : X₁ →L[ℂ] WithLp 1 (X₁ × X₂) :=
  ((l1Equiv X₁ X₂).symm : X₁ × X₂ →L[ℂ] WithLp 1 (X₁ × X₂)).comp (ContinuousLinearMap.inl ℂ X₁ X₂)

def l1Inr : X₂ →L[ℂ] WithLp 1 (X₁ × X₂) :=
  ((l1Equiv X₁ X₂).symm : X₁ × X₂ →L[ℂ] WithLp 1 (X₁ × X₂)).comp (ContinuousLinearMap.inr ℂ X₁ X₂)

@[simp] theorem l1Inl_fst (v : X₁) : (l1Inl v : WithLp 1 (X₁ × X₂)).fst = v := rfl

@[simp] theorem l1Inl_snd (v : X₁) : (l1Inl v : WithLp 1 (X₁ × X₂)).snd = 0 := rfl

@[simp] theorem l1Inr_fst (v : X₂) : (l1Inr v : WithLp 1 (X₁ × X₂)).fst = 0 := rfl

@[simp] theorem l1Inr_snd (v : X₂) : (l1Inr v : WithLp 1 (X₁ × X₂)).snd = v := rfl

theorem l1_eq_inl_add_inr (ξ : WithLp 1 (X₁ × X₂)) : ξ = l1Inl ξ.fst + l1Inr ξ.snd :=
  l1_ext (by simp) (by simp)

variable {G : Type*} [Group G] [TopologicalSpace G] {L : ContinuousLength G}

def supAction (U : WeightedAction (𝕜 := ℂ) L X₁) (U' : WeightedAction (𝕜 := ℂ) L X₂) :
    WeightedAction (𝕜 := ℂ) L (X₁ × X₂) :=
  mkWeightedAction (fun g => ContinuousLinearMap.prodMapL ℂ X₁ X₁ X₂ X₂ ((U.action g : X₁ →L[ℂ] X₁),
      (U'.action g : X₂ →L[ℂ] X₂)))
    (ContinuousLinearMap.ext fun y => Prod.ext (by simp) (by simp))
    (fun g h => ContinuousLinearMap.ext fun y => Prod.ext (by simp [map_mul]) (by simp [map_mul]))
    (fun y => (U.continuous_orbit y.1).prodMk (U'.continuous_orbit y.2))
    (fun g y => norm_prod_le_iff.mpr
      ⟨(U.growth g y.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (Real.exp_pos _).le),
        (U'.growth g y.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (Real.exp_pos _).le)⟩)

def l1Action (U : WeightedAction (𝕜 := ℂ) L X₁) (U' : WeightedAction (𝕜 := ℂ) L X₂) :
    WeightedAction (𝕜 := ℂ) L (WithLp 1 (X₁ × X₂)) :=
  mkWeightedAction (fun g => l1Map ((U.action g : X₁ →L[ℂ] X₁), (U'.action g : X₂ →L[ℂ] X₂)))
    (ContinuousLinearMap.ext fun ξ => l1_ext (by simp) (by simp))
    (fun g h => ContinuousLinearMap.ext fun ξ => l1_ext (by simp [map_mul]) (by simp [map_mul]))
    (fun ξ => (l1Equiv X₁ X₂).symm.continuous.comp
      ((U.continuous_orbit ξ.fst).prodMk (U'.continuous_orbit ξ.snd)))
    (fun g ξ => by
      rw [l1_norm, l1_norm, l1Map_fst, l1Map_snd, mul_add]
      exact add_le_add (U.growth g _) (U'.growth g _))

@[simp] theorem l1Action_fst (U : WeightedAction (𝕜 := ℂ) L X₁) (U' : WeightedAction (𝕜 := ℂ) L X₂) (g : G)
    (ξ : WithLp 1 (X₁ × X₂)) : ((l1Action U U').action g ξ).fst = U.action g ξ.fst := rfl

@[simp] theorem l1Action_snd (U : WeightedAction (𝕜 := ℂ) L X₁) (U' : WeightedAction (𝕜 := ℂ) L X₂) (g : G)
    (ξ : WithLp 1 (X₁ × X₂)) : ((l1Action U U').action g ξ).snd = U'.action g ξ.snd := rfl

def l1Left {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (f : A →L[ℂ] X₁ →L[ℂ] X₁)
    (f' : A →L[ℂ] X₂ →L[ℂ] X₂) : A →L[ℂ] WithLp 1 (X₁ × X₂) →L[ℂ] WithLp 1 (X₁ × X₂) :=
  l1Map.comp (f.prod f')

@[simp] theorem l1Left_fst {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (f : A →L[ℂ] X₁ →L[ℂ] X₁)
    (f' : A →L[ℂ] X₂ →L[ℂ] X₂) (a : A) (ξ : WithLp 1 (X₁ × X₂)) : (l1Left f f' a ξ).fst = f a ξ.fst := rfl

@[simp] theorem l1Left_snd {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] (f : A →L[ℂ] X₁ →L[ℂ] X₁)
    (f' : A →L[ℂ] X₂ →L[ℂ] X₂) (a : A) (ξ : WithLp 1 (X₁ × X₂)) : (l1Left f f' a ξ).snd = f' a ξ.snd := rfl

end L1

section Pair

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B]

def sumPair (E F : BanachPair.{0, _, w, w} ℂ B) : BanachPair.{0, _, w, w} ℂ B where
  Left := WithLp 1 (E.Left × F.Left)
  Right := E.Right × F.Right
  left := l1Left E.left F.left
  right := (ContinuousLinearMap.prodMapL ℂ _ _ _ _).comp (E.right.prod F.right)
  pairing := E.pairing.bilinearComp (WithLp.fstL 1 ℂ E.Left F.Left) (ContinuousLinearMap.fst ℂ _ _) +
    F.pairing.bilinearComp (WithLp.sndL 1 ℂ E.Left F.Left) (ContinuousLinearMap.snd ℂ _ _)
  left_mul a b x := l1_ext (E.left_mul a b x.fst) (F.left_mul a b x.snd)
  right_mul a b x := Prod.ext (E.right_mul a b x.1) (F.right_mul a b x.2)
  pairing_left a x y := by
    change E.pairing (E.left a x.fst) y.1 + F.pairing (F.left a x.snd) y.2 =
      a * (E.pairing x.fst y.1 + F.pairing x.snd y.2)
    rw [E.pairing_left, F.pairing_left, mul_add]
  pairing_right a x y := by
    change E.pairing x.fst (E.right a y.1) + F.pairing x.snd (F.right a y.2) =
      (E.pairing x.fst y.1 + F.pairing x.snd y.2) * a
    rw [E.pairing_right, F.pairing_right, add_mul]
  pairing_bound x y := by
    change ‖E.pairing x.fst y.1 + F.pairing x.snd y.2‖ ≤ ‖x‖ * ‖y‖
    rw [l1_norm x]
    calc ‖E.pairing x.fst y.1 + F.pairing x.snd y.2‖
        ≤ ‖E.pairing x.fst y.1‖ + ‖F.pairing x.snd y.2‖ := norm_add_le _ _
      _ ≤ ‖x.fst‖ * ‖y.1‖ + ‖x.snd‖ * ‖y.2‖ := add_le_add (E.pairing_bound _ _) (F.pairing_bound _ _)
      _ ≤ ‖x.fst‖ * ‖y‖ + ‖x.snd‖ * ‖y‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le y) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg _))
      _ = (‖x.fst‖ + ‖x.snd‖) * ‖y‖ := by ring

variable {E F : BanachPair.{0, _, w, w} ℂ B}

def sumOpL : E.Operator × F.Operator →L[ℂ]
    (WithLp 1 (E.Left × F.Left) →L[ℂ] WithLp 1 (E.Left × F.Left)) ×
      (E.Right × F.Right →L[ℂ] E.Right × F.Right) :=
  (l1Map.comp ((ContinuousLinearMap.fst ℂ _ _).prodMap (ContinuousLinearMap.fst ℂ _ _))).prod
    ((ContinuousLinearMap.prodMapL ℂ _ _ _ _).comp
      ((ContinuousLinearMap.snd ℂ _ _).prodMap (ContinuousLinearMap.snd ℂ _ _)))

def sumOp (T : E.Operator) (S : F.Operator) : (sumPair E F).Operator := sumOpL (T, S)

@[simp] theorem sumOp_left_fst (T : E.Operator) (S : F.Operator) (ξ : WithLp 1 (E.Left × F.Left)) :
    ((sumOp T S).1 ξ : WithLp 1 (E.Left × F.Left)).fst = T.1 ξ.fst := rfl

@[simp] theorem sumOp_left_snd (T : E.Operator) (S : F.Operator) (ξ : WithLp 1 (E.Left × F.Left)) :
    ((sumOp T S).1 ξ : WithLp 1 (E.Left × F.Left)).snd = S.1 ξ.snd := rfl

@[simp] theorem sumOp_right (T : E.Operator) (S : F.Operator) (y : E.Right × F.Right) :
    ((sumOp T S).2 y : E.Right × F.Right) = (T.2 y.1, S.2 y.2) := rfl

theorem sumPair_operator_ext {P Q : (WithLp 1 (E.Left × F.Left) →L[ℂ] WithLp 1 (E.Left × F.Left)) ×
      (E.Right × F.Right →L[ℂ] E.Right × F.Right)}
    (h₁ : ∀ ξ, (P.1 ξ).fst = (Q.1 ξ).fst) (h₂ : ∀ ξ, (P.1 ξ).snd = (Q.1 ξ).snd)
    (h₃ : ∀ y, (P.2 y).1 = (Q.2 y).1) (h₄ : ∀ y, (P.2 y).2 = (Q.2 y).2) : P = Q :=
  Prod.ext (ContinuousLinearMap.ext fun ξ => l1_ext (h₁ ξ) (h₂ ξ))
    (ContinuousLinearMap.ext fun y => Prod.ext (h₃ y) (h₄ y))

theorem compose_sumOp (T T' : E.Operator) (S S' : F.Operator) :
    composeOperator (sumOp T S) (sumOp T' S') = sumOp (composeOperator T T') (composeOperator S S') :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem sumOp_add (T T' : E.Operator) (S S' : F.Operator) :
    sumOp (T + T') (S + S') = sumOp T S + sumOp T' S' := by
  change sumOpL ((T, S) + (T', S')) = _
  rw [map_add]
  rfl

theorem sumOp_sub (T T' : E.Operator) (S S' : F.Operator) :
    sumOp (T - T') (S - S') = sumOp T S - sumOp T' S' := by
  change sumOpL ((T, S) - (T', S')) = _
  rw [map_sub]
  rfl

theorem sumOp_neg (T : E.Operator) (S : F.Operator) : sumOp (-T) (-S) = -sumOp T S := by
  change sumOpL (-(T, S)) = _
  rw [map_neg]
  rfl

theorem sumOp_smul (c : ℂ) (T : E.Operator) (S : F.Operator) : sumOp (c • T) (c • S) = c • sumOp T S := by
  change sumOpL (c • (T, S)) = _
  rw [map_smul]
  rfl

theorem sumOp_zero : sumOp (0 : E.Operator) (0 : F.Operator) = 0 :=
  map_zero sumOpL

theorem sumOp_id : sumOp (operatorId E) (operatorId F) = operatorId (sumPair E F) :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem sumOp_isModuleOperator {T : E.Operator} {S : F.Operator} (hT : E.IsModuleOperator T)
    (hS : F.IsModuleOperator S) : (sumPair E F).IsModuleOperator (sumOp T S) where
  left_linear b ξ := l1_ext (hT.left_linear b ξ.fst) (hS.left_linear b ξ.snd)
  right_linear b y := Prod.ext (hT.right_linear b y.1) (hS.right_linear b y.2)
  pairing ξ y := by
    change E.pairing (T.1 ξ.fst) y.1 + F.pairing (S.1 ξ.snd) y.2 =
      E.pairing ξ.fst (T.2 y.1) + F.pairing ξ.snd (S.2 y.2)
    rw [hT.pairing, hS.pairing]

theorem sumOp_rankOne_left (x : E.Right) (y : E.Left) :
    sumOp (E.rankOne x y) (0 : F.Operator) =
      (sumPair E F).rankOne ((x, 0) : E.Right × F.Right) (l1Inl y) := by
  apply sumPair_operator_ext
  · intro ξ
    change E.left (E.pairing ξ.fst x) y = E.left (E.pairing ξ.fst x + F.pairing ξ.snd 0) y
    rw [map_zero, add_zero]
  · intro ξ
    change (0 : F.Left) = F.left (E.pairing ξ.fst x + F.pairing ξ.snd 0) 0
    rw [map_zero]
  · intro z
    change E.right (E.pairing y z.1) x = E.right (E.pairing y z.1 + F.pairing 0 z.2) x
    rw [map_zero, zero_apply, add_zero]
  · intro z
    change (0 : F.Right) = F.right (E.pairing y z.1 + F.pairing 0 z.2) 0
    rw [map_zero]

theorem sumOp_rankOne_right (x : F.Right) (y : F.Left) :
    sumOp (0 : E.Operator) (F.rankOne x y) =
      (sumPair E F).rankOne ((0, x) : E.Right × F.Right) (l1Inr y) := by
  apply sumPair_operator_ext
  · intro ξ
    change (0 : E.Left) = E.left (E.pairing ξ.fst 0 + F.pairing ξ.snd x) 0
    rw [map_zero]
  · intro ξ
    change F.left (F.pairing ξ.snd x) y = F.left (E.pairing ξ.fst 0 + F.pairing ξ.snd x) y
    rw [map_zero, zero_add]
  · intro z
    change (0 : E.Right) = E.right (E.pairing 0 z.1 + F.pairing y z.2) 0
    rw [map_zero]
  · intro z
    change F.right (F.pairing y z.2) x = F.right (E.pairing 0 z.1 + F.pairing y z.2) x
    rw [map_zero, zero_apply, zero_add]

theorem sumOp_mem_compact {T : E.Operator} {S : F.Operator} (hT : T ∈ E.compactOperators)
    (hS : S ∈ F.compactOperators) : sumOp T S ∈ (sumPair E F).compactOperators := by
  have hl : ∀ T ∈ E.compactOperators, sumOp T (0 : F.Operator) ∈ (sumPair E F).compactOperators := by
    let Φ : E.Operator →L[ℂ] (sumPair E F).Operator :=
      sumOpL.comp (ContinuousLinearMap.inl ℂ E.Operator F.Operator)
    have hspan : Submodule.span ℂ (Set.range fun p : E.Right × E.Left => E.rankOne p.1 p.2) ≤
        (sumPair E F).compactOperators.comap (Φ : E.Operator →ₗ[ℂ] (sumPair E F).Operator) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      change sumOp (E.rankOne x y) 0 ∈ (sumPair E F).compactOperators
      rw [sumOp_rankOne_left]
      exact (sumPair E F).rankOne_mem_compact _ _
    exact fun T hT => Submodule.topologicalClosure_minimal _ hspan
      ((sumPair E F).isClosed_compactOperators.preimage Φ.continuous) hT
  have hr : ∀ S ∈ F.compactOperators, sumOp (0 : E.Operator) S ∈ (sumPair E F).compactOperators := by
    let Φ : F.Operator →L[ℂ] (sumPair E F).Operator :=
      sumOpL.comp (ContinuousLinearMap.inr ℂ E.Operator F.Operator)
    have hspan : Submodule.span ℂ (Set.range fun p : F.Right × F.Left => F.rankOne p.1 p.2) ≤
        (sumPair E F).compactOperators.comap (Φ : F.Operator →ₗ[ℂ] (sumPair E F).Operator) := by
      rw [Submodule.span_le]
      rintro _ ⟨⟨x, y⟩, rfl⟩
      change sumOp 0 (F.rankOne x y) ∈ (sumPair E F).compactOperators
      rw [sumOp_rankOne_right]
      exact (sumPair E F).rankOne_mem_compact _ _
    exact fun S hS => Submodule.topologicalClosure_minimal _ hspan
      ((sumPair E F).isClosed_compactOperators.preimage Φ.continuous) hS
  have h : sumOp T S = sumOp T 0 + sumOp 0 S := by
    rw [← sumOp_add, add_zero, zero_add]
  rw [h]
  exact Submodule.add_mem _ (hl T hT) (hr S hS)

theorem dense_leftSpan_sum (hE : Dense (leftSpan E Set.univ : Set E.Left))
    (hF : Dense (leftSpan F Set.univ : Set F.Left)) :
    Dense (leftSpan (sumPair E F) Set.univ : Set (sumPair E F).Left) := by
  have hinl : leftSpan E Set.univ ≤ (leftSpan (sumPair E F) Set.univ).comap
      (l1Inl : E.Left →L[ℂ] WithLp 1 (E.Left × F.Left)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, -, y, rfl⟩
    refine Submodule.subset_span ⟨b, Set.mem_univ _, l1Inl y, ?_⟩
    exact l1_ext rfl (map_zero (F.left b))
  have hinr : leftSpan F Set.univ ≤ (leftSpan (sumPair E F) Set.univ).comap
      (l1Inr : F.Left →L[ℂ] WithLp 1 (E.Left × F.Left)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, -, y, rfl⟩
    refine Submodule.subset_span ⟨b, Set.mem_univ _, l1Inr y, ?_⟩
    exact l1_ext (map_zero (E.left b)) rfl
  have hd : Dense (((l1Equiv E.Left F.Left).symm : E.Left × F.Left → WithLp 1 (E.Left × F.Left)) ''
      ((leftSpan E Set.univ : Set E.Left) ×ˢ (leftSpan F Set.univ : Set F.Left))) :=
    (l1Equiv E.Left F.Left).symm.surjective.denseRange.dense_image
      (l1Equiv E.Left F.Left).symm.continuous (hE.prod hF)
  refine hd.mono ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  rw [l1_eq_inl_add_inr ((l1Equiv E.Left F.Left).symm (u, v))]
  exact Submodule.add_mem _ (hinl hu) (hinr hv)

theorem dense_rightSpan_sum (hE : Dense (rightSpan E Set.univ : Set E.Right))
    (hF : Dense (rightSpan F Set.univ : Set F.Right)) :
    Dense (rightSpan (sumPair E F) Set.univ : Set (sumPair E F).Right) := by
  have hinl : rightSpan E Set.univ ≤ (rightSpan (sumPair E F) Set.univ).comap
      (ContinuousLinearMap.inl ℂ E.Right F.Right).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, -, y, rfl⟩
    refine Submodule.subset_span ⟨b, Set.mem_univ _, ((y, 0) : E.Right × F.Right), ?_⟩
    exact Prod.ext rfl (map_zero (F.right b))
  have hinr : rightSpan F Set.univ ≤ (rightSpan (sumPair E F) Set.univ).comap
      (ContinuousLinearMap.inr ℂ E.Right F.Right).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b, -, y, rfl⟩
    refine Submodule.subset_span ⟨b, Set.mem_univ _, ((0, y) : E.Right × F.Right), ?_⟩
    exact Prod.ext (map_zero (E.right b)) rfl
  refine (hE.prod hF).mono ?_
  rintro ⟨u, v⟩ ⟨hu, hv⟩
  have h : ((u, v) : E.Right × F.Right) = (u, 0) + (0, v) := by simp
  change ((u, v) : E.Right × F.Right) ∈ rightSpan (sumPair E F) Set.univ
  rw [h]
  exact Submodule.add_mem _ (hinl hu) (hinr hv)

end Pair

section Covariance

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}
  {E F : BanachPair.{0, _, w, w} ℂ B}

def sumPairAction (U : WeightedBanachPairAction L E β.toMonoidHom)
    (U' : WeightedBanachPairAction L F β.toMonoidHom) :
    WeightedBanachPairAction L (sumPair E F) β.toMonoidHom where
  leftAction := l1Action U.leftAction U'.leftAction
  rightAction := supAction U.rightAction U'.rightAction
  left_compatible g a ξ := l1_ext (U.left_compatible g a ξ.fst) (U'.left_compatible g a ξ.snd)
  right_compatible g a y := Prod.ext (U.right_compatible g a y.1) (U'.right_compatible g a y.2)
  pairing_compatible g ξ y := by
    change E.pairing (U.leftAction.action g ξ.fst) (U.rightAction.action g y.1) +
      F.pairing (U'.leftAction.action g ξ.snd) (U'.rightAction.action g y.2) =
      β.toMonoidHom g (E.pairing ξ.fst y.1 + F.pairing ξ.snd y.2)
    rw [U.pairing_compatible, U'.pairing_compatible, map_add]

theorem sumPairAction_left (U : WeightedBanachPairAction L E β.toMonoidHom)
    (U' : WeightedBanachPairAction L F β.toMonoidHom) :
    (sumPairAction U U').leftAction = l1Action U.leftAction U'.leftAction := rfl

def sumRepresentation (P : A →ₙₐ[ℂ] (E.Right →L[ℂ] E.Right)) (Q : A →ₙₐ[ℂ] (F.Right →L[ℂ] F.Right)) :
    A →ₙₐ[ℂ] (E.Right × F.Right →L[ℂ] E.Right × F.Right) where
  toFun a := ContinuousLinearMap.prodMapL ℂ _ _ _ _ (P a, Q a)
  map_smul' c a := ContinuousLinearMap.ext fun y => Prod.ext (by simp) (by simp)
  map_zero' := ContinuousLinearMap.ext fun y => Prod.ext (by simp) (by simp)
  map_add' a b := ContinuousLinearMap.ext fun y => Prod.ext (by simp) (by simp)
  map_mul' a b := ContinuousLinearMap.ext fun y => Prod.ext (by simp) (by simp)

theorem sum_isModuleOperator {T₁ : E.Left →L[ℂ] E.Left} {T₂ : E.Right →L[ℂ] E.Right}
    {S₁ : F.Left →L[ℂ] F.Left} {S₂ : F.Right →L[ℂ] F.Right} (hT : E.IsModuleOperator (T₁, T₂))
    (hS : F.IsModuleOperator (S₁, S₂)) :
    (sumPair E F).IsModuleOperator (l1Map (T₁, S₁), ContinuousLinearMap.prodMapL ℂ _ _ _ _ (T₂, S₂)) where
  left_linear b ξ := l1_ext (hT.left_linear b ξ.fst) (hS.left_linear b ξ.snd)
  right_linear b y := Prod.ext (hT.right_linear b y.1) (hS.right_linear b y.2)
  pairing ξ y := by
    change E.pairing (T₁ ξ.fst) y.1 + F.pairing (S₁ ξ.snd) y.2 = E.pairing ξ.fst (T₂ y.1) + F.pairing ξ.snd (S₂ y.2)
    rw [hT.pairing, hS.pairing]

def sumCovariance (P : WeightedPairedCovariance α β L E) (Q : WeightedPairedCovariance α β L F) :
    WeightedPairedCovariance α β L (sumPair E F) where
  group := sumPairAction P.group Q.group
  right :=
    { action := supAction P.right.action Q.right.action
      representation := sumRepresentation P.right.representation Q.right.representation
      representation_bound := fun a => (norm_prodMap_le _).trans
        (norm_prod_le_iff.mpr ⟨P.right.representation_bound a, Q.right.representation_bound a⟩)
      covariant := fun g a y => Prod.ext (P.right.covariant g a y.1) (Q.right.covariant g a y.2) }
  right_group := by
    change supAction P.right.action Q.right.action = supAction P.group.rightAction Q.group.rightAction
    rw [P.right_group, Q.right_group]
  left := l1Left P.left Q.left
  left_bound a := (norm_l1Map_le _).trans (norm_prod_le_iff.mpr ⟨P.left_bound a, Q.left_bound a⟩)
  left_mul a b ξ := l1_ext (P.left_mul a b ξ.fst) (Q.left_mul a b ξ.snd)
  left_covariance g a ξ := l1_ext (P.left_covariance g a ξ.fst) (Q.left_covariance g a ξ.snd)
  module_operator a := sum_isModuleOperator (P.module_operator a) (Q.module_operator a)

theorem sumCovariance_source (P : WeightedPairedCovariance α β L E)
    (Q : WeightedPairedCovariance α β L F) (a : A) :
    (sumCovariance P Q).sourceOperator a = sumOp (P.sourceOperator a) (Q.sourceOperator a) :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem sumCovariance_translate (P : WeightedPairedCovariance α β L E)
    (Q : WeightedPairedCovariance α β L F) (g : G) (T : E.Operator) (S : F.Operator) :
    (sumCovariance P Q).group.translate g (sumOp T S) =
      sumOp (P.group.translate g T) (Q.group.translate g S) :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

end Covariance

section Cycle

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

def BanachCycle.sum (x y : BanachCycle.{w} α β L) : BanachCycle.{w} α β L where
  E := sumPair x.E y.E
  cov := sumCovariance x.cov y.cov
  dense_left := dense_leftSpan_sum x.dense_left y.dense_left
  dense_right := dense_rightSpan_sum x.dense_right y.dense_right
  grading := sumOp x.grading y.grading
  grading_module := sumOp_isModuleOperator x.grading_module y.grading_module
  grading_sq := by rw [compose_sumOp, x.grading_sq, y.grading_sq, sumOp_id]
  grading_source a := by
    rw [sumCovariance_source, compose_sumOp, compose_sumOp, x.grading_source, y.grading_source]
  grading_translate g := by
    rw [sumCovariance_translate, x.grading_translate, y.grading_translate]
  op := sumOp x.op y.op
  op_module := sumOp_isModuleOperator x.op_module y.op_module
  op_odd := by rw [compose_sumOp, compose_sumOp, x.op_odd, y.op_odd, sumOp_neg]
  defects :=
    { commutator := fun a => by
        rw [sumCovariance_source, compose_sumOp, compose_sumOp, ← sumOp_sub]
        exact sumOp_mem_compact (x.defects.commutator a) (y.defects.commutator a)
      localizedConjugate := fun g a => by
        rw [sumCovariance_source, sumCovariance_translate, ← sumOp_sub, compose_sumOp]
        exact sumOp_mem_compact (x.defects.localizedConjugate g a) (y.defects.localizedConjugate g a)
      continuous_localizedConjugate := fun a => by
        have h : (fun g => composeOperator ((sumCovariance x.cov y.cov).group.translate g (sumOp x.op y.op) -
            sumOp x.op y.op) ((sumCovariance x.cov y.cov).sourceOperator a)) =
            fun g => sumOpL (composeOperator (x.cov.group.translate g x.op - x.op) (x.cov.sourceOperator a),
              composeOperator (y.cov.group.translate g y.op - y.op) (y.cov.sourceOperator a)) := by
          funext g
          rw [sumCovariance_source, sumCovariance_translate, ← sumOp_sub, compose_sumOp]
          rfl
        rw [h]
        exact sumOpL.continuous.comp ((x.defects.continuous_localizedConjugate a).prodMk
          (y.defects.continuous_localizedConjugate a)) }
  square a := by
    rw [sumCovariance_source, compose_sumOp, ← sumOp_id, ← sumOp_sub, compose_sumOp]
    exact sumOp_mem_compact (x.square a) (y.square a)

theorem mem_closure_of_le_comap {M N : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]
    [NormedAddCommGroup N] [NormedSpace ℂ N] (f : M →L[ℂ] N) {p : Submodule ℂ M} {q : Submodule ℂ N}
    (h : p ≤ q.comap f.toLinearMap) {m : M} (hm : m ∈ p.topologicalClosure) :
    f m ∈ q.topologicalClosure := by
  have hs : closure (p : Set M) ⊆ f ⁻¹' (q.topologicalClosure : Set N) :=
    closure_minimal (fun y hy => q.le_topologicalClosure (h hy))
      (q.isClosed_topologicalClosure.preimage f.continuous)
  exact hs hm

theorem leftSpan_inl_le (E F : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    leftSpan E S ≤ (leftSpan (sumPair E F) S).comap
      (l1Inl : E.Left →L[ℂ] WithLp 1 (E.Left × F.Left)).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, y, rfl⟩
  exact Submodule.subset_span ⟨b, hb, l1Inl y, l1_ext rfl (map_zero (F.left b))⟩

theorem leftSpan_inr_le (E F : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    leftSpan F S ≤ (leftSpan (sumPair E F) S).comap
      (l1Inr : F.Left →L[ℂ] WithLp 1 (E.Left × F.Left)).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, y, rfl⟩
  exact Submodule.subset_span ⟨b, hb, l1Inr y, l1_ext (map_zero (E.left b)) rfl⟩

theorem rightSpan_inl_le (E F : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    rightSpan E S ≤ (rightSpan (sumPair E F) S).comap
      (ContinuousLinearMap.inl ℂ E.Right F.Right).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, y, rfl⟩
  exact Submodule.subset_span ⟨b, hb, ((y, 0) : E.Right × F.Right), Prod.ext rfl (map_zero (F.right b))⟩

theorem rightSpan_inr_le (E F : BanachPair.{0, _, w, w} ℂ B) (S : Set B) :
    rightSpan F S ≤ (rightSpan (sumPair E F) S).comap
      (ContinuousLinearMap.inr ℂ E.Right F.Right).toLinearMap := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b, hb, y, rfl⟩
  exact Submodule.subset_span ⟨b, hb, ((0, y) : E.Right × F.Right), Prod.ext (map_zero (E.right b)) rfl⟩

def l1MapOf {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] (f : X₁ →L[ℂ] Y₁) (g : X₂ →L[ℂ] Y₂) :
    WithLp 1 (X₁ × X₂) →L[ℂ] WithLp 1 (Y₁ × Y₂) :=
  ((l1Equiv Y₁ Y₂).symm : Y₁ × Y₂ →L[ℂ] WithLp 1 (Y₁ × Y₂)).comp
    ((f.prodMap g).comp (l1Equiv X₁ X₂ : WithLp 1 (X₁ × X₂) →L[ℂ] X₁ × X₂))

def l1EquivOf {X₁ X₂ Y₁ Y₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℂ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℂ X₂] [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁]
    [NormedAddCommGroup Y₂] [NormedSpace ℂ Y₂] (f : X₁ ≃L[ℂ] Y₁) (g : X₂ ≃L[ℂ] Y₂) :
    WithLp 1 (X₁ × X₂) ≃L[ℂ] WithLp 1 (Y₁ × Y₂) :=
  ((l1Equiv X₁ X₂).trans (f.prodCongr g)).trans (l1Equiv Y₁ Y₂).symm

def BanachCycle.Evaluation.sum {z₁ z₂ : BanachCycle.{w} α (sectionAction (J := I) β) L}
    {x₁ x₂ : BanachCycle.{w} α β L} {t : I} (e₁ : z₁.Evaluation t x₁) (e₂ : z₂.Evaluation t x₂) :
    (z₁.sum z₂).Evaluation t (x₁.sum x₂) where
  left := l1MapOf e₁.left e₂.left
  right := e₁.right.prodMap e₂.right
  left_surjective ζ := by
    obtain ⟨a, ha⟩ := e₁.left_surjective ζ.fst
    obtain ⟨b, hb⟩ := e₂.left_surjective ζ.snd
    exact ⟨(l1Equiv _ _).symm (a, b), l1_ext ha hb⟩
  right_surjective ζ := by
    obtain ⟨a, ha⟩ := e₁.right_surjective ζ.1
    obtain ⟨b, hb⟩ := e₂.right_surjective ζ.2
    exact ⟨(a, b), Prod.ext ha hb⟩
  left_ker ξ hξ := by
    have h₁ : e₁.left ξ.fst = 0 := congrArg WithLp.fst hξ
    have h₂ : e₂.left ξ.snd = 0 := congrArg WithLp.snd hξ
    change ξ ∈ (leftSpan (sumPair z₁.E z₂.E) {b | b t = 0}).topologicalClosure
    rw [l1_eq_inl_add_inr ξ]
    exact Submodule.add_mem _
      (mem_closure_of_le_comap _ (leftSpan_inl_le z₁.E z₂.E _) (e₁.left_ker _ h₁))
      (mem_closure_of_le_comap _ (leftSpan_inr_le z₁.E z₂.E _) (e₂.left_ker _ h₂))
  right_ker y hy := by
    have h₁ : e₁.right y.1 = 0 := congrArg Prod.fst hy
    have h₂ : e₂.right y.2 = 0 := congrArg Prod.snd hy
    change y ∈ (rightSpan (sumPair z₁.E z₂.E) {b | b t = 0}).topologicalClosure
    have hy' : y = ContinuousLinearMap.inl ℂ _ _ y.1 + ContinuousLinearMap.inr ℂ _ _ y.2 :=
      Prod.ext (add_zero y.1).symm (zero_add y.2).symm
    rw [hy']
    exact Submodule.add_mem _
      (mem_closure_of_le_comap _ (rightSpan_inl_le z₁.E z₂.E _) (e₁.right_ker _ h₁))
      (mem_closure_of_le_comap _ (rightSpan_inr_le z₁.E z₂.E _) (e₂.right_ker _ h₂))
  left_coeff b ξ := l1_ext (e₁.left_coeff b ξ.fst) (e₂.left_coeff b ξ.snd)
  right_coeff b y := Prod.ext (e₁.right_coeff b y.1) (e₂.right_coeff b y.2)
  pairing ξ y := by
    change x₁.E.pairing (e₁.left ξ.fst) (e₁.right y.1) + x₂.E.pairing (e₂.left ξ.snd) (e₂.right y.2) =
      (z₁.E.pairing ξ.fst y.1 + z₂.E.pairing ξ.snd y.2) t
    rw [e₁.pairing, e₂.pairing]
    rfl
  left_group g ξ := l1_ext (e₁.left_group g ξ.fst) (e₂.left_group g ξ.snd)
  right_group g y := Prod.ext (e₁.right_group g y.1) (e₂.right_group g y.2)
  left_source a ξ := l1_ext (e₁.left_source a ξ.fst) (e₂.left_source a ξ.snd)
  right_source a y := Prod.ext (e₁.right_source a y.1) (e₂.right_source a y.2)
  left_grading ξ := l1_ext (e₁.left_grading ξ.fst) (e₂.left_grading ξ.snd)
  right_grading y := Prod.ext (e₁.right_grading y.1) (e₂.right_grading y.2)
  left_op ξ := l1_ext (e₁.left_op ξ.fst) (e₂.left_op ξ.snd)
  right_op y := Prod.ext (e₁.right_op y.1) (e₂.right_op y.2)

def BanachHomotopy.sum {x₁ x₂ y₁ y₂ : BanachCycle.{w} α β L} (h₁ : BanachHomotopy x₁ y₁)
    (h₂ : BanachHomotopy x₂ y₂) : BanachHomotopy (x₁.sum x₂) (y₁.sum y₂) :=
  ⟨h₁.path.sum h₂.path, h₁.start.sum h₂.start, h₁.finish.sum h₂.finish⟩

def BanachCycle.Iso.sum {x₁ x₂ y₁ y₂ : BanachCycle.{w} α β L} (i₁ : x₁.Iso y₁) (i₂ : x₂.Iso y₂) :
    (x₁.sum x₂).Iso (y₁.sum y₂) where
  left := l1EquivOf i₁.left i₂.left
  right := i₁.right.prodCongr i₂.right
  left_coeff b ξ := l1_ext (i₁.left_coeff b ξ.fst) (i₂.left_coeff b ξ.snd)
  right_coeff b v := Prod.ext (i₁.right_coeff b v.1) (i₂.right_coeff b v.2)
  pairing ξ v := by
    change y₁.E.pairing (i₁.left ξ.fst) (i₁.right v.1) + y₂.E.pairing (i₂.left ξ.snd) (i₂.right v.2) =
      x₁.E.pairing ξ.fst v.1 + x₂.E.pairing ξ.snd v.2
    rw [i₁.pairing, i₂.pairing]
  left_group g ξ := l1_ext (i₁.left_group g ξ.fst) (i₂.left_group g ξ.snd)
  right_group g v := Prod.ext (i₁.right_group g v.1) (i₂.right_group g v.2)
  left_source a ξ := l1_ext (i₁.left_source a ξ.fst) (i₂.left_source a ξ.snd)
  right_source a v := Prod.ext (i₁.right_source a v.1) (i₂.right_source a v.2)
  left_grading ξ := l1_ext (i₁.left_grading ξ.fst) (i₂.left_grading ξ.snd)
  right_grading v := Prod.ext (i₁.right_grading v.1) (i₂.right_grading v.2)
  left_op ξ := l1_ext (i₁.left_op ξ.fst) (i₂.left_op ξ.snd)
  right_op v := Prod.ext (i₁.right_op v.1) (i₂.right_op v.2)

end Cycle

end Bost.Lafforgue
