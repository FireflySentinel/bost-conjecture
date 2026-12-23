module

public import Bost.KK.Fiber.Evaluation
public import Bost.LocallyCompact.KasparovCycle
public import Definitions.Analytic.KasparovHomotopy
public import Bost.Analytic.KasparovPathAction

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber


open Analytic Statement RealCStar

universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

variable (E : EquivariantHilbertModule.{w} (sectionAction (J := I) β)) (t : I)

local notation "M" => E.hilbert
local notation "N" => fiberModule M t
local notation "ev" => evaluation M t

omit [TopologicalSpace G] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem act_pair_norm (g : G) (x : (M).V) :
    ‖(preHilbert M t).pair (E.act g x) (E.act g x)‖ =
      ‖(preHilbert M t).pair x x‖ := by
  change ‖(M).inner (E.act g x) (E.act g x) t‖ = ‖(M).inner x x t‖
  rw [E.act_inner, sectionAction_apply, β.norm_apply]

def fiberActMap (g : G) : (N).V →L[𝕜] (N).V :=
  (preHilbert M t).extend (preHilbert M t) (E.act g).toLinearMap 1 zero_le_one fun x => by
    rw [one_pow, one_mul]
    exact (act_pair_norm E t g x).le

omit [TopologicalSpace G] in
@[simp] theorem fiberActMap_apply (g : G) (x : (M).V) : fiberActMap E t g (ev x) = ev (E.act g x) :=
  (preHilbert M t).extend_embed (preHilbert M t) _ _ _ _ x

omit [TopologicalSpace G] in
theorem fiberActMap_mul (g h : G) :
    fiberActMap E t (g * h) = (fiberActMap E t g).comp (fiberActMap E t h) :=
  fiberOperator_ext M t fun x => by rw [comp_apply, fiberActMap_apply, fiberActMap_apply,
    fiberActMap_apply, E.act_mul]

omit [TopologicalSpace G] in
theorem fiberActMap_one : fiberActMap E t 1 = ContinuousLinearMap.id 𝕜 _ :=
  fiberOperator_ext M t fun x => by rw [fiberActMap_apply, E.act_one, ContinuousLinearMap.id_apply]

omit [TopologicalSpace G] in
theorem norm_fiberActMap (g : G) (x : (N).V) : ‖fiberActMap E t g x‖ = ‖x‖ := by
  refine (dense_evaluation M t).induction_on x (isClosed_eq (fiberActMap E t g).continuous.norm continuous_norm)
    fun y => ?_
  rw [fiberActMap_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (N).inner_norm, ← (N).inner_norm, evaluation_inner, evaluation_inner, E.act_inner,
    sectionAction_apply, β.norm_apply]

def fiberAct (g : G) : (N).V ≃ₗᵢ[𝕜] (N).V where
  toLinearEquiv := LinearEquiv.ofLinearMap (fiberActMap E t g).toLinearMap (fiberActMap E t g⁻¹).toLinearMap
    (LinearMap.ext fun x => by
      change (fiberActMap E t g).comp (fiberActMap E t g⁻¹) x = x
      rw [← fiberActMap_mul, mul_inv_cancel, fiberActMap_one]; rfl)
    (LinearMap.ext fun x => by
      change (fiberActMap E t g⁻¹).comp (fiberActMap E t g) x = x
      rw [← fiberActMap_mul, inv_mul_cancel, fiberActMap_one]; rfl)
  norm_map' := norm_fiberActMap E t g

omit [TopologicalSpace G] in
theorem fiberAct_eval (g : G) (x : (M).V) : fiberAct E t g (ev x) = ev (E.act g x) :=
  fiberActMap_apply E t g x

abbrev fiberEquivariant : EquivariantHilbertModule.{w} β where
  hilbert := N
  act := fiberAct E t
  act_one x := by change fiberActMap E t 1 x = x; rw [fiberActMap_one]; rfl
  act_mul g h x := by
    change fiberActMap E t (g * h) x = fiberActMap E t g (fiberActMap E t h x)
    rw [fiberActMap_mul]; rfl
  act_right g x b := by
    refine (dense_evaluation M t).induction_on x
      (isClosed_eq ((fiberAct E t g).continuous.comp ((N).right b).continuous)
        (((N).right (β g b)).continuous.comp (fiberAct E t g).continuous)) fun y => ?_
    have hb := evaluation_right M t y (ContinuousMap.const I b)
    change fiberAct E t g ((N).right b (ev y)) = (N).right (β g b) (fiberAct E t g (ev y))
    rw [← show ev ((M).right (ContinuousMap.const I b) y) = (N).right b (ev y) from hb,
      fiberAct_eval, fiberAct_eval, E.act_right, evaluation_right, sectionAction_apply]
    rfl
  act_inner g x y := by
    refine (dense_evaluation M t).induction_on₂ (isClosed_eq
      ((N).continuous_pairing.comp (((fiberAct E t g).continuous.comp continuous_fst).prodMk
        ((fiberAct E t g).continuous.comp continuous_snd)))
      ((β.isometry g).continuous.comp (N).continuous_pairing)) (fun u v => ?_) x y
    rw [fiberAct_eval, fiberAct_eval, evaluation_inner, evaluation_inner, E.act_inner, sectionAction_apply]

local notation "F" => fiberOperatorHom M t

omit [TopologicalSpace G] in
theorem fiber_translate (g : G) (T : (M).adjointable) :
    (fiberEquivariant E t).translate g (F T) = F (E.translate g T) := by
  apply Subtype.ext
  apply fiberOperator_ext M t
  intro x
  change fiberAct E t g ((fiberOperator M t T).val (fiberAct E t g⁻¹ (ev x))) =
    (fiberOperator M t (E.translate g T)).val (ev x)
  rw [fiberAct_eval, fiberOperator_apply, fiberAct_eval, fiberOperator_apply, E.translate_val,
    E.translateMap_apply]

variable (P : KasparovCycle.{w} α (sectionAction (J := I) β))

def repAdjHom : A →ₙₐ[𝕜] P.E.hilbert.adjointable where
  toFun a := ⟨P.representation a, P.representation (star a), P.representation_star a⟩
  map_zero' := Subtype.ext (map_zero P.representation)
  map_add' a b := Subtype.ext (map_add P.representation a b)
  map_mul' a b := Subtype.ext (map_mul P.representation a b)
  map_smul' r a := Subtype.ext (map_smul P.representation r a)

omit [TopologicalSpace G] [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem repAdjHom_star (a : A) : repAdjHom P (star a) = star (repAdjHom P a) :=
  Subtype.ext ((P.E.hilbert.isAdjoint_star (repAdjHom P a)).unique (P.representation_star a)).symm

local notation "MP" => P.E.hilbert
local notation "NP" => fiberModule MP t
local notation "FP" => fiberOperatorHom MP t
local notation "RP" => repAdjHom P

def fiberRepresentation : A →ₙₐ[𝕜] ((NP).V →L[𝕜] (NP).V) :=
  (NP).adjointable.val.toNonUnitalAlgHom.comp ((FP).toNonUnitalAlgHom.comp RP)

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberRep_apply (a : A) (x : (MP).V) :
    fiberRepresentation t P a (evaluation MP t x) = evaluation MP t (P.representation a x) :=
  fiberOperator_apply MP t (RP a) x

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberRepresentation_star (a : A) :
    (NP).IsAdjoint (fiberRepresentation t P a) (fiberRepresentation t P (star a)) := by
  change (NP).IsAdjoint (FP (RP a)).val (FP (RP (star a))).val
  have h : FP (RP (star a)) = star (FP (RP a)) :=
    (congrArg (FP) (repAdjHom_star P a)).trans (map_star (FP) (RP a))
  exact Eq.mp (congrArg (fun S : (NP).adjointable => (NP).IsAdjoint (FP (RP a)).val S.val) h.symm)
    ((NP).isAdjoint_star (FP (RP a)))

omit [TopologicalSpace G] in
omit [CStarRing A] in
theorem fiberEquivariance_formula (g : G) (a : A) :
    ((fiberEquivariant P.E t).translate g (FP P.operator) - FP P.operator) * FP (RP a) =
      FP ((P.E.translate g P.operator - P.operator) * RP a) := by
  let f := FP
  let d := P.E.translate g P.operator
  let b := RP a
  let T := P.operator
  calc
    _ = (f d - f T) * f b := congrArg (fun z : (NP).adjointable => (z - f T) * f b)
      (fiber_translate P.E t g T)
    _ = f (d - T) * f b := congrArg (fun z : (NP).adjointable => z * f b) (map_sub f d T).symm
    _ = f ((d - T) * b) := (map_mul f _ _).symm

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberCompact_equivariance (g : G) (a : A) :
    (((fiberEquivariant P.E t).translate g (FP P.operator) - FP P.operator) * FP (RP a)).val ∈
      (NP).compactOperators := by
  have hc : (FP ((P.E.translate g P.operator - P.operator) * RP a)).val ∈ (NP).compactOperators :=
    fiberOperator_compact MP t (T := (P.E.translate g P.operator - P.operator) * RP a) (P.compact_equivariance g a)
  exact Eq.mp (congrArg (fun z : (NP).adjointable => z.val ∈ (NP).compactOperators)
    (fiberEquivariance_formula t P g a).symm) hc


omit [TopologicalSpace G] [CStarRing A] in
theorem fiberOperator_odd : FP P.grading * FP P.operator = -(FP P.operator * FP P.grading) := by
  let f := FP
  let T := P.operator
  let e := P.grading
  calc
    _ = f (e * T) := (map_mul f e T).symm
    _ = f (-(T * e)) := congrArg f P.operator_odd
    _ = -(f (T * e)) := map_neg f _
    _ = _ := congrArg Neg.neg (map_mul f T e)

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberCompact_commutator (a : A) :
    ((FP P.operator * FP (RP a) - FP (RP a) * FP P.operator).val) ∈ (NP).compactOperators := by
  let f := FP
  let b := RP a
  let T := P.operator
  have h : f T * f b - f b * f T = f (T * b - b * T) :=
    ((congrArg₂ (· - ·) (map_mul f T b).symm (map_mul f b T).symm)).trans (map_sub f _ _).symm
  exact Eq.mp (congrArg (fun z : (NP).adjointable => z.val ∈ (NP).compactOperators) h.symm)
    (fiberOperator_compact MP t (T := T * b - b * T) (P.compact_commutator a))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberCompact_square (a : A) :
    (((FP P.operator * FP P.operator - 1) * FP (RP a)).val) ∈ (NP).compactOperators := by
  let f := FP
  let b := RP a
  let T := P.operator
  have h : (f T * f T - 1) * f b = f ((T * T - 1) * b) :=
    calc
      _ = (f (T * T) - f 1) * f b := congrArg₂ (· * ·)
        (congrArg₂ (· - ·) (map_mul f T T).symm (map_one f).symm) rfl
      _ = f (T * T - 1) * f b := congrArg (fun z : (NP).adjointable => z * f b) (map_sub f _ _).symm
      _ = _ := (map_mul f _ _).symm
  exact Eq.mp (congrArg (fun z : (NP).adjointable => z.val ∈ (NP).compactOperators) h.symm)
    (fiberOperator_compact MP t (T := (T * T - 1) * b) (P.compact_square a))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberCompact_adjoint (a : A) :
    (((FP P.operator - star (FP P.operator)) * FP (RP a)).val) ∈ (NP).compactOperators := by
  let f := FP
  let b := RP a
  let T := P.operator
  have h : (f T - star (f T)) * f b = f ((T - star T) * b) :=
    calc
      _ = (f T - f (star T)) * f b := congrArg (fun z : (NP).adjointable => (f T - z) * f b)
        (map_star f T).symm
      _ = f (T - star T) * f b := congrArg (fun z : (NP).adjointable => z * f b) (map_sub f _ _).symm
      _ = _ := (map_mul f _ _).symm
  exact Eq.mp (congrArg (fun z : (NP).adjointable => z.val ∈ (NP).compactOperators) h.symm)
    (fiberOperator_compact MP t (T := (T - star T) * b) (P.compact_adjoint a))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberGrading_star : star (FP P.grading) = FP P.grading :=
  (map_star (FP) P.grading).symm.trans (congrArg (FP) P.grading_star)

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberGrading_square : FP P.grading * FP P.grading = 1 :=
  (map_mul (FP) P.grading P.grading).symm.trans
    ((congrArg (FP) P.grading_square).trans (map_one (FP)))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberGrading_equivariant (g : G) :
    (fiberEquivariant P.E t).translate g (FP P.grading) = FP P.grading :=
  (fiber_translate P.E t g P.grading).trans (congrArg (FP) (P.grading_equivariant g))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberRepresentation_bound (a : A) : ‖fiberRepresentation t P a‖ ≤ ‖a‖ :=
  (norm_fiberOperator_le MP t (RP a)).trans (P.representation_bound a)

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberRepresentation_even (a : A) :
    (FP P.grading * FP (RP a)).val = (FP (RP a) * FP P.grading).val := by
  let f := FP
  let b := RP a
  let e := P.grading
  have h : e * b = b * e := Subtype.ext (P.representation_even a)
  exact congrArg Subtype.val ((map_mul f e b).symm.trans
    ((congrArg f h).trans (map_mul f b e)))

omit [TopologicalSpace G] [CStarRing A] in
theorem fiberRepresentation_equivariant (g : G) (a : A) :
    ((fiberEquivariant P.E t).translate g (FP (RP a))).val = (FP (RP (α g a))).val := by
  have h : P.E.translate g (RP a) = RP (α g a) := Subtype.ext (P.representation_equivariant g a)
  exact congrArg (fun S : (NP).adjointable => S.val)
    ((fiber_translate P.E t g (RP a)).trans (congrArg (FP) h))

def fiberKasparovCycle : KasparovCycle.{w} α β where
  E := fiberEquivariant P.E t
  countablyGenerated := countablyGenerated_fiber MP t P.countablyGenerated
  grading := FP P.grading
  grading_star := fiberGrading_star t P
  grading_square := fiberGrading_square t P
  grading_equivariant := fiberGrading_equivariant t P
  representation := fiberRepresentation t P
  representation_star := fiberRepresentation_star t P
  representation_bound := fiberRepresentation_bound t P
  representation_even := fiberRepresentation_even t P
  representation_equivariant := fiberRepresentation_equivariant t P
  operator := FP P.operator
  operator_odd := fiberOperator_odd t P
  compact_commutator := fiberCompact_commutator t P
  compact_square := fiberCompact_square t P
  compact_adjoint := fiberCompact_adjoint t P
  compact_equivariance := fiberCompact_equivariance t P

def kasparovEvaluation : KasparovFiberEvaluation P t (fiberKasparovCycle t P) where
  map := evaluation MP t
  dense := dense_evaluation MP t
  right := evaluation_right MP t
  inner := evaluation_inner MP t
  action g x := (fiberAct_eval P.E t g x).symm
  grading x := (fiberOperator_apply MP t P.grading x).symm
  representation a x := (fiberRep_apply t P a x).symm
  operator x := (fiberOperator_apply MP t P.operator x).symm

end Bost.KK.Fiber
