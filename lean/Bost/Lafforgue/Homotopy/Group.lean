module

public import Bost.Lafforgue.Homotopy.Degenerate
public import Mathlib.Tactic.Module

@[expose] public section

noncomputable section
open scoped unitInterval
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

universe w

section Swap

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] {E : BanachPair.{0, _, w, w} ℂ B}

def swapOp (S : E.Operator) : (sumPair E E).Operator :=
  (((l1Equiv E.Left E.Left).symm : E.Left × E.Left →L[ℂ] WithLp 1 (E.Left × E.Left)).comp
      (((S.1.comp (ContinuousLinearMap.snd ℂ E.Left E.Left)).prod
        (S.1.comp (ContinuousLinearMap.fst ℂ E.Left E.Left))).comp
        (l1Equiv E.Left E.Left : WithLp 1 (E.Left × E.Left) →L[ℂ] E.Left × E.Left)),
    (S.2.comp (ContinuousLinearMap.snd ℂ E.Right E.Right)).prod
      (S.2.comp (ContinuousLinearMap.fst ℂ E.Right E.Right)))

theorem swapOp_isModuleOperator {S : E.Operator} (hS : E.IsModuleOperator S) :
    (sumPair E E).IsModuleOperator (swapOp S) where
  left_linear b ξ := l1_ext (hS.left_linear b ξ.snd) (hS.left_linear b ξ.fst)
  right_linear b y := Prod.ext (hS.right_linear b y.2) (hS.right_linear b y.1)
  pairing ξ y := by
    change E.pairing (S.1 ξ.snd) y.1 + E.pairing (S.1 ξ.fst) y.2 =
      E.pairing ξ.fst (S.2 y.2) + E.pairing ξ.snd (S.2 y.1)
    rw [hS.pairing, hS.pairing, add_comm]

theorem swapOp_sq (S : E.Operator) :
    composeOperator (swapOp S) (swapOp S) = sumOp (composeOperator S S) (composeOperator S S) :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem swapOp_commute {S A : E.Operator} (h : composeOperator S A = composeOperator A S) :
    composeOperator (swapOp S) (sumOp A A) = composeOperator (sumOp A A) (swapOp S) := by
  have h₁ (v : E.Left) : A.1 (S.1 v) = S.1 (A.1 v) := congrArg (fun X : E.Operator => X.1 v) h
  have h₂ (v : E.Right) : S.2 (A.2 v) = A.2 (S.2 v) := congrArg (fun X : E.Operator => X.2 v) h
  exact sumPair_operator_ext (fun ξ => h₁ ξ.snd) (fun ξ => h₁ ξ.fst) (fun y => h₂ y.2) (fun y => h₂ y.1)

theorem swapOp_odd (S : E.Operator) :
    composeOperator (sumOp S (-S)) (swapOp S) = -composeOperator (swapOp S) (sumOp S (-S)) := by
  apply sumPair_operator_ext
  · intro ξ
    change S.1 (-(S.1 ξ.snd)) = -(S.1 (S.1 ξ.snd))
    rw [map_neg]
  · intro ξ
    change S.1 (S.1 ξ.fst) = -(-(S.1 (S.1 ξ.fst)))
    rw [neg_neg]
  · intro y
    change S.2 (S.2 y.2) = -(S.2 (-(S.2 y.2)))
    rw [map_neg, neg_neg]
  · intro y
    rfl

theorem swapOp_anticommute {S T : E.Operator} (h : composeOperator S T = -composeOperator T S) :
    composeOperator (sumOp T T) (swapOp S) + composeOperator (swapOp S) (sumOp T T) = 0 := by
  have h₁ (v : E.Left) : T.1 (S.1 v) = -(S.1 (T.1 v)) := congrArg (fun X : E.Operator => X.1 v) h
  have h₂ (v : E.Right) : S.2 (T.2 v) = -(T.2 (S.2 v)) := congrArg (fun X : E.Operator => X.2 v) h
  apply sumPair_operator_ext
  · intro ξ
    change S.1 (T.1 ξ.snd) + T.1 (S.1 ξ.snd) = 0
    rw [h₁, add_neg_cancel]
  · intro ξ
    change S.1 (T.1 ξ.fst) + T.1 (S.1 ξ.fst) = 0
    rw [h₁, add_neg_cancel]
  · intro y
    change T.2 (S.2 y.2) + S.2 (T.2 y.2) = 0
    rw [h₂, add_neg_cancel]
  · intro y
    change T.2 (S.2 y.1) + S.2 (T.2 y.1) = 0
    rw [h₂, add_neg_cancel]

end Swap

section Cycles

variable {G A B : Type*} [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [NonUnitalNormedRing B] [NormedSpace ℂ B]
  {α : IsometricAction ℂ G A} {β : IsometricAction ℂ G B} {L : ContinuousLength G}

def BanachCycle.Iso.refl (x : BanachCycle.{w} α β L) : x.Iso x where
  left := ContinuousLinearEquiv.refl ℂ _
  right := ContinuousLinearEquiv.refl ℂ _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing _ _ := rfl
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def BanachCycle.constPath (x : BanachCycle.{w} α β L) : x.OpPath where
  op := ContinuousMap.const I x.op
  module _ := x.op_module
  odd _ := x.op_odd
  commutator _ a := x.defects.commutator a
  conj _ g a := x.defects.localizedConjugate g a
  conj_continuous a := (x.defects.continuous_localizedConjugate a).comp continuous_fst
  square _ a := x.square a

def BanachHomotopy.ofEq {x x' y y' : BanachCycle.{w} α β L} (hx : x = x') (hy : y = y')
    (h : BanachHomotopy x y) : BanachHomotopy x' y' :=
  hx ▸ hy ▸ h

def BanachHomotopy.refl (x : BanachCycle.{w} α β L) : BanachHomotopy x x :=
  BanachHomotopy.ofEq (x.withOp_eq rfl _ _ _ _) (x.withOp_eq rfl _ _ _ _) x.constPath.homotopy

def BanachCycle.neg (x : BanachCycle.{w} α β L) : BanachCycle.{w} α β L :=
  { x with
    grading := -x.grading
    grading_module := isModuleOperator_neg x.grading_module
    grading_sq := by rw [compose_neg_left, compose_neg_right, neg_neg, x.grading_sq]
    grading_source := fun a => by rw [compose_neg_left, compose_neg_right, x.grading_source]
    grading_translate := fun g => by rw [map_neg, x.grading_translate]
    op_odd := by rw [compose_neg_left, compose_neg_right, x.op_odd] }

def BanachCycle.Evaluation.neg {z : BanachCycle.{w} α (sectionAction (J := I) β) L}
    {x : BanachCycle.{w} α β L} {t : I} (e : z.Evaluation t x) : z.neg.Evaluation t x.neg where
  left := e.left
  right := e.right
  left_surjective := e.left_surjective
  right_surjective := e.right_surjective
  left_ker := e.left_ker
  right_ker := e.right_ker
  left_coeff := e.left_coeff
  right_coeff := e.right_coeff
  pairing := e.pairing
  left_group := e.left_group
  right_group := e.right_group
  left_source := e.left_source
  right_source := e.right_source
  left_grading ξ := (map_neg e.left (z.grading.1 ξ)).trans (congrArg Neg.neg (e.left_grading ξ))
  right_grading y := (map_neg e.right (z.grading.2 y)).trans (congrArg Neg.neg (e.right_grading y))
  left_op := e.left_op
  right_op := e.right_op

def BanachHomotopy.neg {x y : BanachCycle.{w} α β L} (h : BanachHomotopy x y) :
    BanachHomotopy x.neg y.neg :=
  ⟨h.path.neg, h.start.neg, h.finish.neg⟩

def BanachCycle.Iso.neg {x y : BanachCycle.{w} α β L} (i : x.Iso y) : x.neg.Iso y.neg where
  left := i.left
  right := i.right
  left_coeff := i.left_coeff
  right_coeff := i.right_coeff
  pairing := i.pairing
  left_group := i.left_group
  right_group := i.right_group
  left_source := i.left_source
  right_source := i.right_source
  left_grading ξ := (map_neg i.left (x.grading.1 ξ)).trans (congrArg Neg.neg (i.left_grading ξ))
  right_grading v := (map_neg i.right (x.grading.2 v)).trans (congrArg Neg.neg (i.right_grading v))
  left_op := i.left_op
  right_op := i.right_op

def BanachCycle.sumComm (x y : BanachCycle.{w} α β L) : (x.sum y).Iso (y.sum x) where
  left := ((l1Equiv x.E.Left y.E.Left).trans (ContinuousLinearEquiv.prodComm ℂ _ _)).trans
    (l1Equiv y.E.Left x.E.Left).symm
  right := ContinuousLinearEquiv.prodComm ℂ _ _
  left_coeff _ _ := l1_ext rfl rfl
  right_coeff _ _ := Prod.ext rfl rfl
  pairing ξ v := by
    change y.E.pairing ξ.snd v.2 + x.E.pairing ξ.fst v.1 = x.E.pairing ξ.fst v.1 + y.E.pairing ξ.snd v.2
    exact add_comm _ _
  left_group _ _ := l1_ext rfl rfl
  right_group _ _ := Prod.ext rfl rfl
  left_source _ _ := l1_ext rfl rfl
  right_source _ _ := Prod.ext rfl rfl
  left_grading _ := l1_ext rfl rfl
  right_grading _ := Prod.ext rfl rfl
  left_op _ := l1_ext rfl rfl
  right_op _ := Prod.ext rfl rfl

def BanachCycle.sumAssoc (x y z : BanachCycle.{w} α β L) : ((x.sum y).sum z).Iso (x.sum (y.sum z)) where
  left := (l1Equiv _ _).trans
    (((l1Equiv x.E.Left y.E.Left).prodCongr (ContinuousLinearEquiv.refl ℂ z.E.Left)).trans
      ((ContinuousLinearEquiv.prodAssoc ℂ x.E.Left y.E.Left z.E.Left).trans
        (((ContinuousLinearEquiv.refl ℂ x.E.Left).prodCongr (l1Equiv y.E.Left z.E.Left).symm).trans
          (l1Equiv _ _).symm)))
  right := ContinuousLinearEquiv.prodAssoc ℂ x.E.Right y.E.Right z.E.Right
  left_coeff _ _ := l1_ext rfl (l1_ext rfl rfl)
  right_coeff _ _ := Prod.ext rfl (Prod.ext rfl rfl)
  pairing ξ v := by
    change x.E.pairing ξ.fst.fst v.1.1 + (y.E.pairing ξ.fst.snd v.1.2 + z.E.pairing ξ.snd v.2) =
      (x.E.pairing ξ.fst.fst v.1.1 + y.E.pairing ξ.fst.snd v.1.2) + z.E.pairing ξ.snd v.2
    exact (add_assoc _ _ _).symm
  left_group _ _ := l1_ext rfl (l1_ext rfl rfl)
  right_group _ _ := Prod.ext rfl (Prod.ext rfl rfl)
  left_source _ _ := l1_ext rfl (l1_ext rfl rfl)
  right_source _ _ := Prod.ext rfl (Prod.ext rfl rfl)
  left_grading _ := l1_ext rfl (l1_ext rfl rfl)
  right_grading _ := Prod.ext rfl (Prod.ext rfl rfl)
  left_op _ := l1_ext rfl (l1_ext rfl rfl)
  right_op _ := Prod.ext rfl (Prod.ext rfl rfl)

instance zeroCycle_left_unique : Unique (BanachCycle.zero.{w} α β L).E.Left :=
  inferInstanceAs (Unique PUnit)

instance zeroCycle_right_unique : Unique (BanachCycle.zero.{w} α β L).E.Right :=
  inferInstanceAs (Unique PUnit)

def BanachCycle.zeroSum (x : BanachCycle.{w} α β L) : ((BanachCycle.zero.{w} α β L).sum x).Iso x where
  left := (l1Equiv _ _).trans (ContinuousLinearEquiv.uniqueProd ℂ x.E.Left _)
  right := ContinuousLinearEquiv.uniqueProd ℂ x.E.Right _
  left_coeff _ _ := rfl
  right_coeff _ _ := rfl
  pairing ξ v := by
    change x.E.pairing ξ.snd v.2 = (0 : B) + x.E.pairing ξ.snd v.2
    rw [zero_add]
  left_group _ _ := rfl
  right_group _ _ := rfl
  left_source _ _ := rfl
  right_source _ _ := rfl
  left_grading _ := rfl
  right_grading _ := rfl
  left_op _ := rfl
  right_op _ := rfl

def rc (t : I) : ℂ := (Real.cos (Real.pi / 2 * t) : ℂ)

def rs (t : I) : ℂ := (Real.sin (Real.pi / 2 * t) : ℂ)

theorem continuous_rc : Continuous rc :=
  Complex.continuous_ofReal.comp (Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val))

theorem continuous_rs : Continuous rs :=
  Complex.continuous_ofReal.comp (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))

theorem rc_zero : rc 0 = 1 := by simp [rc]

theorem rs_zero : rs 0 = 0 := by simp [rs]

theorem rc_one : rc 1 = 0 := by simp [rc]

theorem rs_one : rs 1 = 1 := by simp [rs]

theorem rs_mul_rs (t : I) : rs t * rs t = 1 - rc t * rc t := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
  simp only [rs, rc]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  congr 1
  nlinarith [h]

def BanachCycle.rotQ (x : BanachCycle.{w} α β L) : (x.sum x.neg).E.Operator := swapOp x.grading

theorem swapOp_translate {E : BanachPair.{0, _, w, w} ℂ B} (P : WeightedPairedCovariance α β L E) (g : G)
    (S : E.Operator) : (sumCovariance P P).group.translate g (swapOp S) = swapOp (P.group.translate g S) :=
  sumPair_operator_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem BanachCycle.rotQ_source (x : BanachCycle.{w} α β L) (a : A) :
    composeOperator x.rotQ ((x.sum x.neg).cov.sourceOperator a) =
      composeOperator ((x.sum x.neg).cov.sourceOperator a) x.rotQ := by
  have h : (x.sum x.neg).cov.sourceOperator a = sumOp (x.cov.sourceOperator a) (x.cov.sourceOperator a) :=
    sumCovariance_source x.cov x.cov a
  rw [h]
  exact swapOp_commute (x.grading_source a)

theorem BanachCycle.rotQ_translate (x : BanachCycle.{w} α β L) (g : G) :
    (x.sum x.neg).cov.group.translate g x.rotQ = x.rotQ :=
  (swapOp_translate x.cov g x.grading).trans (congrArg swapOp (x.grading_translate g))

theorem BanachCycle.rotQ_sq (x : BanachCycle.{w} α β L) :
    composeOperator x.rotQ x.rotQ = operatorId (x.sum x.neg).E := by
  have h : composeOperator (swapOp x.grading) (swapOp x.grading) = operatorId (sumPair x.E x.E) := by
    rw [swapOp_sq, x.grading_sq, sumOp_id]
  exact h

theorem BanachCycle.rotQ_odd (x : BanachCycle.{w} α β L) :
    composeOperator (x.sum x.neg).grading x.rotQ = -composeOperator x.rotQ (x.sum x.neg).grading :=
  swapOp_odd x.grading

theorem BanachCycle.rotQ_anticommute (x : BanachCycle.{w} α β L) :
    composeOperator (x.sum x.neg).op x.rotQ + composeOperator x.rotQ (x.sum x.neg).op = 0 :=
  swapOp_anticommute x.op_odd

theorem BanachCycle.rotQ_module (x : BanachCycle.{w} α β L) : (x.sum x.neg).E.IsModuleOperator x.rotQ :=
  swapOp_isModuleOperator x.grading_module

def BanachCycle.rotOp (x : BanachCycle.{w} α β L) (t : I) : (x.sum x.neg).E.Operator :=
  rc t • (x.sum x.neg).op + rs t • x.rotQ

theorem BanachCycle.rotOp_commutator (x : BanachCycle.{w} α β L) (t : I) (a : A) :
    composeOperator (x.rotOp t) ((x.sum x.neg).cov.sourceOperator a) -
        composeOperator ((x.sum x.neg).cov.sourceOperator a) (x.rotOp t) =
      rc t • (composeOperator (x.sum x.neg).op ((x.sum x.neg).cov.sourceOperator a) -
        composeOperator ((x.sum x.neg).cov.sourceOperator a) (x.sum x.neg).op) := by
  simp only [BanachCycle.rotOp, compose_add_left, compose_add_right, compose_smul_left, compose_smul_right,
    x.rotQ_source]
  module

theorem BanachCycle.rotOp_conj (x : BanachCycle.{w} α β L) (t : I) (g : G) (a : A) :
    composeOperator ((x.sum x.neg).cov.group.translate g (x.rotOp t) - x.rotOp t)
        ((x.sum x.neg).cov.sourceOperator a) =
      rc t • composeOperator ((x.sum x.neg).cov.group.translate g (x.sum x.neg).op - (x.sum x.neg).op)
        ((x.sum x.neg).cov.sourceOperator a) := by
  have h : (x.sum x.neg).cov.group.translate g (x.rotOp t) - x.rotOp t =
      rc t • ((x.sum x.neg).cov.group.translate g (x.sum x.neg).op - (x.sum x.neg).op) := by
    simp only [BanachCycle.rotOp, map_add, map_smul, x.rotQ_translate]
    module
  rw [h, compose_smul_left]

theorem BanachCycle.rotOp_square (x : BanachCycle.{w} α β L) (t : I) :
    composeOperator (x.rotOp t) (x.rotOp t) - operatorId (x.sum x.neg).E =
      (rc t * rc t) • (composeOperator (x.sum x.neg).op (x.sum x.neg).op - operatorId (x.sum x.neg).E) := by
  have hQP : composeOperator x.rotQ (x.sum x.neg).op = -composeOperator (x.sum x.neg).op x.rotQ :=
    eq_neg_of_add_eq_zero_right x.rotQ_anticommute
  simp only [BanachCycle.rotOp, compose_add_left, compose_add_right, compose_smul_left, compose_smul_right,
    hQP, x.rotQ_sq]
  linear_combination (norm := module) (rs_mul_rs t) • operatorId (x.sum x.neg).E

def BanachCycle.rotPath (x : BanachCycle.{w} α β L) : (x.sum x.neg).OpPath where
  op := ⟨x.rotOp, (continuous_rc.smul continuous_const).add (continuous_rs.smul continuous_const)⟩
  module t := isModuleOperator_add (isModuleOperator_smul _ (x.sum x.neg).op_module)
    (isModuleOperator_smul _ x.rotQ_module)
  odd t := by
    change composeOperator (x.sum x.neg).grading (x.rotOp t) = -composeOperator (x.rotOp t) (x.sum x.neg).grading
    simp only [BanachCycle.rotOp, compose_add_left, compose_add_right, compose_smul_left, compose_smul_right,
      (x.sum x.neg).op_odd, x.rotQ_odd]
    module
  commutator t a := by
    change composeOperator (x.rotOp t) ((x.sum x.neg).cov.sourceOperator a) -
      composeOperator ((x.sum x.neg).cov.sourceOperator a) (x.rotOp t) ∈ _
    rw [x.rotOp_commutator]
    exact Submodule.smul_mem _ _ ((x.sum x.neg).defects.commutator a)
  conj t g a := by
    change composeOperator ((x.sum x.neg).cov.group.translate g (x.rotOp t) - x.rotOp t)
      ((x.sum x.neg).cov.sourceOperator a) ∈ _
    rw [x.rotOp_conj]
    exact Submodule.smul_mem _ _ ((x.sum x.neg).defects.localizedConjugate g a)
  conj_continuous a := by
    have hc : Continuous fun q : G × I => rc q.2 • composeOperator
        ((x.sum x.neg).cov.group.translate q.1 (x.sum x.neg).op - (x.sum x.neg).op)
        ((x.sum x.neg).cov.sourceOperator a) :=
      (continuous_rc.comp continuous_snd).smul
        (((x.sum x.neg).defects.continuous_localizedConjugate a).comp continuous_fst)
    exact hc.congr fun q => (x.rotOp_conj q.2 q.1 a).symm
  square t a := by
    change composeOperator (composeOperator (x.rotOp t) (x.rotOp t) - operatorId (x.sum x.neg).E)
      ((x.sum x.neg).cov.sourceOperator a) ∈ _
    rw [x.rotOp_square, compose_smul_left]
    exact Submodule.smul_mem _ _ ((x.sum x.neg).square a)

theorem BanachCycle.rotPath_zero (x : BanachCycle.{w} α β L) : x.rotPath.fiber 0 = x.sum x.neg :=
  BanachCycle.withOp_eq _ (by
    change rc 0 • (x.sum x.neg).op + rs 0 • x.rotQ = (x.sum x.neg).op
    rw [rc_zero, rs_zero, one_smul, zero_smul, add_zero]) _ _ _ _

theorem BanachCycle.rotOp_one (x : BanachCycle.{w} α β L) : x.rotOp 1 = x.rotQ := by
  rw [BanachCycle.rotOp, rc_one, rs_one, zero_smul, zero_add, one_smul]

theorem BanachCycle.rotPath_degenerate (x : BanachCycle.{w} α β L) : (x.rotPath.fiber 1).Degenerate where
  commute a := by
    change composeOperator (x.rotOp 1) ((x.sum x.neg).cov.sourceOperator a) =
      composeOperator ((x.sum x.neg).cov.sourceOperator a) (x.rotOp 1)
    rw [x.rotOp_one]
    exact x.rotQ_source a
  square a := by
    change composeOperator (composeOperator (x.rotOp 1) (x.rotOp 1) - operatorId (x.sum x.neg).E)
      ((x.sum x.neg).cov.sourceOperator a) = 0
    rw [x.rotOp_one, x.rotQ_sq, sub_self, compose_zero_left]
  invariant g a := by
    change composeOperator ((x.sum x.neg).cov.group.translate g (x.rotOp 1) - x.rotOp 1)
      ((x.sum x.neg).cov.sourceOperator a) = 0
    rw [x.rotOp_one, x.rotQ_translate, sub_self, compose_zero_left]

theorem BanachCycle.sum_neg_toKK (x : BanachCycle.{w} α β L) :
    (x.sum x.neg).toKK = (BanachCycle.zero.{w} α β L).toKK := by
  rw [← x.rotPath_zero, BanachCycle.toKK_eq_of_homotopy x.rotPath.homotopy]
  exact x.rotPath_degenerate.toKK_eq_zero

theorem BanachCycle.toKK_sum_congr {x x' y y' : BanachCycle.{w} α β L} (hx : x.toKK = x'.toKK)
    (hy : y.toKK = y'.toKK) : (x.sum y).toKK = (x'.sum y').toKK := by
  have h₁ : (x.sum y).toKK = (x'.sum y).toKK :=
    BanachCycle.eq_of_toKK_eq (fun z => (z.sum y).toKK)
      (fun _ _ h => BanachCycle.toKK_eq_of_homotopy (h.sum (BanachHomotopy.refl y)))
      (fun _ _ i => BanachCycle.toKK_eq_of_iso (i.sum (BanachCycle.Iso.refl y))) hx
  have h₂ : (x'.sum y).toKK = (x'.sum y').toKK :=
    BanachCycle.eq_of_toKK_eq (fun z => (x'.sum z).toKK)
      (fun _ _ h => BanachCycle.toKK_eq_of_homotopy ((BanachHomotopy.refl x').sum h))
      (fun _ _ i => BanachCycle.toKK_eq_of_iso ((BanachCycle.Iso.refl x').sum i)) hy
  exact h₁.trans h₂

theorem BanachCycle.toKK_neg_congr {x x' : BanachCycle.{w} α β L} (hx : x.toKK = x'.toKK) :
    x.neg.toKK = x'.neg.toKK :=
  BanachCycle.eq_of_toKK_eq (fun z => z.neg.toKK)
    (fun _ _ h => BanachCycle.toKK_eq_of_homotopy h.neg)
    (fun _ _ i => BanachCycle.toKK_eq_of_iso i.neg) hx

namespace BanachKK

instance : Zero (BanachKK.{w} α β L) := ⟨(BanachCycle.zero.{w} α β L).toKK⟩

instance : Add (BanachKK.{w} α β L) :=
  ⟨Quotient.map₂ BanachCycle.sum fun _ _ hx _ _ hy =>
    Quotient.exact (BanachCycle.toKK_sum_congr (Quotient.sound hx) (Quotient.sound hy))⟩

instance : Neg (BanachKK.{w} α β L) :=
  ⟨Quotient.map BanachCycle.neg fun _ _ hx => Quotient.exact (BanachCycle.toKK_neg_congr (Quotient.sound hx))⟩

theorem zero_def : (0 : BanachKK.{w} α β L) = (BanachCycle.zero.{w} α β L).toKK := rfl

theorem toKK_add (x y : BanachCycle.{w} α β L) : x.toKK + y.toKK = (x.sum y).toKK := rfl

theorem toKK_neg (x : BanachCycle.{w} α β L) : -x.toKK = x.neg.toKK := rfl

instance : AddCommGroup (BanachKK.{w} α β L) where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  add_assoc a b c := Quotient.inductionOn₃ a b c fun x y z =>
    BanachCycle.toKK_eq_of_iso (BanachCycle.sumAssoc x y z)
  zero_add a := Quotient.inductionOn a fun x => BanachCycle.toKK_eq_of_iso (BanachCycle.zeroSum x)
  add_zero a := Quotient.inductionOn a fun x =>
    (BanachCycle.toKK_eq_of_iso (BanachCycle.sumComm x _)).trans
      (BanachCycle.toKK_eq_of_iso (BanachCycle.zeroSum x))
  add_comm a b := Quotient.inductionOn₂ a b fun x y => BanachCycle.toKK_eq_of_iso (BanachCycle.sumComm x y)
  neg_add_cancel a := Quotient.inductionOn a fun x =>
    (BanachCycle.toKK_eq_of_iso (BanachCycle.sumComm x.neg x)).trans x.sum_neg_toKK
  nsmul := nsmulRec
  zsmul := zsmulRec

end BanachKK

end Cycles

end Bost.Lafforgue
