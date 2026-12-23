module

public import Bost.Lafforgue.Banach.Cycle

@[expose] public section

noncomputable section
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] {E : BanachPair ℂ B}

theorem compose_assoc (T S R : E.Operator) :
    composeOperator (composeOperator T S) R = composeOperator T (composeOperator S R) := by
  apply Prod.ext
  · exact (mul_assoc R.1 S.1 T.1).symm
  · exact mul_assoc T.2 S.2 R.2

theorem compose_add_left (T T' S : E.Operator) :
    composeOperator (T + T') S = composeOperator T S + composeOperator T' S := by
  apply Prod.ext
  · exact mul_add S.1 T.1 T'.1
  · exact add_mul T.2 T'.2 S.2

theorem compose_add_right (T S S' : E.Operator) :
    composeOperator T (S + S') = composeOperator T S + composeOperator T S' := by
  apply Prod.ext
  · exact add_mul S.1 S'.1 T.1
  · exact mul_add T.2 S.2 S'.2

theorem compose_sub_left (T T' S : E.Operator) :
    composeOperator (T - T') S = composeOperator T S - composeOperator T' S := by
  apply Prod.ext
  · exact mul_sub S.1 T.1 T'.1
  · exact sub_mul T.2 T'.2 S.2

theorem compose_sub_right (T S S' : E.Operator) :
    composeOperator T (S - S') = composeOperator T S - composeOperator T S' := by
  apply Prod.ext
  · exact sub_mul S.1 S'.1 T.1
  · exact mul_sub T.2 S.2 S'.2

theorem compose_neg_left (T S : E.Operator) :
    composeOperator (-T) S = -composeOperator T S := by
  apply Prod.ext
  · exact mul_neg S.1 T.1
  · exact neg_mul T.2 S.2

theorem compose_neg_right (T S : E.Operator) :
    composeOperator T (-S) = -composeOperator T S := by
  apply Prod.ext
  · exact neg_mul S.1 T.1
  · exact mul_neg T.2 S.2

theorem compose_smul_left (c : ℂ) (T S : E.Operator) :
    composeOperator (c • T) S = c • composeOperator T S := by
  apply Prod.ext
  · exact mul_smul_comm c S.1 T.1
  · exact smul_mul_assoc c T.2 S.2

theorem compose_smul_right (c : ℂ) (T S : E.Operator) :
    composeOperator T (c • S) = c • composeOperator T S := by
  apply Prod.ext
  · exact smul_mul_assoc c S.1 T.1
  · exact mul_smul_comm c T.2 S.2

theorem continuous_compose {X : Type*} [TopologicalSpace X] {f g : X → E.Operator}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z => composeOperator (f z) (g z) :=
  (hg.fst.mul hf.fst).prodMk (hf.snd.mul hg.snd)

theorem isModuleOperator_add {T S : E.Operator} (hT : E.IsModuleOperator T) (hS : E.IsModuleOperator S) :
    E.IsModuleOperator (T + S) where
  left_linear b x := by
    change T.1 (E.left b x) + S.1 (E.left b x) = E.left b (T.1 x + S.1 x)
    rw [hT.left_linear, hS.left_linear, map_add]
  right_linear b x := by
    change T.2 (E.right b x) + S.2 (E.right b x) = E.right b (T.2 x + S.2 x)
    rw [hT.right_linear, hS.right_linear, map_add]
  pairing x y := by
    change E.pairing (T.1 x + S.1 x) y = E.pairing x (T.2 y + S.2 y)
    rw [map_add, add_apply, map_add, hT.pairing, hS.pairing]

theorem isModuleOperator_smul (c : ℂ) {T : E.Operator} (hT : E.IsModuleOperator T) :
    E.IsModuleOperator (c • T) where
  left_linear b x := by
    change c • T.1 (E.left b x) = E.left b (c • T.1 x)
    rw [hT.left_linear, map_smul]
  right_linear b x := by
    change c • T.2 (E.right b x) = E.right b (c • T.2 x)
    rw [hT.right_linear, map_smul]
  pairing x y := by
    change E.pairing (c • T.1 x) y = E.pairing x (c • T.2 y)
    rw [map_smul, smul_apply, map_smul, hT.pairing]

theorem isModuleOperator_neg {T : E.Operator} (hT : E.IsModuleOperator T) : E.IsModuleOperator (-T) := by
  simpa using isModuleOperator_smul (-1) hT

theorem isModuleOperator_sub {T S : E.Operator} (hT : E.IsModuleOperator T) (hS : E.IsModuleOperator S) :
    E.IsModuleOperator (T - S) := by
  simpa [sub_eq_add_neg] using isModuleOperator_add hT (isModuleOperator_neg hS)

end Bost.Lafforgue
