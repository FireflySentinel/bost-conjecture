module
public import Bost.Almost.DeRhamLocalTranspose
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem openWeightedMem_of_all_exponents (f : V → Lam V) (b : ℝ × Ioi (0:ℝ)) (hb : 1 < b.2.val)
    (h : ∀ (s r : ℝ), 1 < r → MemLp (fun x => wt s x • f x) (ENNReal.ofReal r) C.vol) :
    C.OpenWeightedMem f b :=
  ⟨univ ×ˢ Ioi 1,isOpen_univ.prod isOpen_Ioi,⟨mem_univ _,hb⟩,fun w hw _ => h (w.1/w.2) w.2 hw.2⟩

theorem conjExponent_gt_one {r : ℝ} (hr : 1 < r) : 1 < Real.conjExponent r := by
  unfold Real.conjExponent
  apply (lt_div_iff₀ (sub_pos.mpr hr)).mpr
  linarith

theorem real_exp_holderConjugate {r : ℝ} (hr : 1 < r) :
    (ENNReal.ofReal (Real.conjExponent r)).HolderConjugate (ENNReal.ofReal r) := by
  apply ENNReal.HolderConjugate.of_toReal
  have h := (Real.HolderConjugate.conjExponent hr).symm
  rw [ENNReal.toReal_ofReal h.pos.le,ENNReal.toReal_ofReal h.symm.pos.le]
  exact h

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp₁ : 1 < p) (hp : p ≠ ∞) (hq : q ≠ ∞)
    (y : testFormSubmodule (V := V))

def localKTransposeRaw : V → Lam V :=
  ((C.formTranspose (q := q) hp₁ hp (C.KOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) : V → Lam V)

def localETransposeRaw : V → Lam V :=
  ((C.formTranspose (q := q) hp₁ hp (C.EOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) : V → Lam V)

include hq in
theorem localKTransposeRaw_mem (u r : ℝ) (hr : 1 < r) :
    MemLp (fun x => wt u x • C.localKTransposeRaw (s := s) (q := q) hp₁ hp y x) (ENNReal.ofReal r) C.vol := by
  let p' := ENNReal.ofReal (Real.conjExponent r)
  let q' := ENNReal.ofReal r
  have hp' : 1 < p' := ENNReal.one_lt_ofReal.mpr (conjExponent_gt_one hr)
  let : Fact (1 ≤ p') := ⟨hp'.le⟩
  let : Fact (1 ≤ q') := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  let : p'.HolderConjugate q' := real_exp_holderConjugate hr
  let A := C.formTranspose (q := q') hp' ENNReal.ofReal_ne_top (C.KOp (s := -u) ENNReal.ofReal_ne_top)
    (C.testFormAmbientEmb (-(-u)) q' y)
  have he := C.localKTranspose_test_independent (s := s) (t := -u) (p := p) (q := q) (r := p') (v := q') hp₁ hp hp' ENNReal.ofReal_ne_top hq ENNReal.ofReal_ne_top y
  change (C.formTranspose (q := q) hp₁ hp (C.KOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) = A.val at he
  unfold localKTransposeRaw
  rw [he]
  have hA : MemLp (fun x => wt (-(-u)) x • (A.val : V → Lam V) x) q' C.vol := A.property
  generalize (A.val : C.Amb) = g at hA ⊢
  rw [neg_neg] at hA
  exact hA

include hq in
theorem localETransposeRaw_mem (u r : ℝ) (hr : 1 < r) :
    MemLp (fun x => wt u x • C.localETransposeRaw (s := s) (q := q) hp₁ hp y x) (ENNReal.ofReal r) C.vol := by
  let p' := ENNReal.ofReal (Real.conjExponent r)
  let q' := ENNReal.ofReal r
  have hp' : 1 < p' := ENNReal.one_lt_ofReal.mpr (conjExponent_gt_one hr)
  let : Fact (1 ≤ p') := ⟨hp'.le⟩
  let : Fact (1 ≤ q') := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  let : p'.HolderConjugate q' := real_exp_holderConjugate hr
  let A := C.formTranspose (q := q') hp' ENNReal.ofReal_ne_top (C.EOp (s := -u) ENNReal.ofReal_ne_top)
    (C.testFormAmbientEmb (-(-u)) q' y)
  have he := C.localETranspose_test_independent (s := s) (t := -u) (p := p) (q := q) (r := p') (v := q') hp₁ hp hp' ENNReal.ofReal_ne_top hq ENNReal.ofReal_ne_top y
  change (C.formTranspose (q := q) hp₁ hp (C.EOp (s := s) hp) (C.testFormAmbientEmb (-s) q y) : C.Amb) = A.val at he
  unfold localETransposeRaw
  rw [he]
  have hA : MemLp (fun x => wt (-(-u)) x • (A.val : V → Lam V) x) q' C.vol := A.property
  generalize (A.val : C.Amb) = g at hA ⊢
  rw [neg_neg] at hA
  exact hA

end Bost.Lafforgue.Chart
