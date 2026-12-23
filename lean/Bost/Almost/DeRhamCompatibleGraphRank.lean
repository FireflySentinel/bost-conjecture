module

public import Bost.Almost.DeRhamAmbientPolynomial
public import Bost.Almost.DeRhamGraphCompactApprox
public import Bost.Almost.DeRhamThetaGroupParameter

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair
open scoped ENNReal

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {N : ℕ} (u v : Fin N → testFormSubmodule (V := V))

def testFormRankRaw (u : testFormSubmodule (V := V)) : ℂ × (V → Lam V) :=
  (0,C.frmT u.val)

omit [MeasurableSpace V] [BorelSpace V] in
theorem testFormRankRaw_isTest (u : testFormSubmodule (V := V)) :
    C.IsTestF (C.testFormRankRaw u).2 := ⟨u.val,u.property,rfl⟩

def ambientFormTestRank : C.AmbientFormOperator where
  raw x := (C.finRankOp (C.testFormRankRaw ∘ u) (C.testFormRankRaw ∘ v) (0,x)).2
  op s p _ _ := by
    let q := (1-p⁻¹)⁻¹
    letI : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
    letI : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
    exact C.formTestRank (t := s) (p := p) (q := q) u v
  embed s p _ _ x := by
    let q := (1-p⁻¹)⁻¹
    let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
    let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
    let a := C.testFormRankRaw ∘ u
    let b := C.testFormRankRaw ∘ v
    let ha (i : Fin N) := C.testFormRankRaw_isTest (u i)
    let hb (i : Fin N) := C.testFormRankRaw_isTest (v i)
    rw [C.formTestRank_eq_hat (q := q) u v a b (fun _ => rfl) (fun _ => rfl) ha hb]
    exact congrArg Prod.snd (C.hatTestRankOp_embed (q := q) a b ha hb (0,x))

variable {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)

theorem AmbientFormOperator.norm_toAllWeight_op (T : C.AmbientFormOperator) :
    ‖T.toAllWeight.op s p hp‖=‖T.op s p hp‖ := by
  let A := T.op s p hp
  apply le_antisymm
  · apply opNorm_le_bound _ (norm_nonneg A)
    intro x
    change ‖((0:ℂ),A x.2)‖ ≤ ‖A‖*‖x‖
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact (A.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg A))
  · apply opNorm_le_bound _ (norm_nonneg (T.toAllWeight.op s p hp))
    intro x
    calc
      ‖A x‖ = ‖T.toAllWeight.op s p hp (0,x)‖ := by
        change _ = ‖((0:ℂ),A x)‖
        rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
      _ ≤ ‖T.toAllWeight.op s p hp‖*‖((0:ℂ),x)‖ := (T.toAllWeight.op s p hp).le_opNorm _
      _ = _ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem AllWeightOperator.normAt_of_weights (T : C.AllWeightOperator) (hp₁ : 1<p) :
    T.normAt C (s,p.toReal⁻¹)=‖T.op s p hp‖ := by
  have hval : 1<p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp).mpr hp₁
  have h : allWeightRegion (s,p.toReal⁻¹) :=
    ⟨inv_pos.mpr (zero_lt_one.trans hval),inv_lt_one_of_one_lt₀ hval⟩
  let : Fact (1 ≤ interpExponent p.toReal⁻¹) := ⟨(interpExponent_one_lt h.1 h.2).le⟩
  rw [T.normAt_eq C h]
  have he := interpExponent_recover hp₁ hp
  have hn {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) (e : r=p) :
      ‖T.op s r hr‖=‖T.op s p hp‖ := by
    subst r
    rfl
  exact hn _ he

variable [Fact (1 ≤ q)] [p.HolderConjugate q]

theorem ambientFormTestRank_op :
    (C.ambientFormTestRank u v).op s p hp = C.formTestRank (q := q) u v := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [(C.ambientFormTestRank u v).embed]
  let a := C.testFormRankRaw ∘ u
  let b := C.testFormRankRaw ∘ v
  let ha (i : Fin N) := C.testFormRankRaw_isTest (u i)
  let hb (i : Fin N) := C.testFormRankRaw_isTest (v i)
  rw [C.formTestRank_eq_hat (q := q) u v a b (fun _ => rfl) (fun _ => rfl) ha hb]
  exact (congrArg Prod.snd (C.hatTestRankOp_embed (q := q) a b ha hb (0,x))).symm

variable (b : Fin N → C.testDualCore)

def ambientGraphRank := C.ambientFormTestRank u (fun i => (b i).val.1)

def ambientGraphRankDefect :=
  (C.ambientFormTestRank (fun i => testFormDerivative (u i)) (fun i => (b i).val.1)).add
    (C.ambientFormTestRank u (fun i => (b i).val.2))

theorem ambientGraphRank_op :
    (C.ambientGraphRank u b).op s p hp =
      C.plainRank (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i)) :=
  C.ambientFormTestRank_op u (fun i => (b i).val.1) hp

theorem ambientGraphRankDefect_op :
    (C.ambientGraphRankDefect u b).op s p hp =
      C.plainRankDefect (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i)) := by
  change (C.ambientFormTestRank _ _).op s p hp+(C.ambientFormTestRank _ _).op s p hp=_
  rw [C.ambientFormTestRank_op (q := q),C.ambientFormTestRank_op (q := q)]
  simp only [formTestRank,plainRankDefect,Finset.sum_add_distrib]
  rfl

theorem allWeightGraphRank_error (S H : C.AmbientFormOperator) {ε : ℝ}
    (hS : ‖((S.sub (C.ambientGraphRank u b)).toAllWeight).op s p hp‖≤ε)
    (hH : ‖((H.sub (C.ambientGraphRankDefect u b)).toAllWeight).op s p hp‖≤ε) :
    ‖S.op s p hp-C.plainRank (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i))‖≤ε ∧
    ‖H.op s p hp-C.plainRankDefect (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i))‖≤ε := by
  rw [AmbientFormOperator.norm_toAllWeight_op C hp] at hS hH
  change ‖S.op s p hp-(C.ambientGraphRank u b).op s p hp‖≤ε at hS
  change ‖H.op s p hp-(C.ambientGraphRankDefect u b).op s p hp‖≤ε at hH
  rw [C.ambientGraphRank_op (q := q)] at hS
  rw [C.ambientGraphRankDefect_op (q := q)] at hH
  exact ⟨hS,hH⟩

theorem allWeightGraphRank_center_error (S H : C.AmbientFormOperator) {ε : ℝ}
    (hS : ‖S.op s p hp-C.plainRank (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i))‖≤ε)
    (hH : ‖H.op s p hp-C.plainRankDefect (fun i => C.testFormGraphEmb (u i)) (fun i => C.testDualGraphEmb (q := q) (b i))‖≤ε) :
    ‖((S.sub (C.ambientGraphRank u b)).toAllWeight).op s p hp‖≤ε ∧
    ‖((H.sub (C.ambientGraphRankDefect u b)).toAllWeight).op s p hp‖≤ε := by
  rw [AmbientFormOperator.norm_toAllWeight_op C hp,AmbientFormOperator.norm_toAllWeight_op C hp]
  change ‖S.op s p hp-(C.ambientGraphRank u b).op s p hp‖≤ε ∧
    ‖H.op s p hp-(C.ambientGraphRankDefect u b).op s p hp‖≤ε
  rw [C.ambientGraphRank_op (q := q),C.ambientGraphRankDefect_op (q := q)]
  exact ⟨hS,hH⟩

theorem allWeightGraphRank_eventually_small {W : Type*} [TopologicalSpace W]
    (S H : W → C.AmbientFormOperator) {w : W} {o : ℝ × ℝ} {δ B ε A : ℝ}
    (hδ : 0<δ) (hB : 0≤B) (hbox : ∀ x ∈ interpBox o δ, allWeightRegion x ∧ |x.1|≤B)
    (hA : 0<A) (hε : (8*Real.exp (4*B))*A<ε)
    (hS : ∀ᶠ z in 𝓝 w, ((S z).sub (C.ambientGraphRank u b)).toAllWeight.normAt C o≤A)
    (hH : ∀ᶠ z in 𝓝 w, ((H z).sub (C.ambientGraphRankDefect u b)).toAllWeight.normAt C o≤A)
    (hSc : ∀ i j, ContinuousAt (fun z => ((S z).sub (C.ambientGraphRank u b)).toAllWeight.normAt C (interpCorner o δ i j)) w)
    (hHc : ∀ i j, ContinuousAt (fun z => ((H z).sub (C.ambientGraphRankDefect u b)).toAllWeight.normAt C (interpCorner o δ i j)) w) :
    ∃ δ'>0, ∀ᶠ z in 𝓝 w, ∀ x ∈ interpBox o δ',
      ((S z).sub (C.ambientGraphRank u b)).toAllWeight.normAt C x≤ε ∧
      ((H z).sub (C.ambientGraphRankDefect u b)).toAllWeight.normAt C x≤ε := by
  obtain ⟨δS,hδS,hs⟩ := AllWeightOperator.normAt_eventually_small C
    (fun z => ((S z).sub (C.ambientGraphRank u b)).toAllWeight) hδ hB hbox hA hε hS hSc
  obtain ⟨δH,hδH,hh⟩ := AllWeightOperator.normAt_eventually_small C
    (fun z => ((H z).sub (C.ambientGraphRankDefect u b)).toAllWeight) hδ hB hbox hA hε hH hHc
  refine ⟨min δS δH,lt_min hδS hδH,?_⟩
  filter_upwards [hs,hh] with z hz hz'
  intro x hx
  exact ⟨hz x ⟨hx.1.trans (min_le_left _ _),hx.2.trans (min_le_left _ _)⟩,
    hz' x ⟨hx.1.trans (min_le_right _ _),hx.2.trans (min_le_right _ _)⟩⟩

end Bost.Lafforgue.Chart
