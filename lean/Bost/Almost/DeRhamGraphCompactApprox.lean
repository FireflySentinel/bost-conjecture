module

public import Bost.Almost.DeRhamGraphRankApprox
public import Bost.Almost.DeRhamCorrectedGraphDefect

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue

theorem sum_graph_right {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W] (α β : ι → ℂ)
    (a b : ι → W) : ∑ i, (α i • a i,α i • b i) =
      (∑ i, α i • a i,∑ i, (α i • b i+β i • a i)-∑ i, β i • a i) := by
  refine Prod.ext (by rw [Prod.fst_sum]) ?_
  rw [Prod.snd_sum,Finset.sum_add_distrib,add_sub_cancel_right]

theorem sum_graph_left {ι W : Type*} [Fintype ι] [AddCommGroup W] [Module ℂ W] (α β : ι → ℂ)
    (a b : ι → W) : ∑ i, (α i • a i,α i • b i) =
      (∑ i, α i • a i,∑ i, (β i • a i+α i • b i)-∑ i, β i • a i) := by
  refine Prod.ext (by rw [Prod.fst_sum]) ?_
  rw [Prod.snd_sum,Finset.sum_add_distrib,add_sub_cancel_left]

theorem sub_sub_sub_eq_add_neg_one_smul {W : Type*} [AddCommGroup W] [Module ℂ W] (a b c d : W) :
    a-b-(c-d) = (a-c)+(-1:ℂ) • (b-d) := by
  rw [neg_one_smul]
  abel

theorem graph_left_matrix {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (B : Y →L[ℂ] X →L[ℂ] ℂ)
    (sep : ∀ y z : Y, (∀ x, B y x = B z x) → y = z) (D : Submodule ℂ (X × X))
    (hD : DenseRange (fun x : D => x.val.1)) (S H : X →L[ℂ] X) (S' H' : Y →L[ℂ] Y)
    (hS : ∀ y x, B (S' y) x = B y (S x)) (hH : ∀ y x, B (H' y) x = B y (H x)) (u y : Y × Y)
    (hu : ∀ v : D, B u.2 v.val.1 = B u.1 v.val.2)
    (hy : ∀ v : D, B y.2 (S v.val.1) = B y.1 (H v.val.1-S v.val.2))
    (pair : ∀ v : D, B u.1 v.val.1 = B y.1 (S v.val.1)) :
    u = (S' y.1,H' y.1-S' y.2) := by
  have hfirst : u.1 = S' y.1 := by
    refine sep _ _ fun x => ?_
    have hc : IsClosed {v | B u.1 v = B (S' y.1) v} :=
      isClosed_eq (B u.1).continuous (B (S' y.1)).continuous
    exact DenseRange.induction_on hD x hc fun v => (pair v).trans (hS y.1 v.val.1).symm
  refine Prod.ext hfirst (sep _ _ fun x => ?_)
  have hc : IsClosed {v | B u.2 v = B (H' y.1-S' y.2) v} :=
    isClosed_eq (B u.2).continuous (B (H' y.1-S' y.2)).continuous
  refine DenseRange.induction_on hD x hc fun v => ?_
  have h := hy v
  rw [map_sub] at h
  rw [hu,hfirst,hS,map_sub,_root_.sub_apply,hH,hS]
  linear_combination h

theorem graph_left_matrix_pair {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (hB : ‖B‖ ≤ 1)
    (hD : IsClosed (D : Set (X × X))) (hE : IsClosed (pairingDualGraph B D : Set (Y × Y)))
    (sep : ∀ y z : Y, (∀ x, B y x = B z x) → y = z) (dense : DenseRange (fun x : D => x.val.1))
    (T : (graphBanachPair B D (pairingDualGraph B D) hB hD hE).Operator)
    (hT : (graphBanachPair B D (pairingDualGraph B D) hB hD hE).IsModuleOperator T)
    (S H : X →L[ℂ] X) (S' H' : Y →L[ℂ] Y) (hS : ∀ y x, B (S' y) x = B y (S x))
    (hH : ∀ y x, B (H' y) x = B y (H x))
    (hR : ∀ v : D, (show D from T.2 v).val = (S v.val.1,H v.val.1-S v.val.2))
    (y : pairingDualGraph B D) :
    (show pairingDualGraph B D from T.1 y).val = (S' y.val.1,H' y.val.1-S' y.val.2) :=
  graph_left_matrix B sep D dense S H S' H' hS hH (show pairingDualGraph B D from T.1 y).val y.val
    (fun v => (show pairingDualGraph B D from T.1 y).property v.val v.property)
    (fun v => (congrArg (fun w : X × X => B y.val.2 w.1 = B y.val.1 w.2) (hR v)).mp
      (y.property (show D from T.2 v).val (show D from T.2 v).property))
    (fun v => (hT.pairing y v).trans (congrArg (fun w : X × X => B y.val.1 w.1) (hR v)))

theorem graphMatrix_difference {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S F H G : X →L[ℂ] X) (v : X × X) :
    (S v.1,H v.1-S v.2)-(F v.1,G v.1-F v.2) = graphMatrix (S-F) (H-G) (-1) v := by
  rw [graphMatrix_apply,_root_.sub_apply,_root_.sub_apply,_root_.sub_apply]
  exact Prod.ext rfl (sub_sub_sub_eq_add_neg_one_smul (H v.1) (S v.2) (G v.1) (F v.2))

theorem graph_pair_sub_right {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (E : Submodule ℂ (Y × Y)) (hB : ‖B‖ ≤ 1)
    (hD : IsClosed (D : Set (X × X))) (hE : IsClosed (E : Set (Y × Y)))
    (T K : (graphBanachPair B D E hB hD hE).Operator) (v : D) (a b : X × X)
    (ha : (show D from T.2 v).val = a) (hb : (show D from K.2 v).val = b) :
    (show D from (T-K).2 v).val = a-b := by
  rw [← ha,← hb]
  rfl

theorem graph_pair_sub_left {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X)) (E : Submodule ℂ (Y × Y)) (hB : ‖B‖ ≤ 1)
    (hD : IsClosed (D : Set (X × X))) (hE : IsClosed (E : Set (Y × Y)))
    (T K : (graphBanachPair B D E hB hD hE).Operator) (v : E) (a b : Y × Y)
    (ha : (show E from T.1 v).val = a) (hb : (show E from K.1 v).val = b) :
    (show E from (T-K).1 v).val = a-b := by
  rw [← ha,← hb]
  rfl

namespace Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞)

local notation "X" => C.wLp s p
local notation "Y" => C.wLp (-s) q
local notation "D" => C.Edom s p
local notation "D'" => C.EdomDual (s := s) (p := p) (q := q)
local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "Tr" => C.formTranspose (s := s) (p := p) (q := q) hp1 hpt
local notation "E" => C.deRhamPair (s := s) (p := p) (q := q)

theorem rankSum_right {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : D) (u : Finset (Fin n)) :
    ((∑ i ∈ u, (E).rankOne (x i) (y i) : (E).Operator).2 v).val =
      ∑ i ∈ u, (((E).rankOne (x i) (y i)).2 v).val := by
  induction u using Finset.cons_induction with
  | empty => rfl
  | cons c u hc ih =>
    rw [Finset.sum_cons,Finset.sum_cons,← ih]
    rfl

theorem rankSum_left {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : D') (u : Finset (Fin n)) :
    ((∑ i ∈ u, (E).rankOne (x i) (y i) : (E).Operator).1 v).val =
      ∑ i ∈ u, (((E).rankOne (x i) (y i)).1 v).val := by
  induction u using Finset.cons_induction with
  | empty => rfl
  | cons c u hc ih =>
    rw [Finset.sum_cons,Finset.sum_cons,← ih]
    rfl

theorem plainRank_apply {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : X) :
    C.plainRank x y v = ∑ i, B (y i).val.1 v • (x i).val.1 := by
  simp only [plainRank,_root_.sum_apply,smulRight_apply]

theorem plainRankDefect_apply {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : X) :
    C.plainRankDefect x y v = ∑ i, (B (y i).val.1 v • (x i).val.2+B (y i).val.2 v • (x i).val.1) := by
  simp only [plainRankDefect,_root_.sum_apply,_root_.add_apply,smulRight_apply]

theorem plainRank_pair_right {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : D) :
    ((∑ i, (E).rankOne (x i) (y i) : (E).Operator).2 v).val =
      (C.plainRank x y v.val.1,C.plainRankDefect x y v.val.1-C.plainRank x y v.val.2) := by
  rw [C.rankSum_right x y v]
  have he (i : Fin n) : B (y i).val.2 v.val.1 = B (y i).val.1 v.val.2 := (y i).property v.val v.property
  refine (sum_graph_right (fun i => B (y i).val.1 v.val.1) (fun i => B (y i).val.2 v.val.1)
    (fun i => (x i).val.1) (fun i => (x i).val.2)).trans
    (Prod.ext (C.plainRank_apply x y v.val.1).symm
      (congrArg₂ (fun a b => a-b) (C.plainRankDefect_apply x y v.val.1).symm
        ((C.plainRank_apply x y v.val.2).trans
          (Finset.sum_congr rfl fun i _ => congrArg (· • (x i).val.1) (he i).symm)).symm))

theorem plainRank_transpose {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : Y) :
    Tr (C.plainRank x y) v = ∑ i, B v (x i).val.1 • (y i).val.1 := by
  apply C.formPair_unique hp1 hpt
  intro w
  rw [C.formTranspose_pair]
  simp only [plainRank,_root_.sum_apply,smulRight_apply,map_sum,map_smul,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem plainRankDefect_transpose {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : Y) :
    Tr (C.plainRankDefect x y) v =
      ∑ i, (B v (x i).val.2 • (y i).val.1 + B v (x i).val.1 • (y i).val.2) := by
  apply C.formPair_unique hp1 hpt
  intro w
  rw [C.formTranspose_pair]
  simp only [plainRankDefect,_root_.sum_apply,smulRight_apply,add_apply,map_sum,map_smul,map_add,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem plainRank_pair_left {n : ℕ} (x : Fin n → D) (y : Fin n → D') (v : D') :
    ((∑ i, (E).rankOne (x i) (y i) : (E).Operator).1 v).val =
      (Tr (C.plainRank x y) v.val.1,Tr (C.plainRankDefect x y) v.val.1-Tr (C.plainRank x y) v.val.2) := by
  rw [C.rankSum_left x y v]
  have he (i : Fin n) : B v.val.1 (x i).val.2=B v.val.2 (x i).val.1 := (v.property (x i).val (x i).property).symm
  refine (sum_graph_left (fun i => B v.val.1 (x i).val.1) (fun i => B v.val.1 (x i).val.2)
    (fun i => (y i).val.1) (fun i => (y i).val.2)).trans
    (Prod.ext (C.plainRank_transpose hp1 hpt x y v.val.1).symm
      (congrArg₂ (fun a b => a-b) (C.plainRankDefect_transpose hp1 hpt x y v.val.1).symm
        ((C.plainRank_transpose hp1 hpt x y v.val.2).trans
          (Finset.sum_congr rfl fun i _ => congrArg (· • (y i).val.1) (he i).symm)).symm))

theorem formTranspose_sub (T U : X →L[ℂ] X) : Tr (T-U)=Tr T-Tr U := by
  refine ContinuousLinearMap.ext fun y => ?_
  apply C.formPair_unique hp1 hpt
  intro x
  simp only [C.formTranspose_pair,_root_.sub_apply,map_sub]

theorem plainGraph_left_matrix (T : (E).Operator) (hT : (E).IsModuleOperator T)
    (S H : X →L[ℂ] X) (hR : ∀ v : D, (T.2 v).val = (S v.val.1,H v.val.1-S v.val.2)) (y : D') :
    (T.1 y).val = (Tr S y.val.1,Tr H y.val.1-Tr S y.val.2) :=
  graph_left_matrix_pair B D (C.formBilinear_norm (s := s) (p := p) (q := q))
    ((C.testGraph s p).isClosed_topologicalClosure) (isClosed_pairingDualGraph _ _)
    (C.formPair_unique hp1 hpt) (C.plainGraph_first_dense hpt) T hT S H (Tr S) (Tr H)
    (C.formTranspose_pair hp1 hpt S) (C.formTranspose_pair hp1 hpt H) hR y

theorem plainGraph_pair_rank_error {n : ℕ} (x : Fin n → D) (y : Fin n → D')
    (T : (E).Operator) (S H : X →L[ℂ] X)
    (hTR : ∀ v : D, (T.2 v).val=(S v.val.1,H v.val.1-S v.val.2))
    (hTL : ∀ v : D', (T.1 v).val=(Tr S v.val.1,Tr H v.val.1-Tr S v.val.2))
    {ε : ℝ}
    (hS : ‖S-C.plainRank x y‖ ≤ ε) (hH : ‖H-C.plainRankDefect x y‖ ≤ ε) :
    ‖T-∑ i,(E).rankOne (x i) (y i)‖ ≤ 3*ε := by
  let F := C.plainRank x y
  let G := C.plainRankDefect x y
  let K : (E).Operator := ∑ i,(E).rankOne (x i) (y i)
  have hFt : ‖Tr S-Tr F‖ ≤ ε := by rw [← C.formTranspose_sub hp1 hpt]; exact (C.formTranspose_norm hp1 hpt _).trans hS
  have hGt : ‖Tr H-Tr G‖ ≤ ε := by rw [← C.formTranspose_sub hp1 hpt]; exact (C.formTranspose_norm hp1 hpt _).trans hH
  have hR : ∀ v : D, ((T-K).2 v).val=graphMatrix (S-F) (H-G) (-1) v.val := by
    intro v
    exact (graph_pair_sub_right B D (pairingDualGraph B D) (C.formBilinear_norm (s := s) (p := p) (q := q))
      ((C.testGraph s p).isClosed_topologicalClosure) (isClosed_pairingDualGraph _ _) T K v _ _
      (hTR v) (C.plainRank_pair_right x y v)).trans (graphMatrix_difference S F H G v.val)
  have hL : ∀ v : D', ((T-K).1 v).val=graphMatrix (Tr S-Tr F) (Tr H-Tr G) (-1) v.val := by
    intro v
    exact (graph_pair_sub_left B D (pairingDualGraph B D) (C.formBilinear_norm (s := s) (p := p) (q := q))
      ((C.testGraph s p).isClosed_topologicalClosure) (isClosed_pairingDualGraph _ _) T K v _ _
      (hTL v) (C.plainRank_pair_left hp1 hpt x y v)).trans
      (graphMatrix_difference (Tr S) (Tr F) (Tr H) (Tr G) v.val)
  apply max_le
  · exact (graphOperator_matrix_norm D' (T-K).1 (Tr S-Tr F) (Tr H-Tr G) (-1) hL).trans
      (by rw [norm_neg,norm_one]; linarith)
  · exact (graphOperator_matrix_norm D (T-K).2 (S-F) (H-G) (-1) hR).trans
      (by rw [norm_neg,norm_one]; linarith)

end Chart

end Bost.Lafforgue
