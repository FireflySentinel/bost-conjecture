module

public import Bost.Lafforgue.Poincare.EquivariantCommonSequence

@[expose] public section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

structure CompatibleOperator where
  raw : (ℂ × C.Amb) → (ℂ × C.Amb)
  op : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], C.region s p → (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p)
  embed : ∀ (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hz : C.region s p) (x : ℂ × C.wLp s p),
    C.hatEmbed s p (op s p hz x) = raw (C.hatEmbed s p x)

variable {C}

noncomputable def CompatibleOperator.sub (S T : C.CompatibleOperator) : C.CompatibleOperator where
  raw x := S.raw x-T.raw x
  op s p _ hz := S.op s p hz-T.op s p hz
  embed s p _inst hz x := by rw [sub_apply,map_sub,S.embed,T.embed]

noncomputable def CompatibleOperator.add (S T : C.CompatibleOperator) : C.CompatibleOperator where
  raw x := S.raw x+T.raw x
  op s p _ hz := S.op s p hz+T.op s p hz
  embed s p _inst hz x := by rw [add_apply,map_add,S.embed,T.embed]

noncomputable def CompatibleOperator.comp (S T : C.CompatibleOperator) : C.CompatibleOperator where
  raw x := S.raw (T.raw x)
  op s p _ hz := (S.op s p hz).comp (T.op s p hz)
  embed s p _inst hz x := by rw [comp_apply,S.embed,T.embed]

variable (C)

noncomputable def compatibleRank {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2)
    (hb : ∀ i,C.IsTestF (b i).2) : C.CompatibleOperator where
  raw := C.finRankOp a b
  op s p _inst hz := by
    let q := (1-p⁻¹)⁻¹
    letI : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
    letI : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
    exact C.hatTestRankOp (q := q) a b ha hb
  embed s p _inst hz x := by
    let q := (1-p⁻¹)⁻¹
    let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
    let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
    exact C.hatTestRankOp_embed (q := q) a b ha hb x

noncomputable def compatibleRegP {R φ A B}
    (r : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), C.CommonRegularizer R φ s p hz A B) : C.CompatibleOperator where
  raw := C.hatCutConvAmb R φ
  op s p _inst hz := (r s p hz).hatP
  embed s p _inst hz x := (r s p hz).hatP_raw x

noncomputable def compatibleRegL {R φ A B}
    (r : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), C.CommonRegularizer R φ s p hz A B) : C.CompatibleOperator where
  raw := C.hatCutConvD_Amb R φ
  op s p _inst hz := (r s p hz).L
  embed s p _inst hz x := (r s p hz).raw_L x

noncomputable def compatibleRegR {R φ A B}
    (r : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), C.CommonRegularizer R φ s p hz A B) : C.CompatibleOperator where
  raw := C.hatCutConvRightD_Amb R φ
  op s p _inst hz := (r s p hz).rightD
  embed s p _inst hz x := (r s p hz).raw_R x

theorem compatibleReg_approx {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hz : C.region s p)
    (S B : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p))
    (hS : AnticommutatorOn (C.Ehat s p) S B) (hSc : IsCompactOperator S) (hBc : IsCompactOperator B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (R : ℝ) (φ : ContDiffBump (0:V)) (A B' : ℝ)
      (r : ∀ s p [Fact (1 ≤ p)] (hz : C.region s p), C.CommonRegularizer R φ s p hz A B')
      (N : ℕ) (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2),
      let P := C.compatibleRegP r
      let L := C.compatibleRegL r
      let U := C.compatibleRegR r
      let T := C.compatibleRank a b ha hb
      0 < R ∧ ‖S-(P.comp (T.comp P)).op s p hz‖ ≤ ε ∧
        ‖B-((L.comp (T.comp P)).add (P.comp (T.comp U))).op s p hz‖ ≤ ε := by
  let q : ℝ≥0∞ := (1-p⁻¹)⁻¹
  let : p.HolderConjugate q := ENNReal.HolderConjugate.inv_one_sub_inv' Fact.out
  let : Fact (1 ≤ q) := ⟨by dsimp [q]; simp⟩
  have hqt : q ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hz.1).ne
  obtain ⟨φ,A,B',r,hA,hB,hφ,hφ1,hstrong⟩ := C.exists_commonRegularizerSequence
  let P := fun n => (r n s p hz).P
  let W := fun n => (r n s p hz).W
  let L := fun n => (r n s p hz).L
  let Q := fun n => C.hatLiftScalar (P n)
  let C' := fun n => C.hatConvGraphDefect hz (P n) (W n)
  have hP (n : ℕ) : ‖P n‖ ≤ A*Real.exp |s| := (r n s p hz).norm_P
  have hW (n : ℕ) : ‖W n‖ ≤ B'*Real.exp |s|/((n:ℝ)+1) := (r n s p hz).norm_W
  have hQnorm (n : ℕ) : ‖Q n‖ ≤ max 1 (A*Real.exp |s|) := (C.norm_hatLiftScalar_le (P n)).trans (max_le_max le_rfl (hP n))
  have hco (n : ℕ) (f : C.wLp s p) := (r n s p hz).P_ae f
  have hQ := C.hatLiftScalar_sequence_strong P (hstrong s p hz)
  have hD := C.cutConvDualMap_sequence_strong (q := q) hz.1 hz.2.1 hqt P φ hφ hφ1 hQnorm hco
  have hC := C.hatConvGraphDefect_sequence_tendsto hz P W hW (hstrong s p hz)
  have hRank (n : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p), IsRankSum T ∧ ‖Q n-T‖ < δ := by
    apply C.hatLiftScalar_rankSum_approx (P n) _ δ hδ
    intro η hη
    exact C.cutConvOp_rankSum_approx hz (GraphCutoff.contDiff_cut _).continuous (show 0 < 2*((n:ℝ)+1) by positivity)
      (fun x hx => GraphCutoff.cut_eq_zero (by positivity) hx.le) (φ n) (P n) (hco n) η hη
  let D := fun T : (ℂ × C.wLp s p) →L[ℂ] (ℂ × C.wLp s p) => ∃ (N : ℕ)
    (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i,C.IsTestF (a i).2) (hb : ∀ i,C.IsTestF (b i).2),
    T = (C.compatibleRank a b ha hb).op s p hz
  have hApprox (δ : ℝ) (hδ : 0 < δ) : ∃ T, D T ∧ ‖S-T‖ < δ := by
    obtain ⟨T,hT,hTn⟩ := compact_rankSum_approx S hSc Q (.of_forall hQnorm) hQ hRank (δ/2) (half_pos hδ)
    obtain ⟨N,a,b,ha,hb,hRn⟩ := C.rankSum_approx_hatTest (q := q) hz.1 hz.2.1 hqt T hT (δ/2) (half_pos hδ)
    let U := (C.compatibleRank a b ha hb).op s p hz
    refine ⟨U,⟨N,a,b,ha,hb,rfl⟩,?_⟩
    have hUn : ‖T-U‖ < δ/2 := hRn
    calc _ = ‖(S-T)+(T-U)‖ := by congr 1; abel
      _ ≤ ‖S-T‖+‖T-U‖ := norm_add_le _ _
      _ < δ := by linarith
  obtain ⟨n,T,hT,hSn,hBn⟩ := hS.exists_regularized_approx_explicit hSc hBc Q C' L hQnorm hQ hD hC
    (fun n => (r n s p hz).graph_L) (fun n => (r n s p hz).graph_R) D hApprox ε hε
  obtain ⟨N,a,b,ha,hb,rfl⟩ := hT
  exact ⟨(n:ℝ)+1,φ n,A,B',@r n,N,a,b,ha,hb,by positivity,hSn,hBn⟩

end Chart

end Bost.Lafforgue
