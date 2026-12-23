module

public import Bost.Lafforgue.Descent.IndexClass
public import Bost.Lafforgue.Descent.CompactFamily

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue


variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B]
  {Z : BanachPair ℂ B} {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A : Set X}

omit [CompleteSpace B] in
theorem norm_embZ_le {σ : Type} [Fintype σ] (T : Z.Right →L[ℂ] Z.Right) :
    ‖embZ (σ := σ) T‖ ≤ ‖T‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  rw [embZ_apply]
  exact norm_prod_le_iff.mpr ⟨(le_opNorm T w.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le w) (norm_nonneg _)), by simp; positivity⟩

omit [T2Space X] in
theorem exists_compression_bound {V : Type*} [NormedAddCommGroup V]
    {f : X → V} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖f x‖ * δ * ‖f x‖ < min 1 ε := by
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).bddAbove_image hf.norm.continuousOn
  let K := |M| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hbound : ∀ x, ‖f x‖ ≤ K := fun x =>
    (hM (Set.mem_image_of_mem _ (Set.mem_univ x))).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  let δ := min 1 ε / (2 * K * K)
  have hδ : 0 < δ := div_pos (lt_min one_pos hε) (by positivity)
  refine ⟨δ, hδ, fun x => ?_⟩
  calc
    ‖f x‖ * δ * ‖f x‖ ≤ K * δ * K :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hbound x) hδ.le) (hbound x)
        (norm_nonneg _) (by positivity)
    _ = min 1 ε / 2 := by
      dsimp [δ]
      field_simp
    _ < min 1 ε := by have := lt_min one_pos hε; linarith

omit [CompleteSpace B] in
theorem IndexProblem.exists_stepOne (hA : IsClosed A) (π : IndexProblem Z X A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (n : ℕ) (s : StepOne π (Fin n)), ∀ x, ‖embZ (π.Q x).2 *
      (kOp (π.P x).2 (π.Q x).2 - rowOp (s.y x) * colOp (s.ξ x)) * embZ (π.Q x).2‖ < ε := by
  let k : X → Z.Operator := fun x => composeOperator (composeOperator (π.Q x) (π.Q x - π.P x)) (π.Q x)
  have hk : Continuous k := by
    have hQl := continuous_fst.comp π.continuous_Q
    have hQr := continuous_snd.comp π.continuous_Q
    have hPl := continuous_fst.comp π.continuous_P
    have hPr := continuous_snd.comp π.continuous_P
    exact (hQl.mul ((hQl.sub hPl).mul hQl)).prodMk ((hQr.mul (hQr.sub hPr)).mul hQr)
  have hkK : ∀ x, k x ∈ Z.compactOperators := fun x =>
    compose_compact_right (π.module_Q x) (compose_compact_left (π.module_Q x)
      (show π.Q x - π.P x ∈ Z.compactOperators by
        simpa only [neg_sub] using Z.compactOperators.neg_mem (π.compact x)))
  have hkA : ∀ x ∈ A, k x = 0 := by
    intro x hx
    simp [k, π.boundary x hx, composeOperator]
  obtain ⟨δ, hδ, hbd⟩ := exists_compression_bound (continuous_snd.comp π.continuous_Q) hε
  obtain ⟨n, y, ξ, hy, hξ, hyA, hξA, h⟩ :=
    exists_rankOne_family_approx Z hA hk hkK hkA hδ
  have he (x : X) :
      ‖embZ (σ := Fin n) (π.Q x).2 *
      (kOp (π.P x).2 (π.Q x).2 - rowOp (fun i => y i x) * colOp (fun i => ξ i x)) *
      embZ (π.Q x).2‖ < min 1 ε := by
    have hkEq : kOp (σ := Fin n) (π.P x).2 (π.Q x).2 = embZ (k x).2 := by
      simp only [kOp, k, composeOperator, Prod.snd_sub, ← embZ_mul, ← embZ_sub, mul_sub, sub_mul,
        π.idem_Q_right]
    have hRank : rowOp (fun i => y i x) * colOp (fun i => ξ i x) =
        embZ (σ := Fin n) (∑ i, Z.rankOne (y i x) (ξ i x)).2 := by
      rw [rowOp_mul_colOp, Prod.snd_sum]
    have hmid : ‖kOp (σ := Fin n) (π.P x).2 (π.Q x).2 -
        rowOp (fun i => y i x) * colOp (fun i => ξ i x)‖ ≤ δ := by
      rw [hkEq, hRank, ← embZ_sub]
      exact (norm_embZ_le _).trans ((norm_snd_le (k x - ∑ i, Z.rankOne (y i x) (ξ i x))).trans (h x))
    refine ((norm_mul_le _ _).trans ?_).trans_lt (hbd x)
    exact mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul (norm_embZ_le _) hmid (norm_nonneg _) (norm_nonneg _)))
      (norm_embZ_le _) (norm_nonneg _) (by positivity)
  refine ⟨n, ⟨fun x i => y i x, fun x i => ξ i x, continuous_pi hy, continuous_pi hξ,
    fun x => (he x).trans_le (min_le_left _ _),
    fun x hx => funext fun i => hyA i x hx,
    fun x hx => funext fun i => hξA i x hx⟩, fun x => (he x).trans_le (min_le_right _ _)⟩
section CompactRight

variable {σ : Type} [Fintype σ] [DecidableEq σ]

local notation "E" => YR Z σ →L[ℂ] YR Z σ

omit [CompleteSpace B] [DecidableEq σ] in
theorem yrank_smul_left (c : ℂ) (y : YR Z σ) (ξ : YL Z σ) :
    yrank (c • y) ξ = c • yrank y ξ := by
  apply ContinuousLinearMap.ext
  intro w
  simp [map_smul]

omit [CompleteSpace B] [DecidableEq σ] in
theorem yrank_smul_right (c : ℂ) (y : YR Z σ) (ξ : YL Z σ) :
    yrank y (c • ξ) = c • yrank y ξ := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [yrank_apply, map_smul, _root_.smul_apply]

def rightCompact (Z : BanachPair ℂ B) (σ : Type) [Fintype σ] :
    Submodule ℂ (YR Z σ →L[ℂ] YR Z σ) :=
  (Submodule.span ℂ (Set.range fun p : YR Z σ × YL Z σ => yrank p.1 p.2)).topologicalClosure

omit [CompleteSpace B] [DecidableEq σ] in
theorem yrank_mem_rightCompact (y : YR Z σ) (ξ : YL Z σ) :
    yrank y ξ ∈ rightCompact Z σ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(y, ξ), rfl⟩)

omit [CompleteSpace B] [DecidableEq σ] in
theorem map_rightCompact (F : E →L[ℂ] E)
    (hF : ∀ y ξ, F (yrank y ξ) ∈ rightCompact Z σ)
    {T : E} (hT : T ∈ rightCompact Z σ) :
    F T ∈ rightCompact Z σ := by
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _ :
    IsClosed (rightCompact Z σ : Set E)).preimage F.continuous) hT
  intro T hT
  change T ∈ Submodule.span ℂ (Set.range fun p : YR Z σ × YL Z σ => yrank p.1 p.2) at hT
  change F T ∈ rightCompact Z σ
  induction hT using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨⟨y, ξ⟩, rfl⟩ := hS
    exact hF y ξ
  | zero => rw [map_zero]; exact (rightCompact Z σ).zero_mem
  | add S R _ _ hS hR => rw [map_add]; exact (rightCompact Z σ).add_mem hS hR
  | smul c S _ hS => rw [map_smul]; exact (rightCompact Z σ).smul_mem c hS

omit [CompleteSpace B] [DecidableEq σ] in
theorem mul_rightCompact {T S : E} (hT : RLin T) (hS : S ∈ rightCompact Z σ) :
    T * S ∈ rightCompact Z σ := by
  refine map_rightCompact (ContinuousLinearMap.compL ℂ (YR Z σ) (YR Z σ) (YR Z σ) T) (fun y ξ => ?_) hS
  change T * yrank y ξ ∈ rightCompact Z σ
  have he : T * yrank y ξ = yrank (T y) ξ := by
    apply ContinuousLinearMap.ext
    intro w
    rw [mul_apply_eq_comp, yrank_apply, yrank_apply, hT]
  rw [he]
  exact yrank_mem_rightCompact _ _

omit [CompleteSpace B] [DecidableEq σ] in
theorem rightCompact_mul_embZ {S : E} (hS : S ∈ rightCompact Z σ)
    {T : Z.Operator} (hT : Z.IsModuleOperator T) :
    S * embZ T.2 ∈ rightCompact Z σ := by
  refine map_rightCompact ((ContinuousLinearMap.compL ℂ (YR Z σ) (YR Z σ) (YR Z σ)).flip (embZ T.2)) (fun y ξ => ?_) hS
  change yrank y ξ * embZ T.2 ∈ rightCompact Z σ
  have he : yrank y ξ * embZ T.2 = yrank y (zL (T.1 ξ.1)) := by
    apply ContinuousLinearMap.ext
    intro w
    simp [mul_apply_eq_comp, zL, ← hT.pairing]
  rw [he]
  exact yrank_mem_rightCompact _ _

omit [CompleteSpace B] [DecidableEq σ] in
theorem embZ_mem_rightCompact {T : Z.Operator} (hT : T ∈ Z.compactOperators) :
    embZ (σ := σ) T.2 ∈ rightCompact Z σ := by
  let F : Z.Operator →L[ℂ] E :=
    ((ContinuousLinearMap.compL ℂ (YR Z σ) Z.Right (YR Z σ)
      (ContinuousLinearMap.inl ℂ Z.Right (σ → BanachUnitization ℂ B))).comp
      ((ContinuousLinearMap.compL ℂ (YR Z σ) Z.Right Z.Right).flip
        (ContinuousLinearMap.fst ℂ Z.Right (σ → BanachUnitization ℂ B)))).comp
        (ContinuousLinearMap.snd ℂ (Z.Left →L[ℂ] Z.Left) (Z.Right →L[ℂ] Z.Right))
  apply closure_minimal _ ((Submodule.isClosed_topologicalClosure _ :
    IsClosed (rightCompact Z σ : Set E)).preimage F.continuous) hT
  intro T hT
  change T ∈ Submodule.span ℂ (Set.range fun p : Z.Right × Z.Left => Z.rankOne p.1 p.2) at hT
  change F T ∈ rightCompact Z σ
  induction hT using Submodule.span_induction with
  | mem S hS =>
    obtain ⟨⟨y, ξ⟩, rfl⟩ := hS
    change embZ (Z.rankOne y ξ).2 ∈ rightCompact Z σ
    rw [← yrank_zR_zL]
    exact yrank_mem_rightCompact _ _
  | zero => rw [map_zero]; exact (rightCompact Z σ).zero_mem
  | add S R _ _ hS hR => rw [map_add]; exact (rightCompact Z σ).add_mem hS hR
  | smul c S _ hS => rw [map_smul]; exact (rightCompact Z σ).smul_mem c hS

omit [CompleteSpace B] in
theorem rowOp_mem_rightCompact (y : σ → Z.Right) : rowOp y ∈ rightCompact Z σ :=
  (rightCompact Z σ).sum_mem fun _ _ => yrank_mem_rightCompact _ _

omit [CompleteSpace B] in
theorem colOp_mem_rightCompact (ξ : σ → Z.Left) : colOp ξ ∈ rightCompact Z σ :=
  (rightCompact Z σ).sum_mem fun _ _ => yrank_mem_rightCompact _ _

omit [CompactSpace X] [T2Space X] in
theorem StepOne.q_sub_iota_mem {π : IndexProblem Z X A} (s : StepOne π σ) (x : X) :
    s.q x - iotaD ∈ rightCompact Z σ := by
  let P : E := embZ (π.P x).2
  let Q : E := embZ (π.Q x).2
  let Y : E := rowOp (s.y x)
  let C : E := colOp (s.ξ x)
  let V : E := vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x)
  let W : E := Ring.inverse V
  have hP : RLin P := rlin_embZ (π.rightLinear_P x)
  have hQ : RLin Q := rlin_embZ (π.rightLinear_Q x)
  have hY : RLin Y := rlin_rowOp _
  have hC : RLin C := rlin_colOp _
  have hp : P * P = P := by dsimp [P]; rw [← embZ_mul, π.idem_P_right]
  have hq : Q * Q = Q := by dsimp [Q]; rw [← embZ_mul, π.idem_Q_right]
  have hv : V = 1 - Q * (Q - Q * P * Q - Y * C) * Q := rfl
  have hW : RLin W := (rlin_one.sub ((hQ.mul ((hQ.sub ((hQ.mul hP).mul hQ)).sub
    (hY.mul hC))).mul hQ)).inverse
  have hpd : P - P * Q * P ∈ rightCompact Z σ := by
    let k := composeOperator (composeOperator (π.P x) (π.P x - π.Q x)) (π.P x)
    have hk := compose_compact_right (π.module_P x) (compose_compact_left (π.module_P x) (π.compact x))
    convert embZ_mem_rightCompact (σ := σ) hk using 1
    simp only [P, Q, composeOperator, Prod.snd_sub, ← embZ_mul, ← embZ_sub, mul_sub, sub_mul,
      π.idem_P_right]
  have hqd : Q - Q * P * Q ∈ rightCompact Z σ := by
    have hdiff : π.Q x - π.P x ∈ Z.compactOperators := by
      simpa only [neg_sub] using Z.compactOperators.neg_mem (π.compact x)
    have hk := compose_compact_right (π.module_Q x) (compose_compact_left (π.module_Q x) hdiff)
    convert embZ_mem_rightCompact (σ := σ) hk using 1
    simp only [P, Q, composeOperator, Prod.snd_sub, ← embZ_mul, ← embZ_sub, mul_sub, sub_mul,
      π.idem_Q_right]
  have hdc : Q * (Q - Q * P * Q - Y * C) * Q ∈ rightCompact Z σ :=
    rightCompact_mul_embZ (mul_rightCompact hQ ((rightCompact Z σ).sub_mem hqd
      (mul_rightCompact hY (colOp_mem_rightCompact _)))) (π.module_Q x)
  have hvu : IsUnit V := isUnit_one_sub_of_norm_lt_one (R := E) (s.small_v x)
  have hWV : W * V = 1 := Ring.inverse_mul_cancel _ hvu
  have hWd : W - 1 = W * (Q * (Q - Q * P * Q - Y * C) * Q) := by
    rw [← sub_sub_cancel 1 (Q * (Q - Q * P * Q - Y * C) * Q), ← hv, mul_sub, mul_one, hWV]
  have hWc : W - 1 ∈ rightCompact Z σ := by rw [hWd]; exact mul_rightCompact hW hdc
  have h1 : C * Q * P ∈ rightCompact Z σ :=
    rightCompact_mul_embZ (rightCompact_mul_embZ (colOp_mem_rightCompact _) (π.module_Q x)) (π.module_P x)
  have h2 : (P + C) * Q * (W - 1) * Q * P ∈ rightCompact Z σ :=
    rightCompact_mul_embZ (rightCompact_mul_embZ (mul_rightCompact ((hP.add hC).mul hQ) hWc)
      (π.module_Q x)) (π.module_P x)
  have h3 : (P + C) * Q * W * Q * Y ∈ rightCompact Z σ :=
    mul_rightCompact ((((hP.add hC).mul hQ).mul hW).mul hQ) (rowOp_mem_rightCompact _)
  have heq : s.q x - iotaD = (P - P * Q * P) - C * Q * P -
      (P + C) * Q * (W - 1) * Q * P - (P + C) * Q * W * Q * Y := by
    change P + iotaD - ((P + C) * Q * W) * (Q * (P + Y)) - iotaD = _
    calc
      _ = P - ((P + C) * Q * W) * (Q * (P + Y)) := by abel
      _ = P - ((P + C) * Q * (W - 1)) * (Q * P) -
          (P + C) * (Q * Q) * P - (P + C) * Q * W * Q * Y := by noncomm_ring
      _ = _ := by rw [hq]; noncomm_ring
  rw [heq]
  exact (rightCompact Z σ).sub_mem ((rightCompact Z σ).sub_mem
    ((rightCompact Z σ).sub_mem hpd h1) h2) h3

omit [CompactSpace X] [T2Space X] in
theorem StepOne.continuous_q {π : IndexProblem Z X A} (s : StepOne π σ) :
    Continuous s.q := by
  have hP := IndexData.continuous_embZ_comp (σ := σ) (continuous_snd.comp π.continuous_P)
  have hQ := IndexData.continuous_embZ_comp (σ := σ) (continuous_snd.comp π.continuous_Q)
  have hR := IndexData.continuous_rowOp_comp s.continuous_y
  have hS := IndexData.continuous_colOp_comp s.continuous_ξ
  have hV : Continuous fun x => vOp (π.P x).2 (π.Q x).2 (s.y x) (s.ξ x) :=
    continuous_const.sub ((hQ.mul ((hQ.sub ((hQ.mul hP).mul hQ)).sub (hR.mul hS))).mul hQ)
  have hW := IndexData.continuous_inverse_comp hV (fun x =>
    isUnit_one_sub_of_norm_lt_one (R := E) (s.small_v x))
  exact (hP.add continuous_const).sub ((((hP.add hS).mul hQ).mul hW).mul (hQ.mul (hP.add hR)))

omit [CompleteSpace B] [CompactSpace X] [T2Space X] in
theorem StepOne.q_boundary {π : IndexProblem Z X A} (s : StepOne π σ) {x : X}
    (hx : x ∈ A) : s.q x = iotaD := by
  rw [StepOne.q, s.boundary_y x hx, s.boundary_ξ x hx, π.boundary x hx]
  exact qOp_boundary (π.idem_Q_right x)

omit [CompleteSpace B] [DecidableEq σ] in
theorem yrank_approx {T : YR Z σ →L[ℂ] YR Z σ} (hT : T ∈ rightCompact Z σ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (y : Fin m → YR Z σ) (ξ : Fin m → YL Z σ),
        ‖T - ∑ i, yrank (y i) (ξ i)‖ < δ := by
  apply exists_rank_sum_lt (R := YR Z σ) (L := YL Z σ) (V := YR Z σ →L[ℂ] YR Z σ)
    (rank := yrank (Z := Z) (σ := σ)) (T := T)
  · intro c y ξ
    exact yrank_smul_left c y ξ
  · exact hT
  · exact hδ

end CompactRight

theorem StepOne.exists_indexData (hA : IsClosed A) {π : IndexProblem Z X A} {σ : Type}
    [Fintype σ] [DecidableEq σ] (s : StepOne π σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (d : IndexData π σ (Fin m)), d.toStepOne = s ∧
      ∀ x, ‖d.q x * (d.q x - sigOp (d.y' x) (d.ξ' x)) * d.q x‖ < ε := by
  obtain ⟨δ, hδ, hbd⟩ := exists_compression_bound s.continuous_q hε
  have hpoint : ∀ x : X, ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (y : Fin m → YR Z σ) (ξ : Fin m → YL Z σ),
        ‖s.q x - iotaD - ∑ i, yrank (y i) (ξ i)‖ < δ := fun x δ hδ' =>
    yrank_approx (s.q_sub_iota_mem x) hδ'
  have hc : Continuous fun x => s.q x - iotaD := s.continuous_q.sub continuous_const
  have hz : ∀ x ∈ A, s.q x - iotaD = 0 := fun x hx => by rw [s.q_boundary hx, sub_self]
  obtain ⟨m, y, ξ, hy, hξ, hyA, hξA, h⟩ :=
    exists_rank_family_approx (R := YR Z σ) (L := YL Z σ) (V := YR Z σ →L[ℂ] YR Z σ)
      (yrank (Z := Z) (σ := σ)) (fun c y ξ => yrank_smul_left c y ξ)
      (fun c y ξ => yrank_smul_right c y ξ) (k := fun x => s.q x - iotaD) hA hc hpoint hz hδ
  let yy : X → σ ⊕ Fin m → YR Z σ := fun x => Sum.elim stdR (fun i => y i x)
  let xx : X → σ ⊕ Fin m → YL Z σ := fun x => Sum.elim stdL (fun i => ξ i x)
  have he (x : X) : ‖s.q x * (s.q x - sigOp (yy x) (xx x)) * s.q x‖ < min 1 ε := by
    have hsig : sigOp (yy x) (xx x) = iotaD + ∑ i, yrank (y i x) (ξ i x) := by
      simp [sigOp, yy, xx, Fintype.sum_sum_type, sum_yrank_std]
    have hmid : ‖s.q x - sigOp (yy x) (xx x)‖ ≤ δ := by
      rw [hsig, ← sub_sub]
      exact h x
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hmid (norm_nonneg _)))
      (norm_nonneg _))).trans_lt (hbd x)
  let d : IndexData π σ (Fin m) :=
    { toStepOne := s
      y' := yy
      ξ' := xx
      continuous_y' := by
        refine continuous_pi fun i => ?_
        rcases i with i | i
        · exact continuous_const
        · exact hy i
      continuous_ξ' := by
        refine continuous_pi fun i => ?_
        rcases i with i | i
        · exact continuous_const
        · exact hξ i
      small_c := fun x => (he x).trans_le (min_le_left _ _)
      boundary_y' := by
        intro x hx
        funext i
        rcases i with i | i
        · rfl
        · exact hyA i x hx
      boundary_ξ' := by
        intro x hx
        funext i
        rcases i with i | i
        · rfl
        · exact hξA i x hx }
  exact ⟨m, d, rfl, fun x => (he x).trans_le (min_le_right _ _)⟩

end Bost.Lafforgue
