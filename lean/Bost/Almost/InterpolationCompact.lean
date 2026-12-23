module

public import Bost.Almost.InterpolationPair
public import Bost.Almost.ScalarPairRankApprox
public import Bost.Almost.FieldCompactGlue
public import Bost.Almost.PairRenorm

@[expose] public section

noncomputable section
open Set Filter Topology ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair
open scoped unitInterval

namespace Bost.Lafforgue.InterpolationPair

variable {X Y G : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    [Group G] [TopologicalSpace G] {L : ContinuousLength G}
    {DL : InterpolationSide (E := X) L} {DR : InterpolationSide (E := Y) L}
    (P : InterpolationPair DL DR)

abbrev ambientPair (t : I) : BanachPair ℂ ℂ where
  Left := X
  Right := Y
  left := ContinuousLinearMap.lsmul ℂ ℂ
  right := ContinuousLinearMap.lsmul ℂ ℂ
  pairing := P.pair t
  left_mul a b x := mul_smul a b x
  right_mul a b x := by change (a*b) • x=b • a • x; rw [mul_comm,mul_smul]
  pairing_left a x y := by change P.pair t (a • x) y=a*P.pair t x y; rw [map_smul,smul_apply,smul_eq_mul]
  pairing_right a x y := by change P.pair t x (a • y)=P.pair t x y*a; rw [map_smul,smul_eq_mul,mul_comm]
  pairing_bound := P.pair_bound t

def pairOperatorAt (t : I) : (P.ambientPair t).Operator →L[ℂ] (P.fieldPair.fiberPair t).Operator :=
  ((renormConjugation (DL.iso t)).comp (fst ℂ _ _)).prod ((renormConjugation (DR.iso t)).comp (snd ℂ _ _))

theorem pairOperatorAt_eq (t : I) (A : (P.ambientPair t).Operator) : P.pairOperatorAt t A = P.operatorAt t A.1 A.2 := rfl

theorem pairOperatorAt_norm (t : I) (A : (P.ambientPair t).Operator) :
    ‖P.pairOperatorAt t A‖ ≤ max DL.actionBound DR.actionBound*‖A‖ := by
  rw [pairOperatorAt_eq,Prod.norm_def,max_le_iff]
  exact ⟨(DL.operatorAt_norm t A.1).trans (mul_le_mul (le_max_left _ _) (norm_fst_le A) (norm_nonneg _) ((DL.actionBound_nonneg.trans (le_max_left _ _)))),
    (DR.operatorAt_norm t A.2).trans (mul_le_mul (le_max_right _ _) (norm_snd_le A) (norm_nonneg _) ((DL.actionBound_nonneg.trans (le_max_left _ _))))⟩

theorem pairOperatorAt_rankOne (t : I) (x : Y) (y : X) :
    P.pairOperatorAt t ((P.ambientPair t).rankOne x y)=(P.fieldPair.fiberPair t).rankOne (DR.iso t x) (DL.iso t y) := by
  apply Prod.ext <;> apply ContinuousLinearMap.ext
  · intro z
    change DL.iso t (P.pair t ((DL.iso t).symm z) x • y) =
      P.pair t ((DL.iso t).symm z) ((DR.iso t).symm (DR.iso t x)) • DL.iso t y
    rw [(DR.iso t).symm_apply_apply,map_smul]
  · intro z
    change DR.iso t (P.pair t y ((DR.iso t).symm z) • x) =
      P.pair t ((DL.iso t).symm (DL.iso t y)) ((DR.iso t).symm z) • DR.iso t x
    rw [(DL.iso t).symm_apply_apply,map_smul]

theorem pairOperatorAt_compact (t : I) (A : (P.ambientPair t).Operator) (hA : A ∈ (P.ambientPair t).compactOperators) :
    P.pairOperatorAt t A ∈ (P.fieldPair.fiberPair t).compactOperators := by
  have h : Submodule.span ℂ (Set.range fun p : Y × X => (P.ambientPair t).rankOne p.1 p.2) ≤
      (P.fieldPair.fiberPair t).compactOperators.comap (P.pairOperatorAt t).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change P.pairOperatorAt t ((P.ambientPair t).rankOne x y) ∈ (P.fieldPair.fiberPair t).compactOperators
    rw [P.pairOperatorAt_rankOne]
    exact (P.fieldPair.fiberPair t).rankOne_mem_compact _ _
  exact closure_minimal h ((P.fieldPair.fiberPair t).isClosed_compactOperators.preimage (P.pairOperatorAt t).continuous) hA

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem continuous_bilinear_flip : Continuous (fun f : X →L[ℂ] Y →L[ℂ] ℂ => f.flip) := by
  have h : Isometry (fun f : X →L[ℂ] Y →L[ℂ] ℂ => f.flip) := by
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm,dist_eq_norm,show f.flip-g.flip=(f-g).flip from rfl,opNorm_flip]
  exact h.continuous

def ambientRank (t : I) (x : Y) (y : X) : (X →L[ℂ] X) × (Y →L[ℂ] Y) :=
  (((ContinuousLinearMap.apply ℂ X y).comp (ContinuousLinearMap.lsmul ℂ ℂ)).comp ((P.pair t).flip x),
    ((ContinuousLinearMap.apply ℂ Y x).comp (ContinuousLinearMap.lsmul ℂ ℂ)).comp (P.pair t y))

theorem ambientRank_eq (t : I) (x : Y) (y : X) : P.ambientRank t x y=(P.ambientPair t).rankOne x y := rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem ambientRank_core_continuous (hP : Continuous P.pair) (x : Y) (y : X) :
    Continuous fun t : I => P.ambientRank t (DR.emb t x) (DL.emb t y) := by
  let left : ℂ →L[ℂ] X →L[ℂ] X := ContinuousLinearMap.lsmul ℂ ℂ
  let right : ℂ →L[ℂ] Y →L[ℂ] Y := ContinuousLinearMap.lsmul ℂ ℂ
  let l (t : I) := (ContinuousLinearMap.apply ℂ X (DL.emb t y)).comp left
  let r (t : I) := (ContinuousLinearMap.apply ℂ Y (DR.emb t x)).comp right
  have hl : Continuous l :=
    (((compL ℂ ℂ (X →L[ℂ] X) X).flip left).continuous.comp (ContinuousLinearMap.apply ℂ X).continuous).comp (DL.emb_continuous y)
  have hr : Continuous r :=
    (((compL ℂ ℂ (Y →L[ℂ] Y) Y).flip right).continuous.comp (ContinuousLinearMap.apply ℂ Y).continuous).comp (DR.emb_continuous x)
  have hLfunc : Continuous fun t => (P.pair t).flip (DR.emb t x) :=
    (continuous_bilinear_flip.comp hP).clm_apply (DR.emb_continuous x)
  have hRfunc : Continuous fun t => P.pair t (DL.emb t y) := hP.clm_apply (DL.emb_continuous y)
  exact (((compL ℂ X ℂ X).continuous.comp hl).clm_apply hLfunc).prodMk
    (((compL ℂ Y ℂ Y).continuous.comp hr).clm_apply hRfunc)

variable (S : I → X →L[ℂ] X) (T : I → Y →L[ℂ] Y)
    (hS : Continuous S) (hT : Continuous T) (hP : Continuous P.pair)
    (hK : ∀ t, ((S t,T t) : (P.ambientPair t).Operator) ∈ (P.ambientPair t).compactOperators)

include hS hT hP hK in
theorem operatorAt_local_coreApprox (t : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set I), IsOpen U ∧ t ∈ U ∧ ∃ (n : ℕ) (x : Fin n → P.fieldPair.R.Core) (y : Fin n → P.fieldPair.L.Core),
      ∀ w ∈ U, ‖P.operatorAt w (S w) (T w)-∑ i, (P.fieldPair.fiberPair w).rankOne
        (P.fieldPair.R.emb w (x i)) (P.fieldPair.L.emb w (y i))‖ ≤ ε := by
  let C := max DL.actionBound DR.actionBound
  have hC : 0 ≤ C := (DL.actionBound_nonneg.trans (le_max_left _ _))
  let δ := ε/(C+1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨n,x,y,hxy⟩ := scalarPair_compact_coreApprox (P.ambientPair t) (DR.emb t) (DL.emb t)
    (DR.emb_dense t) (DL.emb_dense t) (S t,T t) (hK t) δ hδ
  let k (w : I) : (X →L[ℂ] X) × (Y →L[ℂ] Y) := (S w,T w)-∑ i, P.ambientRank w (DR.emb w (x i)) (DL.emb w (y i))
  have hk : Continuous k := (hS.prodMk hT).sub (continuous_finsetSum _ (fun i _ => P.ambientRank_core_continuous hP (x i) (y i)))
  let U := {w : I | ‖k w‖ < δ}
  have ht : t ∈ U := by
    change ‖k t‖ < δ
    simpa only [k,P.ambientRank_eq] using hxy
  refine ⟨U,isOpen_lt hk.norm continuous_const,ht,n,x,y,fun w hw => ?_⟩
  have he : P.pairOperatorAt w (k w) = P.operatorAt w (S w) (T w)-∑ i, (P.fieldPair.fiberPair w).rankOne
        (P.fieldPair.R.emb w (x i)) (P.fieldPair.L.emb w (y i)) := by
    change P.pairOperatorAt w ((S w,T w)-∑ i, (P.ambientPair w).rankOne (DR.emb w (x i)) (DL.emb w (y i))) = _
    rw [map_sub,map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact P.pairOperatorAt_rankOne w (DR.emb w (x i)) (DL.emb w (y i))
  rw [← he]
  refine (P.pairOperatorAt_norm w (k w)).trans ?_
  have hw' : ‖k w‖ < δ := hw
  calc
    _ ≤ (C+1)*‖k w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (C+1)*δ := mul_le_mul_of_nonneg_left hw'.le (by linarith)
    _ = ε := by dsimp only [δ]; field_simp [show C+1 ≠ 0 by linarith]

include hS hT hP hK in
theorem sectionEvaluates_compact (A : P.fieldPair.toBanachPair.Operator)
    (hA : P.fieldPair.Evaluates A (fun t => P.operatorAt t (S t) (T t))) : A ∈ P.fieldPair.toBanachPair.compactOperators :=
  P.fieldPair.evaluates_compact_of_local_coreApprox A _ hA (operatorAt_local_coreApprox P S T hS hT hP hK)

end Bost.Lafforgue.InterpolationPair
