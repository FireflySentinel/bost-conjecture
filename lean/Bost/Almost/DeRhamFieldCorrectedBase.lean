module

public import Bost.Almost.DeRhamFieldChain
public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.DeRhamCorrectedContraction

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap MulOpposite
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair Bost.LocallyCompact

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    (t a p q : Z → ℝ) (ht : Continuous t) (ha : Continuous a) (hp : Continuous p) (hq : Continuous q)
    (hp1 : ∀ z, 1 < p z) (hq1 : ∀ z, 1 < q z)
    [∀ z, Fact (1 ≤ ENNReal.ofReal (p z))] [∀ z, Fact (1 ≤ ENNReal.ofReal (q z))]
    [∀ z, (ENNReal.ofReal (p z)).HolderConjugate (ENNReal.ofReal (q z))]
    (hz : ∀ z, C.regionA (t z) (a z) (ENNReal.ofReal (p z)))

local notation "F" => C.deRhamChainField t p q ht hp hq hp1 hq1
local notation "d" => C.deRhamDFiberFamily t p q ht hp hq hp1 hq1
local notation "K" => C.deRhamKFiberFamily t p q ht hp hq hp1 hq1
local notation "W" => C.deRhamWFiberFamily t p q ht hp hq hp1 hq1
local notation "J" => C.deRhamJFiberFamily t a p q ht ha hp hq hp1 hq1 hz

def realPathCoeff (n : ℕ) : C(Z,ℂ) :=
  ⟨fun z => ((a z/(n:ℝ):ℝ):ℂ),Complex.continuous_ofReal.comp (ha.div_const _)⟩

def deRhamChainStep (n : ℕ) : (F).OperatorFamily :=
  (FieldPair.OperatorFamily.coeff (realPathCoeff a ha n)).comp ((W).comp K)

theorem deRhamChainStep_norm (n : ℕ) (z : Z) :
    ‖(C.deRhamChainStep t a p q ht ha hp hq hp1 hq1 n).fiber z‖ ≤ |a z/(n:ℝ)| * ‖(W).fiber z‖*‖(K).fiber z‖ := by
  have he : (C.deRhamChainStep t a p q ht ha hp hq hp1 hq1 n).fiber z =
      ((a z/(n:ℝ):ℝ):ℂ) • composeOperator ((W).fiber z) ((K).fiber z) := by
    change composeOperator (((a z/(n:ℝ):ℝ):ℂ) • operatorId _) (composeOperator ((W).fiber z) ((K).fiber z)) = _
    rw [compose_smul_left,compose_id_left]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (composeOperator_norm_le _ _) (abs_nonneg _)

theorem deRhamChainStep_uniform :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      (∀ z, ‖(C.deRhamChainStep t a p q ht ha hp hq hp1 hq1 n).fiber z‖ ≤ r) ∧
      (∀ z, ‖((a z/n:ℝ):ℂ) • C.rhoWedgeOp (t z) (ENNReal.ofReal (p z))*C.KOp (s := t z) ENNReal.ofReal_ne_top‖ ≤ r) := by
  let ρ := leftJRightWeight t p hp1
  let hρ := ht.prodMk (hp.subtype_mk (fun z => zero_lt_one.trans (hp1 z)))
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨M,hM,hMK⟩ := C.localKRightFiber_uniform ρ hρ
  obtain ⟨N,hN,hNK⟩ := C.localKDualGraph_uniform t p q ht hp1
  let B := C.rhoWedgeBound*(1+C.rhoWedgeBound)*max M N
  have hB : 0 ≤ B := by dsimp [B]; have := C.rhoWedgeBound_nonneg; positivity
  obtain ⟨T,hT⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn ht.continuousOn
  obtain ⟨C₀,hC₀,hCB⟩ := C.exists_correction_step_bound |T|
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(|A| * (B+C₀))+1)
  have hC : 0 ≤ C₀ := zero_le_one.trans hC₀
  have hnR : 0 < (n:ℝ) := (by positivity : 0 ≤ 2*(|A| * (B+C₀))+1) |>.trans_lt hn
  refine ⟨n,by exact_mod_cast hnR,1/2,by norm_num,by norm_num,?_,?_⟩
  · intro z
    have hw : ‖(W).fiber z‖ ≤ C.rhoWedgeBound*(1+C.rhoWedgeBound) :=
      max_le (C.localWedgeDualGraph_uniform t p q hp1 z) C.rhoWedgeGraph_norm
    have hk : ‖(K).fiber z‖ ≤ max M N := max_le ((hNK z).trans (le_max_right _ _)) ((hMK z).trans (le_max_left _ _))
    have ha' : |a z| ≤ |A| := (show |a z| ≤ A from by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z)).trans (le_abs_self _)
    refine (C.deRhamChainStep_norm t a p q ht ha hp hq hp1 hq1 n z).trans ?_
    rw [mul_assoc,abs_div,abs_of_pos hnR]
    refine (mul_le_mul (div_le_div_of_nonneg_right ha' hnR.le) (mul_le_mul hw hk (norm_nonneg _) (by have := C.rhoWedgeBound_nonneg; positivity))
      (by positivity) (by positivity)).trans ?_
    change |A|/(n:ℝ)*B ≤ 1/2
    rw [div_mul_eq_mul_div,div_le_iff₀ hnR]
    nlinarith [mul_nonneg (abs_nonneg A) hC]
  · intro z
    have htz : |t z| ≤ |T| := (show |t z| ≤ T from by rw [← Real.norm_eq_abs]; exact hT z (mem_univ z)).trans (le_abs_self _)
    have haz : |a z| ≤ |A| := (show |a z| ≤ A from by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z)).trans (le_abs_self _)
    refine (hCB (a z/n) (t z) (ENNReal.ofReal (p z)) inferInstance ENNReal.ofReal_ne_top htz).2.trans ?_
    rw [abs_div,abs_of_pos hnR,div_mul_eq_mul_div,div_le_iff₀ hnR]
    have hmul : |a z| * C₀ ≤ |A| * C₀ := mul_le_mul_of_nonneg_right haz hC
    nlinarith [mul_nonneg (abs_nonneg A) hB,mul_nonneg (abs_nonneg A) hC]


abbrev deRhamCorrectionCount : ℕ :=
  (C.deRhamChainStep_uniform t a p q ht ha hp hq hp1 hq1).choose

abbrev deRhamCorrectionBound : ℝ :=
  (C.deRhamChainStep_uniform t a p q ht ha hp hq hp1 hq1).choose_spec.2.choose

local notation "n" => C.deRhamCorrectionCount t a p q ht ha hp hq hp1 hq1
local notation "r" => C.deRhamCorrectionBound t a p q ht ha hp hq hp1 hq1
local notation "H" => Exists.choose_spec (And.right (Exists.choose_spec (C.deRhamChainStep_uniform t a p q ht ha hp hq hp1 hq1)))
local notation "A" => C.deRhamChainStep t a p q ht ha hp hq hp1 hq1 n

abbrev deRhamFieldGraphBound (z : Z) :
    ‖((a z/n:ℝ):ℂ) • C.rhoWedgeGraph (t := t z) (p := ENNReal.ofReal (p z)) *
      C.localKGraph (s := t z) ENNReal.ofReal_ne_top‖ < 1 := by
  exact (_root_.norm_snd_le ((A).fiber z)).trans_lt ((H.2.2.1 z).trans_lt H.2.1)

abbrev deRhamFieldAmbientBound (z : Z) := (H.2.2.2 z).trans_lt H.2.1

theorem deRhamFieldAmbientUniform :
    0 ≤ r ∧ r < 1 ∧ ∀ z, ‖((a z/n:ℝ):ℂ) • C.rhoWedgeOp (t z) (ENNReal.ofReal (p z)) *
      C.KOp (s := t z) ENNReal.ofReal_ne_top‖ ≤ r :=
  ⟨H.1,H.2.1,H.2.2.2⟩

abbrev deRhamFieldCorrectionCount_ne_zero : n ≠ 0 :=
  (C.deRhamChainStep_uniform t a p q ht ha hp hq hp1 hq1).choose_spec.1.ne'

def deRhamFieldCorrection : (F).OperatorFamily :=
  (FieldPair.OperatorFamily.id.add A).pow n

def deRhamFieldCorrectionInv : (F).OperatorFamily :=
  ((A).onePlusUnit H.1 H.2.1 H.2.2.1).pow n

def deRhamFieldThetaDifferential : (F).OperatorFamily :=
  (d).add ((FieldPair.OperatorFamily.coeff (realPathCoeff a ha 1)).comp W)

def deRhamFieldCorrectedDifferential : (F).OperatorFamily :=
  (C.deRhamFieldCorrectionInv t a p q ht ha hp hq hp1 hq1).comp
    ((C.deRhamFieldThetaDifferential t a p q ht ha hp hq hp1 hq1).comp
      (C.deRhamFieldCorrection t a p q ht ha hp hq hp1 hq1))

def deRhamFieldCorrectedContraction : (F).OperatorFamily :=
  (C.deRhamFieldCorrectionInv t a p q ht ha hp hq hp1 hq1).comp
    ((J).comp (C.deRhamFieldCorrection t a p q ht ha hp hq hp1 hq1))

def deRhamFieldFredholm : (F).OperatorFamily :=
  let D := C.deRhamFieldCorrectedDifferential t a p q ht ha hp hq hp1 hq1
  let j := C.deRhamFieldCorrectedContraction t a p q ht ha hp hq hp1 hq1 hz
  D.add (j.comp (D.comp j))

end Bost.Lafforgue.Chart
