module

public import Bost.Index.DerivationInput
public import Bost.Index.TestJetAlgebra
public import Bost.Index.RowAction
public import Bost.Index.KernelComparison
public import Bost.LocallyCompact.HaarScalarTestAlgebra
public import Bost.LocallyCompact.CosetCylinderPrimitive
public import Bost.LocallyCompact.HaarWindowProbe

@[expose] public section

noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Classical Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Cn Bost.An.Rows Bost.LocallyCompact Timeline

variable {G X : Type*} [Group G]
variable (σ : X → G)

def oldLift (L : ℤ → X) (i : ℤ) : G := σ (L (min i 0))

omit [Group G] in
theorem tame_oldLift {L : ℤ → X} (hL : FiniteJumps L) : Tame (oldLift σ L) := by
  refine (FiniteJumps.comp hL σ).subset fun i hi => ?_
  by_cases h : i < 0
  · simpa [oldLift,min_eq_left h.le,min_eq_left (show i+1 ≤ 0 by omega)] using hi
  · exfalso
    exact hi (by simp [oldLift,min_eq_right (le_of_not_gt h),min_eq_right (show 0 ≤ i+1 by omega)])

def testHistory (L : ℤ → X) : History G :=
  if h : Tame (oldLift σ L) then
    ⟨oldLift σ L,h,fun i hi => by simp [oldLift,min_eq_right hi]⟩
  else ⟨fun _ => σ (L 0),Set.finite_empty.subset (fun i hi => (hi rfl).elim),fun _ _ => rfl⟩

omit [Group G] in
theorem testHistory_b {L : ℤ → X} (hL : FiniteJumps L) :
    (testHistory σ L).b = oldLift σ L := by simp [testHistory,tame_oldLift σ hL]

omit [Group G] in
theorem testHistory_eq {L L' : ℤ → X} (h : ∀ i ≤ (0:ℤ), L i = L' i) :
    testHistory σ L = testHistory σ L' := by
  have he : oldLift σ L = oldLift σ L' := funext fun i => congrArg σ (h _ (min_le_right _ _))
  have h0 := h 0 le_rfl
  have haux {a b : History G} (h : a.b = b.b) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply haux
  by_cases hL : Tame (oldLift σ L)
  · have hL' : Tame (oldLift σ L') := he ▸ hL
    simp only [testHistory,dite_eq_left hL',he]
  · have hL' : ¬ Tame (oldLift σ L') := fun h => hL (he.symm ▸ h)
    simp only [testHistory,dite_eq_right hL,dite_eq_right hL',h0]

theorem jumps_insert_drop {L : ℤ → X} (hL : FiniteJumps L) (p : ℤ) (c : X) :
    FiniteJumps (insL p c (drop 1 L)) := by
  let S := {i : ℤ | L (i+1) ≠ L (i+2)} ∪ {i : ℤ | L i ≠ L (i+1)} ∪ {p-1,p}
  have hs₁ : ({i : ℤ | L (i+1) ≠ L (i+2)} : Set ℤ).Finite := by
    simpa only [Set.preimage_ofPred_eq,add_assoc,one_add_one_eq_two] using hL.preimage (add_left_injective 1).injOn
  have hs : S.Finite := (hs₁.union hL).union ((Set.finite_singleton p).insert (p-1))
  refine hs.subset fun i hi => ?_
  by_cases hl : i < p-1
  · left; left
    simpa [insL,drop,show i < p by omega,show i+1 < p by omega,add_assoc,one_add_one_eq_two] using hi
  · by_cases hr : p < i
    · left; right
      simpa [insL,drop,show ¬i < p by omega,show i ≠ p by omega,
        show ¬i+1 < p by omega,show i+1 ≠ p by omega] using hi
    · right
      have he : i = p-1 ∨ i = p := by omega
      simpa using he

omit [Group G] in
theorem inserted_testHistory {L : ℤ → X} (hL : FiniteJumps L) {p : ℤ} (hp : p ≤ 0) (c : X) :
    Inserted (testHistory σ L) (testHistory σ (insL p c (drop 1 L))) p := by
  constructor
  · exact hp
  · intro i hi
    rw [testHistory_b σ hL,testHistory_b σ (jumps_insert_drop hL p c)]
    simp [oldLift,min_eq_left (show i ≤ 0 by omega),min_eq_left (show i+1 ≤ 0 by omega),insL,drop,hi]
  · intro i hi h0
    rw [testHistory_b σ hL,testHistory_b σ (jumps_insert_drop hL p c)]
    simp [oldLift,min_eq_left h0,insL,drop,show ¬i < p by omega,show i ≠ p by omega]

theorem ordered_of_openTo {w : ℤ → ℝ} (h : OpenTo 0 w) : Ordered w := by
  constructor
  · intro i hi
    simpa [tailFix,hi,show i-1 ≤ 0 by omega] using h.strict (show i-1 < i by omega)
  · obtain ⟨i,hi⟩ := h.past
    have hi0 : i ≤ 0 := by
      by_contra! hh
      have := h.strict hh
      linarith
    exact ⟨i,hi0,by simpa [tailFix,hi0] using hi⟩

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]

def stateForm (F : State G ℝ) : Setting.Form X D := fun L w =>
  Gr.mapHom (algebraMap ℝ D) (F (testHistory σ L) 1 w)

theorem stateForm_apply (F : State G ℝ) (L : ℤ → X) (w : ℤ → ℝ) (J : Finset ℤ) :
    stateForm (D := D) σ F L w J = F (testHistory σ L) 1 w J • (1:D) := by
  exact Algebra.algebraMap_eq_smul_one _

theorem input_stateForm {F : State G ℝ} (hsm : SmoothState F) (hSupp : Supported F) (hface : Faces F)
    (hbd : ∀ J, ∃ M, ∀ (x : History G) w, Concat.MonoTo 0 w → ‖F x 1 w J‖ ≤ M)
    (hpd : ∀ J, ∃ M, ∀ (x : History G) w i, Concat.MonoTo 0 w → ‖pd i (fun w => F x 1 w J) w‖ ≤ M) :
    Setting.InputForm ∞ (stateForm (D := D) σ F) where
  smooth L _ := (hsm.gcd (testHistory σ L) 1).mapHom _ (continuous_algebraMap ℝ D)
  lab L L' h := by
    funext w
    unfold stateForm
    rw [testHistory_eq σ h]
  past L w w' h := by
    unfold stateForm
    rw [(hSupp _ _).eq w w' fun i hi => h i (History.old hi)]
  deg L w J := by
    rintro ⟨i,hi,hi0⟩
    rw [stateForm_apply,(hSupp _ _).zero w J i hi (fun hc => hi0.not_ge (History.old hc)),zero_smul]
  compat p hp c L w hL hw := by
    ext J
    by_cases hJ : ∀ i ∈ J, i ≤ 0
    · have h := hface (inserted_testHistory σ hL hp c) 1 w (ordered_of_openTo hw) J hJ
      change (pull (collapse p) (stateForm (D := D) σ F (insL p c (drop 1 L))) w) J = _
      simp only [pull,stateForm,push_mapHom,Gr.mapHom_apply] at h ⊢
      exact congrArg (algebraMap ℝ D) h
    · push Not at hJ
      obtain ⟨i,hi,hi0⟩ := hJ
      rw [stateForm_apply,(hSupp _ _).zero _ _ i hi (fun hc => hi0.not_ge (History.old hc)),zero_smul]
      simp only [pull,Gr.push]
      refine Finset.sum_eq_zero fun K hK => ?_
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp ((Reidx.mem_lifts.mp hK).2.symm ▸ hi)
      have hj0 : 0 < j := lt_of_not_ge fun h => hi0.not_ge (hji ▸ ((collapse_pre hp).mpr h))
      rw [stateForm_apply,(hSupp _ _).zero _ _ j hj (fun hc => hj0.not_ge (History.old hc)),zero_smul]
  bdd J := by
    obtain ⟨M,hM⟩ := hbd J
    refine ⟨M * ‖(1:D)‖,fun L w _ hw => ?_⟩
    rw [stateForm_apply,norm_smul]
    exact mul_le_mul_of_nonneg_right (hM (testHistory σ L) w hw) (norm_nonneg _)
  bdd_pd J := by
    obtain ⟨M,hM⟩ := hpd J
    refine ⟨M * ‖(1:D)‖,fun L w i _ hw => ?_⟩
    simp_rw [stateForm_apply]
    rw [pd_smul ((hsm.gcd (testHistory σ L) 1).of_le (by simp) J) (CD.const _),pd_const,smul_zero,zero_add,norm_smul]
    exact mul_le_mul_of_nonneg_right (hM (testHistory σ L) w i hw) (norm_nonneg _)

section Cylinder

variable [MulAction G X]

def cylinderAverage (φ : ℝ → ℝ) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ) : ℝ :=
  ((∫ t, φ t)-1)*cosetIndicator o a c (bL x.b)+cosetHistoryAverage (cylinderPrimitive φ) o a x c v

theorem cylinderAverage_chart (φ : ℝ → ℝ) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (S : Finset ℤ) (hS : ∀ i, x.b i ≠ x.b (i+1) → i ∈ S) :
    cylinderAverage φ o a x c v = (∫ t,φ t)*cosetIndicator o a c (bL x.b) -
      ∑ i ∈ S, cylinderPrimitive φ (v 0-v i)*(cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1))) := by
  rw [cylinderAverage,cosetHistoryAverage_chart _ o a x c v S hS]
  ring

theorem cylinderAverage_integral {φ : ℝ → ℝ} (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ) :
    let f := fun t => φ t*ev (cosetIndicator o a c) (stepP v x.b (v 0) t)
    Integrable f ∧ cylinderAverage φ o a x c v = ∫ t, f t := by
  let S := x.tame.toFinset
  let b := cosetIndicator o a c
  let Δ := fun i : ℤ => b (x.b i)-b (x.b (i+1))
  have hS (i : ℤ) (h : x.b i ≠ x.b (i+1)) : i ∈ S := x.tame.mem_toFinset.mpr h
  let f := fun t => φ t*ev b (stepP v x.b (v 0) t)
  let h (i : ℤ) := fun t => (Ioi (v i-v 0)).indicator φ t*Δ i
  have hf (t : ℝ) : f t = φ t*b (bL x.b) - ∑ i ∈ S, h i t := by
    dsimp only [f]
    rw [step_eval x.tame hS,mul_sub,Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ht : v i-v 0 < t <;> simp [h,Δ,heav,Set.indicator,sub_pos,ht]
  have hh (i : ℤ) : Integrable (h i) := (hi.indicator measurableSet_Ioi).mul_const _
  have hI : Integrable f := by
    rw [show f = _ from funext hf]
    exact (hi.mul_const _).sub' (integrable_finsetSum S fun i _ => hh i)
  refine ⟨hI,?_⟩
  rw [cylinderAverage_chart φ o a x c v S hS]
  rw [show (fun t => φ t*ev (cosetIndicator o a c) (stepP v x.b (v 0) t)) = _ from funext hf]
  rw [integral_sub (hi.mul_const _) (integrable_finsetSum S fun i _ => hh i),integral_mul_const,integral_finsetSum _ fun i _ => hh i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : cylinderPrimitive φ (v 0-v i) = ∫ t in Ioi (v i-v 0), φ t := by
    rw [show v 0-v i = -(v i-v 0) by ring,cylinderPrimitive_eq_setIntegral hi hs,integral_Ici_eq_integral_Ioi]
  dsimp only [h]
  rw [integral_mul_const,integral_indicator measurableSet_Ioi,he]

theorem cylinderAverage_bound {φ : ℝ → ℝ} (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (hv : Concat.MonoTo 0 v) :
    ‖cylinderAverage φ o a x c v‖ ≤ ∫ t, ‖φ t‖ := by
  let w := fun i : ℤ => v (min i 0)
  have hw : Monotone w := fun i j hij => hv _ _ (min_le_min_right _ hij) (min_le_right _ _)
  have hEq : cylinderAverage φ o a x c v = cylinderAverage φ o a x c w := by
    rw [cylinderAverage_chart φ o a x c v x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi),
      cylinderAverage_chart φ o a x c w x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi0 : i ≤ 0 := History.old (Finset.mem_insert_of_mem hi)
    simp [w,min_eq_left hi0]
  rw [hEq,(cylinderAverage_integral hi hs o a x c w).2]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (ae_of_all _ fun _ => norm_nonneg _) hi.norm (ae_of_all _ fun t => ?_))
  change ‖φ t * ev (cosetIndicator o a c) (stepP w x.b (w 0) t)‖ ≤ ‖φ t‖
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_eq (mul_one _)
  rw [Real.norm_eq_abs]
  exact Bost.An.Cn.Var.ev_le (fun g => by unfold cosetIndicator; split <;> norm_num)
    (avg_prob x.tame heav_dist hw (w 0+t))

theorem cylinderAverage_pd {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ)
    (j : ℤ) :
    pd j (cylinderAverage φ o a x c) v =
      -∑ i ∈ x.tame.toFinset, ((if (0:ℤ) = j then 1 else 0) - (if i = j then 1 else 0)) *
        φ (v i-v 0)*(cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1))) := by
  let S := x.tame.toFinset
  let b := cosetIndicator o a c
  let Δ := fun i => b (x.b i)-b (x.b (i+1))
  let E := cylinderPrimitive φ
  have hE := contDiff_cylinderPrimitive hφ
  have hC (i : ℤ) : CD 1 (fun v : ℤ → ℝ => E (v 0-v i)) :=
    CD.comp (hE.of_le (by simp)) ((CD.coord 0).sub (CD.coord i))
  have he : cylinderAverage φ o a x c = fun v => (∫ t,φ t)*b (bL x.b)-∑ i ∈ S,E (v 0-v i)*Δ i :=
    funext fun v => cylinderAverage_chart φ o a x c v S fun i h => x.tame.mem_toFinset.mpr h
  rw [he,pd_sub (CD.const _) (CD.sum (fun i _ => (hC i).mul (CD.const _))),pd_const,zero_sub,
    pd_sum (fun i _ => (hC i).mul (CD.const _))]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_mul (hC i) (CD.const _),pd_const,mul_zero,add_zero,
    pd_comp (hE.differentiable (by simp)) ((CD.coord 0).sub (CD.coord i)),
    pd_sub (CD.coord 0) (CD.coord i),pd_coord,pd_coord,smul_eq_mul]
  simp only [deriv_cylinderPrimitive hφ.continuous,neg_sub,Δ,b]

theorem integral_deriv_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) : ∫ t, deriv φ t = 0 := by
  have hsup := (tsupport_deriv_subset (f := φ)).trans hs
  have h1 : φ (-1) = 0 := Function.notMem_support.mp fun h => (lt_irrefl (-1:ℝ)) (hs (subset_tsupport _ h)).1
  have h0 : φ 0 = 0 := Function.notMem_support.mp fun h => (lt_irrefl (0:ℝ)) (hs (subset_tsupport _ h)).2
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    (a := -1) (b := 0) (fun t ht => ⟨(hsup (subset_tsupport _ ht)).1,(hsup (subset_tsupport _ ht)).2.le⟩)]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (hφ.differentiable (by simp)) t)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),h0,h1,sub_zero]

theorem cylinderAverage_pd_zero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G) (v : ℤ → ℝ) :
    pd 0 (cylinderAverage φ o a x c) v = -cylinderAverage (deriv φ) o a x c v := by
  have h0 : φ 0 = 0 := Function.notMem_support.mp fun h => (lt_irrefl (0:ℝ)) (hs (subset_tsupport _ h)).2
  have hE (s : ℝ) : cylinderPrimitive (deriv φ) s = -φ (-s) := by
    unfold cylinderPrimitive
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (hφ.differentiable (by simp)) t)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable _ _),h0,zero_sub]
  rw [cylinderAverage_pd hφ,cylinderAverage_chart _ _ _ _ _ _ x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi),
    integral_deriv_zero hφ hs,zero_mul,zero_sub,neg_neg]
  simp only [hE,neg_sub]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi0 : i ≠ 0 := fun e => x.tame.mem_toFinset.mp hi (by simp [e,x.tail 1 (by norm_num)])
  simp [hi0]

theorem cylinderAverage_pd_nonzero {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (o a : X) (x : History G) (c : G) (v : ℤ → ℝ) {j : ℤ} (hj : j ≠ 0) :
    pd j (cylinderAverage φ o a x c) v =
      φ (v j-v 0)*(cosetIndicator o a c (x.b j)-cosetIndicator o a c (x.b (j+1))) := by
  rw [cylinderAverage_pd hφ]
  rw [Finset.sum_eq_single j]
  · simp [hj.symm]
  · intro i _ h
    simp [h,hj.symm]
  · intro h
    have he := not_not.mp (fun he => h (x.tame.mem_toFinset.mpr he))
    simp [hj.symm,he]

theorem continuous_tsupport_bound {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t, ‖φ t‖ ≤ C := by
  have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨C,hC⟩ := hφ.bounded_above_of_compact_support hc
  exact ⟨max C 0,le_max_right _ _,fun t => (hC t).trans (le_max_left _ _)⟩

theorem cosetIndicator_diff_bound (o a : X) (c g h : G) :
    |cosetIndicator o a c g-cosetIndicator o a c h| ≤ 1 := by
  unfold cosetIndicator
  split <;> split <;> norm_num

theorem cylinderAverage_pd_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : History G) c v j, Concat.MonoTo 0 v → ‖pd j (cylinderAverage φ o a x c) v‖ ≤ C := by
  obtain ⟨B,hB,hbd⟩ := continuous_tsupport_bound hφ.continuous hs
  let M := ∫ t, ‖deriv φ t‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  refine ⟨max B M,hB.trans (le_max_left _ _),fun x c v j hv => ?_⟩
  by_cases h : j = 0
  · subst j
    rw [cylinderAverage_pd_zero hφ hs,norm_neg]
    have hsup := (tsupport_deriv_subset (f := φ)).trans hs
    have hc : HasCompactSupport (deriv φ) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport (deriv φ)) (hsup.trans Ioo_subset_Icc_self)
    exact (cylinderAverage_bound ((hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc)
      ((subset_tsupport _).trans hsup) o a x c v hv).trans (le_max_right _ _)
  · rw [cylinderAverage_pd_nonzero hφ o a x c v h,norm_mul,Real.norm_eq_abs (cosetIndicator o a c (x.b j)-_)]
    exact (mul_le_mul (hbd _) (cosetIndicator_diff_bound o a c _ _) (abs_nonneg _) hB).trans (by simp)

def cylinderState (φ : ℝ → ℝ) (o a : X) : State G ℝ :=
  fun x c v => Gr.scalar (cylinderAverage φ o a x c v)

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

theorem scalarChartTest_cylinderState {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (o a : X) :
    ScalarChartTest (cylinderState (G := G) φ o a) := by
  have hzero := scalarChartTest_cylinder (G := G) (E := fun _ => 0) contDiff_const (by simp) o a
  have hprim := scalarChartTest_cylinder (G := G) (contDiff_cylinderPrimitive hφ) (cylinderPrimitive_zero φ) o a
  have h := (hzero.const_smul ((∫ t, φ t)-1)).add hprim
  have he : cylinderState (G := G) φ o a = fun x c v =>
      ((∫ t, φ t)-1) • cosetCylinderState (fun _ => 0) o a x c v +
      cosetCylinderState (cylinderPrimitive φ) o a x c v := by
    funext x c v
    ext I
    rw [cylinderState,cylinderAverage,cosetHistoryAverage_chart _ o a x c v x.tame.toFinset
      (fun i hi => x.tame.mem_toFinset.mpr hi)]
    simp only [cosetCylinderState,Gr.smul_apply,Gr.add_apply,Gr.scalar_apply]
    by_cases hI : I = ∅
    · rw [ite_eq_left hI]
      simp only [hI,ite_true,smul_eq_mul]
      rw [cosetHistoryAverage_chart _ o a x c v x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi)]
      simp
      exact (cosetHistoryAverage_chart _ o a x c v x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi)).symm
    · simp [hI]
  exact he.symm ▸ h

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderAverage_pd2_bound {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : History G) c v i j, Concat.MonoTo 0 v →
      ‖pd j (pd i (cylinderAverage φ o a x c)) v‖ ≤ C := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := hφ.deriv'
  have hs' := (tsupport_deriv_subset (f := φ)).trans hs
  obtain ⟨B,hB,hbd⟩ := cylinderAverage_pd_bound (G := G) hφ' hs' o a
  obtain ⟨M,hM,hbd'⟩ := continuous_tsupport_bound hφ'.continuous hs'
  refine ⟨max B M,hB.trans (le_max_left _ _),fun x c v i j hv => ?_⟩
  by_cases hi : i = 0
  · subst i
    rw [show pd 0 (cylinderAverage φ o a x c) = _ from funext fun v => cylinderAverage_pd_zero hφ hs o a x c v,
      pd_neg,norm_neg]
    exact (hbd x c v j hv).trans (le_max_left _ _)
  · rw [show pd i (cylinderAverage φ o a x c) = _ from funext fun v => cylinderAverage_pd_nonzero hφ o a x c v hi]
    have hC : CD 1 (fun v : ℤ → ℝ => v i-v 0) := (CD.coord _).sub (CD.coord _)
    rw [pd_mul (CD.comp (hφ.of_le (by simp)) hC) (CD.const _),pd_const,mul_zero,add_zero,
      pd_comp (hφ.differentiable (by simp)) hC,pd_sub (CD.coord _) (CD.coord _),pd_coord,pd_coord,
      smul_eq_mul,norm_mul,norm_mul]
    have hc : ‖(if i = j then (1:ℝ) else 0)-(if 0 = j then 1 else 0)‖ ≤ 1 := by split <;> split <;> norm_num
    have hval : ‖cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1))‖ ≤ 1 :=
      cosetIndicator_diff_bound o a c _ _
    calc _ ≤ (1*M)*1 := mul_le_mul (mul_le_mul hc (hbd' _) (norm_nonneg _) zero_le_one)
          hval (norm_nonneg _) (by positivity)
      _ = M := by ring
      _ ≤ max B M := le_max_right _ _

theorem affine_clockJet_bound (q : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (i j : ℤ) (v : ℤ → ℝ) (l : List ℤ),
      l.length ≤ q → |clockJet l (fun w => φ (w i-w j)) v| ≤ M := by
  induction q generalizing φ with
  | zero =>
    obtain ⟨M,hM,hb⟩ := continuous_tsupport_bound hφ.continuous hs
    refine ⟨M,hM,fun i j v l hl => ?_⟩
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simpa only [clockJet,Real.norm_eq_abs] using hb (v i-v j)
  | succ q ih =>
    obtain ⟨M,hM,hb⟩ := continuous_tsupport_bound hφ.continuous hs
    obtain ⟨B,hB,hbd⟩ := ih hφ.deriv' ((tsupport_deriv_subset (f := φ)).trans hs)
    refine ⟨max M B,hM.trans (le_max_left _ _),fun i j v l hl => ?_⟩
    rcases List.eq_nil_or_concat l with rfl|⟨l,k,rfl⟩
    · exact (by simpa only [clockJet,Real.norm_eq_abs] using hb (v i-v j) :
        |clockJet [] (fun w => φ (w i-w j)) v| ≤ M).trans (le_max_left _ _)
    · let e := (if i = k then (1:ℝ) else 0)-(if j = k then 1 else 0)
      have he : |e| ≤ 1 := by dsimp [e]; split <;> split <;> norm_num
      have hC : CD ∞ (fun w : ℤ → ℝ => w i-w j) := (CD.coord _).sub (CD.coord _)
      have hpd : pd k (fun w => φ (w i-w j)) = fun w => e * deriv φ (w i-w j) := by
        funext w
        rw [pd_comp (hφ.differentiable (by simp)) (hC.of_le (by simp)),
          pd_sub (CD.coord _) (CD.coord _),pd_coord,pd_coord,smul_eq_mul]
      rw [List.concat_eq_append,clockJet_append]
      change |clockJet l (pd k (fun w => φ (w i-w j))) v| ≤ _
      rw [hpd,clockJet_mul_const l e (CD.comp hφ.deriv' hC),abs_mul]
      have hl' : l.length ≤ q := by simpa using hl
      exact ((mul_le_mul he (hbd i j v l hl') (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans (le_max_right _ _)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderAverage_clockJet_bound (q : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ (x : History G) c v (l : List ℤ), Concat.MonoTo 0 v → l.length ≤ q →
        |clockJet l (cylinderAverage φ o a x c) v| ≤ M := by
  induction q generalizing φ with
  | zero =>
    have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hs.trans Ioo_subset_Icc_self)
    let M := ∫ t, ‖φ t‖
    refine ⟨M,integral_nonneg fun _ => norm_nonneg _,fun x c v l hv hl => ?_⟩
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simpa only [clockJet,← Real.norm_eq_abs] using cylinderAverage_bound (hφ.continuous.integrable_of_hasCompactSupport hc)
      ((subset_tsupport _).trans hs) o a x c v hv
  | succ q ih =>
    have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hs.trans Ioo_subset_Icc_self)
    let M := ∫ t, ‖φ t‖
    have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    obtain ⟨A,hA,hbdA⟩ := ih hφ.deriv' ((tsupport_deriv_subset (f := φ)).trans hs)
    obtain ⟨B,hB,hbdB⟩ := affine_clockJet_bound q hφ hs
    refine ⟨max M (max A B),hM.trans (le_max_left _ _),fun x c v l hv hl => ?_⟩
    rcases List.eq_nil_or_concat l with rfl|⟨l,i,rfl⟩
    · have H := cylinderAverage_bound (hφ.continuous.integrable_of_hasCompactSupport hc) ((subset_tsupport _).trans hs) o a x c v hv
      exact (by simpa only [clockJet,← Real.norm_eq_abs] using H :
        |clockJet [] (cylinderAverage φ o a x c) v| ≤ M).trans (le_max_left _ _)
    · have hl' : l.length ≤ q := by simpa using hl
      rw [List.concat_eq_append,clockJet_append]
      change |clockJet l (pd i (cylinderAverage φ o a x c)) v| ≤ _
      by_cases hi : i = 0
      · subst i
        rw [show pd 0 (cylinderAverage φ o a x c) = _ from funext fun w => cylinderAverage_pd_zero hφ hs o a x c w,
          clockJet_neg,abs_neg]
        exact (hbdA x c v l hv hl').trans ((le_max_left _ _).trans (le_max_right _ _))
      · let Δ := cosetIndicator o a c (x.b i)-cosetIndicator o a c (x.b (i+1))
        have hΔ : |Δ| ≤ 1 := cosetIndicator_diff_bound o a c _ _
        have h : pd i (cylinderAverage φ o a x c) = fun w => Δ * φ (w i-w 0) := by
          funext w
          rw [cylinderAverage_pd_nonzero hφ o a x c w hi,mul_comm]
        rw [h,clockJet_mul_const l Δ (CD.comp hφ ((CD.coord _).sub (CD.coord _))),abs_mul]
        exact ((mul_le_mul hΔ (hbdB i 0 v l hl') (abs_nonneg _) zero_le_one).trans_eq (one_mul _)).trans
          ((le_max_right _ _).trans (le_max_right _ _))

end Cylinder

section UniformTest

variable [TopologicalSpace G]

def OldClockIndependent (F : State G ℝ) : Prop :=
  ∀ (x : History G) c (v : ℤ → ℝ) (i : ℤ), i < 0 → v i < v 0-1 →
    (fun t => F x c (update v i t)) =ᶠ[𝓝 (v i)] fun _ => F x c v

def EarlyTailLocal (F : State G ℝ) : Prop :=
  ∀ (x y : History G) (c d : G) (v w : ℤ → ℝ) (j : ℤ), OpenCuts v → OpenCuts w →
    j < 0 → v j ≤ v 0-1 → w j ≤ w 0-1 →
    (∀ i, j < i → i ≤ 0 → c⁻¹*x.b i = d⁻¹*y.b i) →
    (∀ i, j < i → i ≤ 0 → v i = w i) → F x c v = F y d w

structure UniformChartTest (F : State G ℝ) : Prop extends ScalarChartTest F where
  basic : ∀ x c, Basic (F x c)
  recent : RecentScalarTest F
  oldClockIndependent : OldClockIndependent F
  earlyTailLocal : EarlyTailLocal F
  degree : ∃ k : ℕ, ∀ (x : History G) c v (J : Finset ℤ), k < J.card → F x c v J = 0
  jets : ∀ q k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : History G) c v (J : Finset ℤ) (l : List ℤ),
    Concat.MonoTo 0 v → J.card ≤ k → l.length ≤ q → |clockJet l (fun w => F x c w J) v| ≤ M
  bdd : ∀ J, ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : History G) c v, Concat.MonoTo 0 v → ‖F x c v J‖ ≤ M
  bdd_pd : ∀ J, ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : History G) c v i, Concat.MonoTo 0 v → ‖pd i (fun w => F x c w J) v‖ ≤ M

namespace UniformChartTest

variable {F H : State G ℝ}

theorem toInputForm (hF : UniformChartTest F) :
    Setting.InputForm ∞ (stateForm (D := D) σ F) :=
  input_stateForm σ hF.smooth hF.supported hF.faces
    (fun J => let ⟨M,_,hM⟩ := hF.bdd J; ⟨M,fun x v hv => hM x 1 v hv⟩)
    (fun J => let ⟨M,_,hM⟩ := hF.bdd_pd J; ⟨M,fun x v i hv => hM x 1 v i hv⟩)

theorem stateForm_jets (hF : UniformChartTest F) (q k : ℕ) : ∃ M : ℝ, 0 ≤ M ∧
    ∀ (L : ℤ → X) v (J : Finset ℤ) (l : List ℤ), Concat.MonoTo 0 v → J.card ≤ k → l.length ≤ q →
      ‖clockJet l (fun w => stateForm (D := D) σ F L w J) v‖ ≤ M := by
  obtain ⟨M,hM,hb⟩ := hF.jets q k
  refine ⟨M*‖(1:D)‖,mul_nonneg hM (norm_nonneg _),fun L v J l hv hJ hl => ?_⟩
  simp_rw [stateForm_apply]
  rw [clockJet_smul_const l (hF.smooth.gcd (testHistory σ L) 1 J),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hb (testHistory σ L) 1 v J l hv hJ hl) (norm_nonneg _)

theorem stateForm_basic (hF : UniformChartTest F) (L : ℤ → X) : Basic (stateForm (D := D) σ F L) := by
  let h := hF.basic (testHistory σ L) 1
  refine ⟨fun v t => by unfold stateForm; rw [h.time],?_⟩
  filter_upwards [h.horizontal] with S hS v
  change interior S (Gr.mapHom (algebraMap ℝ D) (F (testHistory σ L) 1 v)) = 0
  rw [Node.interior_map,hS,map_zero]

theorem stateForm_recent (hF : UniformChartTest F) (L : ℤ → X) (v : ℤ → ℝ) (J : Finset ℤ) (j : ℤ)
    (hj : j ∈ J) (ht : v j ≤ v 0-1) : stateForm (D := D) σ F L v J = 0 := by
  rw [stateForm_apply,hF.recent _ _ _ _ _ hj ht,zero_smul]

theorem const (a : ℝ) : UniformChartTest (fun (_ : History G) (_ : G) (_ : ℤ → ℝ) => Gr.scalar a) where
  toScalarChartTest := ScalarChartTest.const a
  basic _ _ := ⟨fun _ _ => rfl,Filter.Eventually.of_forall fun _ _ => interior_scalar _ _⟩
  recent := RecentScalarTest.const a
  oldClockIndependent _ _ _ _ _ _ := Filter.EventuallyEq.rfl
  earlyTailLocal _ _ _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  degree := ⟨0,fun x c v J h => by simp [Gr.scalar_apply,(Finset.card_pos.mp h).ne_empty]⟩
  jets q k := by
    refine ⟨|a|,abs_nonneg _,fun x c v J l hv hJ hl => ?_⟩
    by_cases he : J = ∅
    · simp only [he,Gr.scalar_apply,ite_true]
      exact clockJet_const_bound l a v
    · simp only [Gr.scalar_apply,he,ite_false]
      exact (clockJet_const_bound l 0 v).trans (by simp)
  bdd J := ⟨‖Gr.scalar a J‖,norm_nonneg _,fun _ _ _ _ => le_rfl⟩
  bdd_pd J := ⟨0,le_rfl,fun x c v i hv => by simp [pd_const]⟩

theorem add (hF : UniformChartTest F) (hH : UniformChartTest H) :
    UniformChartTest (fun x c v => F x c v + H x c v) where
  toScalarChartTest := hF.toScalarChartTest.add hH.toScalarChartTest
  basic x c := by
    refine ⟨fun v t => by rw [(hF.basic x c).time,(hH.basic x c).time],?_⟩
    filter_upwards [(hF.basic x c).horizontal,(hH.basic x c).horizontal] with S h₁ h₂ v
    rw [map_add,h₁,h₂,add_zero]
  recent := hF.recent.add hH.recent
  oldClockIndependent x c v i hi ht := (hF.oldClockIndependent x c v i hi ht).add (hH.oldClockIndependent x c v i hi ht)
  earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht := by
    dsimp only
    rw [hF.earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht,hH.earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht]
  degree := by
    obtain ⟨k,hk⟩ := hF.degree
    obtain ⟨j,hj⟩ := hH.degree
    refine ⟨max k j,fun x c v I hI => ?_⟩
    simp [Gr.add_apply,hk x c v I ((le_max_left k j).trans_lt hI),hj x c v I ((le_max_right k j).trans_lt hI)]
  jets q k := by
    obtain ⟨M,hM,hb⟩ := hF.jets q k
    obtain ⟨N,hN,hc⟩ := hH.jets q k
    refine ⟨M+N,add_nonneg hM hN,fun x c v J l hv hJ hl => ?_⟩
    simp only [Gr.add_apply]
    rw [clockJet_add l (hF.smooth.gcd x c J) (hH.smooth.gcd x c J)]
    exact (abs_add_le _ _).trans (add_le_add (hb x c v J l hv hJ hl) (hc x c v J l hv hJ hl))
  bdd J := by
    obtain ⟨M,hM,hbd⟩ := hF.bdd J
    obtain ⟨N,hN,hbd'⟩ := hH.bdd J
    exact ⟨M+N,add_nonneg hM hN,fun x c v hv => (norm_add_le _ _).trans
      (add_le_add (hbd x c v hv) (hbd' x c v hv))⟩
  bdd_pd J := by
    obtain ⟨M,hM,hbd⟩ := hF.bdd_pd J
    obtain ⟨N,hN,hbd'⟩ := hH.bdd_pd J
    refine ⟨M+N,add_nonneg hM hN,fun x c v i hv => ?_⟩
    simp only [Gr.add_apply]
    rw [pd_add ((hF.smooth.gcd x c).of_le (by simp) J) ((hH.smooth.gcd x c).of_le (by simp) J)]
    exact (norm_add_le _ _).trans (add_le_add (hbd x c v i hv) (hbd' x c v i hv))

theorem mul (hF : UniformChartTest F) (hH : UniformChartTest H) :
    UniformChartTest (fun x c v => F x c v * H x c v) where
  toScalarChartTest := hF.toScalarChartTest.mul hH.toScalarChartTest
  basic x c := (hF.basic x c).mul (hH.basic x c)
  recent := hF.recent.mul hH.recent
  oldClockIndependent x c v i hi ht := (hF.oldClockIndependent x c v i hi ht).mul (hH.oldClockIndependent x c v i hi ht)
  earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht := by
    dsimp only
    rw [hF.earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht,hH.earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht]
  degree := by
    obtain ⟨k,hk⟩ := hF.degree
    obtain ⟨j,hj⟩ := hH.degree
    refine ⟨k+j,fun x c v I hI => ?_⟩
    rw [Gr.mul_apply]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hJ)
    by_cases h : k<J.card
    · rw [hk x c v J h,zero_mul,smul_zero]
    · rw [hj x c v (I \ J) (by omega),mul_zero,smul_zero]
  jets q k := by
    obtain ⟨M,hM,hb⟩ := hF.jets q k
    obtain ⟨N,hN,hc⟩ := hH.jets q k
    refine ⟨(2:ℝ)^k*((2:ℝ)^q*(M*N)),by positivity,fun x c v I l hv hI hl => ?_⟩
    simp only [Gr.mul_apply]
    let f (J : Finset ℤ) (w : ℤ → ℝ) := (-1:ℤ)^Gr.inv J (I \ J) • (F x c w J * H x c w (I \ J))
    have hcd (J : Finset ℤ) : CD ∞ (f J) := ((hF.smooth.gcd x c J).mul (hH.smooth.gcd x c (I \ J))).zsmul _
    change |clockJet l (fun w => ∑ J ∈ I.powerset, f J w) v| ≤ _
    rw [clockJet_sum I.powerset l f (fun J _ => hcd J)]
    have ht (J : Finset ℤ) (hJ : J ∈ I.powerset) : |clockJet l (f J) v| ≤ (2:ℝ)^q*(M*N) := by
      have hsub : J.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hI
      have hsub' : (I \ J).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans hI
      have he : f J = fun w => ((-1:ℝ)^Gr.inv J (I \ J)) * (F x c w J * H x c w (I \ J)) := by
        funext w
        dsimp only [f]
        rw [← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
      rw [he,clockJet_mul_const l _ ((hF.smooth.gcd x c J).mul (hH.smooth.gcd x c (I \ J))),abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact (clockJet_mul_bound l v (hF.smooth.gcd x c J) (hH.smooth.gcd x c (I \ J)) hM hN
        (fun m hm => hb x c v J m hv hsub (hm.trans hl))
        (fun m hm => hc x c v (I \ J) m hv hsub' (hm.trans hl))).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl) (mul_nonneg hM hN))
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ht).trans ?_)
    rw [Finset.sum_const,Finset.card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hI) (by positivity)
  bdd I := by
    choose M hM hbd using hF.bdd
    choose N hN hbd' using hH.bdd
    refine ⟨∑ J ∈ I.powerset, M J*N (I \ J),Finset.sum_nonneg fun J _ => mul_nonneg (hM _) (hN _),
      fun x c v hv => ?_⟩
    rw [Gr.mul_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    rw [norm_zsmul_neg_one_pow,norm_mul]
    exact mul_le_mul (hbd J x c v hv) (hbd' _ x c v hv) (norm_nonneg _) (hM _)
  bdd_pd I := by
    choose M hM hbd using hF.bdd
    choose N hN hbd' using hH.bdd
    choose L hL hpd using hF.bdd_pd
    choose K hK hpd' using hH.bdd_pd
    refine ⟨∑ J ∈ I.powerset, (L J*N (I \ J)+M J*K (I \ J)),
      Finset.sum_nonneg fun J _ => add_nonneg (mul_nonneg (hL _) (hN _)) (mul_nonneg (hM _) (hK _)),
      fun x c v i hv => ?_⟩
    simp only [Gr.mul_apply]
    have hcdF := (hF.smooth.gcd x c).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    have hcdH := (hH.smooth.gcd x c).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    rw [pd_sum (fun J _ => ((hcdF J).mul (hcdH _)).zsmul _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
    rw [pd_zsmul _ ((hcdF J).mul (hcdH _)),norm_zsmul_neg_one_pow,pd_mul (hcdF J) (hcdH _)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul (hpd J x c v i hv) (hbd' _ x c v hv) (norm_nonneg _) (hL _))
      (mul_le_mul (hbd J x c v hv) (hpd' _ x c v i hv) (norm_nonneg _) (hM _))

theorem const_smul (hF : UniformChartTest F) (a : ℝ) :
    UniformChartTest (fun x c v => a • F x c v) := by
  simpa only [Gr.smul_eq_scalar_mul,Algebra.algebraMap_self,RingHom.id_apply] using (const (G := G) a).mul hF

theorem prod {I : Type*} (H : I → State G ℝ) (hH : ∀ i, UniformChartTest (H i)) (l : List I) :
    UniformChartTest (fun x c v => (l.map fun i => H i x c v).prod) := by
  induction l with
  | nil =>
    simpa only [List.map_nil,List.prod_nil,← Gr.one_eq_scalar] using (const (G := G) 1)
  | cons i l ih =>
    simpa only [List.map_cons,List.prod_cons] using (hH i).mul ih

end UniformChartTest

variable [MulAction G X] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderState_basic (φ : ℝ → ℝ) (o a : X) (x : History G) (c : G) :
    Basic (cylinderState φ o a x c) := by
  refine ⟨fun v t => ?_,Filter.Eventually.of_forall fun _ _ => interior_scalar _ _⟩
  unfold cylinderState
  congr 1
  rw [cylinderAverage_chart φ o a x c _ x.tame.toFinset (fun i => x.tame.mem_toFinset.mpr),
    cylinderAverage_chart φ o a x c v x.tame.toFinset (fun i => x.tame.mem_toFinset.mpr)]
  simp only [Gr.translate,add_sub_add_right_eq_sub]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderState_d_recent {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) :
    RecentScalarTest (fun (x : History G) c => d (cylinderState φ o a x c)) := by
  intro x c v I i hi hv
  have hne : i ≠ 0 := by intro he; subst i; linarith
  change d (cylinderState φ o a x c) v I = 0
  rw [show d (cylinderState φ o a x c) v = oneForm (fun j => pd j (cylinderAverage φ o a x c) v) from d_scalar _ _]
  by_cases hI : I.card = 1
  · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hI
    have he : i = j := by simpa only [hj,Finset.mem_singleton] using hi
    subst j
    rw [hj,oneForm_singleton,cylinderAverage_pd_nonzero hφ o a x c v hne]
    have hz : φ (v i-v 0) = 0 := by
      apply notMem_support.mp
      intro h
      have hh := hs (subset_tsupport _ h)
      linarith [hh.1]
    rw [hz,zero_mul]
  · exact oneForm_of_card_ne _ hI

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderAverage_oldClock_eq {φ : ℝ → ℝ} (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X)
    (x : History G) (c : G) (v : ℤ → ℝ) (i : ℤ) (hi : i < 0) (ht : v i < v 0-1) {t : ℝ} (ht' : t < v 0-1) :
    cylinderAverage φ o a x c (update v i t) = cylinderAverage φ o a x c v := by
  have hS (j : ℤ) (hj : x.b j ≠ x.b (j+1)) := x.tame.mem_toFinset.mpr hj
  rw [cylinderAverage_chart _ _ _ _ _ _ _ hS,cylinderAverage_chart _ _ _ _ _ _ _ hS,sub_right_inj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [update_of_ne hi.ne']
  by_cases hj : j = i
  · subst j
    rw [update_self,cylinderPrimitive_of_old ((subset_tsupport _).trans hs) (by linarith : 1 ≤ v 0-t),
      cylinderPrimitive_of_old ((subset_tsupport _).trans hs) (by linarith : 1 ≤ v 0-v i)]
  · rw [update_of_ne hj]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem dCylinderState_oldClock_eq {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) (x : History G) (c : G)
    (v : ℤ → ℝ) (i : ℤ) (hi : i < 0) (ht : v i < v 0-1) {t : ℝ} (ht' : t < v 0-1) :
    d (cylinderState φ o a x c) (update v i t) = d (cylinderState φ o a x c) v := by
  change d (fun w => Gr.scalar (cylinderAverage φ o a x c w)) _ = _
  rw [show cylinderState φ o a x c = (fun w => Gr.scalar (cylinderAverage φ o a x c w)) from rfl]
  simp only [d_scalar]
  apply congrArg oneForm
  funext j
  by_cases hj : j = 0
  · subst j
    simp only [cylinderAverage_pd_zero hφ hs, cylinderAverage_oldClock_eq ((tsupport_deriv_subset (f := φ)).trans hs) o a x c v i hi ht ht']
  · rw [cylinderAverage_pd_nonzero hφ o a x c _ hj,cylinderAverage_pd_nonzero hφ o a x c _ hj,update_of_ne hi.ne']
    by_cases he : j = i
    · subst j
      rw [update_self]
      have hz (s : ℝ) (h : s < v 0-1) : φ (s-v 0) = 0 := by
        apply notMem_support.mp
        intro e
        linarith [(hs (subset_tsupport _ e)).1]
      rw [hz t ht',hz _ ht]
    · rw [update_of_ne he]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderAverage_tailLocal {φ : ℝ → ℝ} (hi : Integrable φ)
    (hs : Function.support φ ⊆ Ioo (-1:ℝ) 0) (o a : X)
    (x y : History G) (c d : G) {v w : ℤ → ℝ} (j : ℤ)
    (hv : OpenCuts v) (hw : OpenCuts w) (hj : j < 0)
    (h₀ : v j ≤ v 0-1) (h₀' : w j ≤ w 0-1)
    (hl : ∀ i, j < i → i ≤ 0 → c⁻¹*x.b i = d⁻¹*y.b i)
    (ht : ∀ i, j < i → i ≤ 0 → v i = w i) :
    cylinderAverage φ o a x c v = cylinderAverage φ o a y d w := by
  rw [(cylinderAverage_integral hi hs o a x c v).2,(cylinderAverage_integral hi hs o a y d w).2]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  by_cases hφ : φ t = 0
  · simp [hφ]
  have hT := hs hφ
  let U := (Finset.Icc j 0).filter (fun i => v i < v 0+t)
  have hMem : j ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hj.le⟩,by linarith [hT.1]⟩
  let i := U.max' ⟨j,hMem⟩
  have hI : i ∈ Finset.Icc j 0 ∧ v i < v 0+t := Finset.mem_filter.mp (U.max'_mem ⟨j,hMem⟩)
  have hIJ := Finset.mem_Icc.mp hI.1
  have hi₀ : i < 0 := by
    by_contra! h
    have he : i = 0 := le_antisymm hIJ.2 h
    rw [he] at hI
    linarith [hT.2,hI.2]
  have hRight : v 0+t ≤ v (i+1) := by
    by_contra! h
    have hm : i+1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
    have := U.le_max' _ hm
    omega
  have hNow := ht 0 hj le_rfl
  have hLeft' : w i < w 0+t := by
    rcases eq_or_lt_of_le hIJ.1 with h|h
    · rw [← h]
      linarith [hT.1]
    · rw [← ht i h hi₀.le,← hNow]
      exact hI.2
  have hRight' : w 0+t ≤ w (i+1) := by
    rw [← hNow,← ht (i+1) (by omega) (by omega)]
    exact hRight
  dsimp only
  rw [step_segment x.tame hv.strict.monotone (v 0) t i hI.2 hRight,
    step_segment y.tame hw.strict.monotone (w 0) t i hLeft' hRight']
  simp only [cosetIndicator,hl (i+1) (by omega) (by omega)]

theorem uniformChartTest_cylinderState {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) : UniformChartTest (cylinderState (G := G) φ o a) where
  toScalarChartTest := scalarChartTest_cylinderState hφ o a
  basic := cylinderState_basic φ o a
  recent := by intro x c v I i hi _; exact ite_eq_right (Finset.nonempty_iff_ne_empty.mp ⟨i,hi⟩)
  oldClockIndependent x c v i hi ht := by
    filter_upwards [Iio_mem_nhds ht] with t ht'
    exact congrArg Gr.scalar (cylinderAverage_oldClock_eq hs o a x c v i hi ht ht')
  earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht := by
    have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hs.trans Ioo_subset_Icc_self)
    exact congrArg Gr.scalar (cylinderAverage_tailLocal (hφ.continuous.integrable_of_hasCompactSupport hc)
      ((subset_tsupport _).trans hs) o a x y c d j hv hw hj h₀ h₀' hl ht)
  degree := ⟨0,fun x c v J h => by simp [cylinderState,Gr.scalar_apply,(Finset.card_pos.mp h).ne_empty]⟩
  jets q k := by
    obtain ⟨M,hM,hb⟩ := cylinderAverage_clockJet_bound (G := G) q hφ hs o a
    refine ⟨M,hM,fun x c v J l hv hJ hl => ?_⟩
    by_cases he : J = ∅
    · simp only [he,cylinderState,Gr.scalar_apply,ite_true]
      exact hb x c v l hv hl
    · simp only [cylinderState,Gr.scalar_apply,he,ite_false]
      exact (clockJet_const_bound l 0 v).trans (by simpa using hM)
  bdd J := by
    let M := ∫ t, ‖φ t‖
    have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    have hc : HasCompactSupport φ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hs.trans Ioo_subset_Icc_self)
    refine ⟨M,hM,fun x c w hw => ?_⟩
    by_cases h : J = ∅
    · simp only [cylinderState,Gr.scalar_apply,h,ite_true]
      exact cylinderAverage_bound (hφ.continuous.integrable_of_hasCompactSupport hc) ((subset_tsupport _).trans hs) o a x c w hw
    · simpa [cylinderState,Gr.scalar_apply,h] using hM
  bdd_pd J := by
    obtain ⟨M,hM,hbd⟩ := cylinderAverage_pd_bound (G := G) hφ hs o a
    refine ⟨M,hM,fun x c w i hw => ?_⟩
    by_cases h : J = ∅
    · simp only [cylinderState,Gr.scalar_apply,h,ite_true]
      exact hbd x c w i hw
    · simpa [cylinderState,Gr.scalar_apply,h,pd_const] using hM

theorem uniformChartTest_dCylinderState {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) :
    UniformChartTest (fun x c => d (cylinderState (G := G) φ o a x c)) where
  toScalarChartTest := (scalarChartTest_cylinderState hφ o a).exterior
  basic x c := by
    have hF := scalarChartTest_cylinderState (G := G) hφ o a
    refine (cylinderState_basic φ o a x c).d ((hF.smooth.gcd x c).of_le (by simp)) ?_
    filter_upwards [eventually_ge_atTop x.cuts] with S hS v t
    rw [← (cylinderState_basic φ o a x c).time v t]
    exact (hF.supported x c).eq _ _ fun i hi => slide_mem v t (hS hi)
  recent := cylinderState_d_recent hφ hs o a
  oldClockIndependent x c v i hi ht := by
    filter_upwards [Iio_mem_nhds ht] with t ht'
    exact dCylinderState_oldClock_eq hφ hs o a x c v i hi ht ht'
  earlyTailLocal x y c d v w j hv hw hj h₀ h₀' hl ht := by
    have hNow := ht 0 hj le_rfl
    change Gr.d (cylinderState φ o a x c) v = Gr.d (cylinderState φ o a y d) w
    rw [show cylinderState φ o a x c = fun u => Gr.scalar (cylinderAverage φ o a x c u) from rfl,
      show cylinderState φ o a y d = fun u => Gr.scalar (cylinderAverage φ o a y d u) from rfl,d_scalar,d_scalar]
    apply congrArg oneForm
    funext i
    by_cases h : i = 0
    · subst i
      rw [cylinderAverage_pd_zero hφ hs,cylinderAverage_pd_zero hφ hs]
      have hs' := (tsupport_deriv_subset (f:=φ)).trans hs
      have hc : HasCompactSupport (deriv φ) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs'.trans Ioo_subset_Icc_self)
      rw [cylinderAverage_tailLocal ((hφ.continuous_deriv (by simp)).integrable_of_hasCompactSupport hc)
        ((subset_tsupport _).trans hs') o a x y c d j hv hw hj h₀ h₀' hl ht]
    · rw [cylinderAverage_pd_nonzero hφ o a x c v h,cylinderAverage_pd_nonzero hφ o a y d w h]
      by_cases hi : i ≤ j
      · have hz : φ (v i-v 0) = 0 := by
          apply notMem_support.mp
          intro hh
          linarith [(hs (subset_tsupport _ hh)).1,hv.strict.monotone hi]
        have hz' : φ (w i-w 0) = 0 := by
          apply notMem_support.mp
          intro hh
          linarith [(hs (subset_tsupport _ hh)).1,hw.strict.monotone hi]
        simp [hz,hz']
      · by_cases hi₀ : i < 0
        · simp only [ht i (by omega) hi₀.le,hNow,cosetIndicator,hl i (by omega) hi₀.le,
            hl (i+1) (by omega) (by omega)]
        · have hi' : 0 < i := by omega
          simp [x.tail i hi'.le,x.tail (i+1) (by omega),y.tail i hi'.le,y.tail (i+1) (by omega)]
  degree := by
    refine ⟨1,fun x c v J hJ => ?_⟩
    rw [show d (cylinderState φ o a x c) v = oneForm (fun j => pd j (cylinderAverage φ o a x c) v) from d_scalar _ _]
    exact oneForm_of_card_ne _ (ne_of_gt hJ)
  jets q k := by
    obtain ⟨M,hM,hb⟩ := cylinderAverage_clockJet_bound (G := G) (q+1) hφ hs o a
    refine ⟨M,hM,fun x c v J l hv hJ hl => ?_⟩
    simp_rw [show ∀ w, d (cylinderState φ o a x c) w = oneForm (fun j => pd j (cylinderAverage φ o a x c) w)
      from fun w => d_scalar _ _]
    by_cases he : J.card = 1
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp he
      simp only [hj,oneForm_singleton]
      change |clockJet l (clockJet [j] (cylinderAverage φ o a x c)) v| ≤ _
      rw [← clockJet_append]
      exact hb x c v (l++[j]) hv (by simpa using hl)
    · simp only [oneForm_of_card_ne _ he]
      exact (clockJet_const_bound l 0 v).trans (by simpa using hM)
  bdd J := by
    obtain ⟨M,hM,hbd⟩ := cylinderAverage_pd_bound (G := G) hφ hs o a
    refine ⟨M,hM,fun x c w hw => ?_⟩
    rw [show d (cylinderState (G := G) φ o a x c) w = oneForm (fun i => pd i (cylinderAverage φ o a x c) w)
      from d_scalar _ _]
    by_cases h : J.card = 1
    · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
      rw [hi,oneForm_singleton]
      exact hbd x c w i hw
    · rw [oneForm_of_card_ne _ h,norm_zero]
      exact hM
  bdd_pd J := by
    obtain ⟨M,hM,hbd⟩ := cylinderAverage_pd2_bound (G := G) hφ hs o a
    refine ⟨M,hM,fun x c w i hw => ?_⟩
    simp_rw [show ∀ w, d (cylinderState (G := G) φ o a x c) w = oneForm (fun j => pd j (cylinderAverage φ o a x c) w)
      from fun w => d_scalar _ _]
    by_cases h : J.card = 1
    · obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
      simp only [hj,oneForm_singleton]
      exact hbd x c w j i hw
    · simp only [oneForm_of_card_ne _ h,pd_const,norm_zero]
      exact hM

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem cylinderState_eq_bumpCylinder (φ : ℝ → ℝ) (o a : X) :
    cylinderState (G := G) φ o a = bumpCylinderState (G := G) φ o a := by
  funext x c v
  rw [bumpCylinderState_chart φ o a x c v x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi),
    cylinderState,cylinderAverage_chart φ o a x c v x.tame.toFinset (fun i hi => x.tame.mem_toFinset.mpr hi)]

theorem uniformChartTest_bumpCylinder {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hs : tsupport φ ⊆ Ioo (-1:ℝ) 0) (o a : X) : UniformChartTest (bumpCylinderState (G := G) φ o a) :=
  by rw [← cylinderState_eq_bumpCylinder (G := G) φ o a]; exact uniformChartTest_cylinderState (G := G) hφ hs o a

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem dCylinderState_eq_dPrimitive {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (o a : X)
    (x : History G) (c : G) :
    d (cylinderState φ o a x c) = d (cosetCylinderState (cylinderPrimitive φ) o a x c) := by
  funext v
  rw [show d (cylinderState φ o a x c) v = oneForm (fun i => pd i (cylinderAverage φ o a x c) v) from d_scalar _ _,
    show d (cosetCylinderState (cylinderPrimitive φ) o a x c) v =
      oneForm (fun i => pd i (cosetHistoryAverage (cylinderPrimitive φ) o a x c) v) from d_scalar _ _]
  congr 1
  funext i
  have hcd := (cosetCylinderState_smooth (G := G) (contDiff_cylinderPrimitive hφ) o a).gcd x c ∅
  have hc : CD 1 (cosetHistoryAverage (cylinderPrimitive φ) o a x c) := by
    simpa only [cosetCylinderState,Gr.scalar_apply,ite_true] using hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  unfold cylinderAverage
  rw [pd_add (CD.const _) hc,pd_const,zero_add]

theorem uniformChartTest_windowWedge {d : ℕ} {φ : Fin d → ℝ → ℝ} {a : Fin d → X} (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hs : ∀ j, tsupport (φ j) ⊆ Ioo (-1:ℝ) 0) :
    UniformChartTest (windowWedgeState (G := G) φ a o) := by
  let F : Fin d → State G ℝ := fun j x c => Bost.An.Gr.d (cylinderState (φ j) o (a j) x c)
  have hF (j : Fin d) : UniformChartTest (F j) := uniformChartTest_dCylinderState (hφ j) (hs j) o (a j)
  have h := UniformChartTest.prod F hF (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_def,id_eq,F,dCylinderState_eq_dPrimitive (hφ _)] at h
  exact h

open BoundedContinuousFunction

def FrameInvariant (o : X) (F : State G ℝ) : Prop :=
  ∀ (x y : History G) (c d : G), (∀ i, c⁻¹ • (x.b i • o) = d⁻¹ • (y.b i • o)) → F x c = F y d

namespace FrameInvariant

variable {o : X} {F Q : State G ℝ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem const (r : ℝ) : FrameInvariant (G := G) o (fun _ _ _ => Gr.scalar r) := by
  intro x y c d h
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem add (hF : FrameInvariant o F) (hQ : FrameInvariant o Q) :
    FrameInvariant o (fun x c v => F x c v+Q x c v) := by
  intro x y c d h
  dsimp only
  rw [hF x y c d h,hQ x y c d h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem mul (hF : FrameInvariant o F) (hQ : FrameInvariant o Q) :
    FrameInvariant o (fun x c v => F x c v*Q x c v) := by
  intro x y c d h
  dsimp only
  rw [hF x y c d h,hQ x y c d h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem const_smul (hF : FrameInvariant o F) (r : ℝ) :
    FrameInvariant o (fun x c v => r • F x c v) := by
  intro x y c d h
  dsimp only
  rw [hF x y c d h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem exterior (hF : FrameInvariant o F) : FrameInvariant o (fun x c => Gr.d (F x c)) := by
  intro x y c d h
  dsimp only
  rw [hF x y c d h]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem prod {I : Type*} (F : I → State G ℝ) (hF : ∀ j, FrameInvariant o (F j)) (l : List I) :
    FrameInvariant o (fun x c v => (l.map fun i => F i x c v).prod) := by
  induction l with
  | nil => simpa only [List.map_nil,List.prod_nil,← Gr.one_eq_scalar] using (const (G := G) (o := o) 1)
  | cons i l ih => simpa only [List.map_cons,List.prod_cons] using (hF i).mul ih

end FrameInvariant

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem cylinderState_frameInvariant (φ : ℝ → ℝ) (o a : X) : FrameInvariant o (cylinderState (G := G) φ o a) := by
  intro x y c d h
  funext v
  unfold cylinderState
  congr 1
  let S := x.tame.toFinset ∪ y.tame.toFinset
  rw [cylinderAverage_chart φ o a x c v S (fun i hi => Finset.mem_union_left _ (x.tame.mem_toFinset.mpr hi)),
    cylinderAverage_chart φ o a y d v S (fun i hi => Finset.mem_union_right _ (y.tame.mem_toFinset.mpr hi))]
  have hind (i : ℤ) : cosetIndicator o a c (x.b i) = cosetIndicator o a d (y.b i) := by
    simp only [cosetIndicator,mul_smul,h]
  obtain ⟨i,hi⟩ := exists_bL x.tame
  obtain ⟨j,hj⟩ := exists_bL y.tame
  have hleft : cosetIndicator o a c (bL x.b) = cosetIndicator o a d (bL y.b) := by
    rw [← hi (min i j) (min_le_left _ _),← hj (min i j) (min_le_right _ _)]
    exact hind _
  simp_rw [hleft,hind]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] in
theorem windowWedgeState_frameInvariant {n : ℕ} {φ : Fin n → ℝ → ℝ} {a : Fin n → X} (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) : FrameInvariant o (windowWedgeState (G := G) φ a o) := by
  let F : Fin n → State G ℝ := fun j x c => Gr.d (cylinderState (φ j) o (a j) x c)
  have hF (j : Fin n) : FrameInvariant o (F j) := (cylinderState_frameInvariant (G := G) (φ j) o (a j)).exterior
  have h := FrameInvariant.prod F hF (List.ofFn id)
  simp only [List.map_ofFn,Function.comp_def,id_eq,F,dCylinderState_eq_dPrimitive (hφ _)] at h
  exact h

omit [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] in
theorem exists_uniformChartPolynomial {ι Z : Type*} [Countable ι] (o : X)
    (history : Z → History G) (frame : Z → G) (clock : Z → ℤ → ℝ)
    (coord : Z → CylinderCoordinates ι)
    (base : ∀ j : ι, ∃ F : State G ℝ, UniformChartTest F ∧ FrameInvariant o F ∧
      ∀ z, F (history z) (frame z) (clock z) = Gr.scalar ((coord z j).val))
    (f : CylinderCoordinates ι →ᵇ ℝ) (hf : f ∈ cylinderPolynomials ι) :
    ∃ F : State G ℝ, UniformChartTest F ∧ FrameInvariant o F ∧
      ∀ z, F (history z) (frame z) (clock z) = Gr.scalar (f (coord z)) := by
  unfold cylinderPolynomials at hf
  apply StarAlgebra.adjoin_induction (p := fun f _ => ∃ F : State G ℝ, UniformChartTest F ∧ FrameInvariant o F ∧
    ∀ z, F (history z) (frame z) (clock z) = Gr.scalar (f (coord z))) _ _ _ _ _ hf
  · rintro g ⟨j,rfl⟩
    exact base j
  · intro r
    exact ⟨fun _ _ _ => Gr.scalar r,UniformChartTest.const r,FrameInvariant.const r,fun _ => rfl⟩
  · intro f g _ _ hf hg
    obtain ⟨F,hF,hInvF,hvalF⟩ := hf
    obtain ⟨Q,hQ,hInvQ,hvalQ⟩ := hg
    refine ⟨fun x c v => F x c v+Q x c v,hF.add hQ,hInvF.add hInvQ,fun z => ?_⟩
    dsimp only
    rw [hvalF,hvalQ]
    exact (Gr.scalarHom.map_add (f (coord z)) (g (coord z))).symm
  · intro f g _ _ hf hg
    obtain ⟨F,hF,hInvF,hvalF⟩ := hf
    obtain ⟨Q,hQ,hInvQ,hvalQ⟩ := hg
    refine ⟨fun x c v => F x c v*Q x c v,hF.mul hQ,hInvF.mul hInvQ,fun z => ?_⟩
    dsimp only
    rw [hvalF,hvalQ]
    exact (Gr.scalarHom.map_mul (f (coord z)) (g (coord z))).symm
  · intro f _ hf
    obtain ⟨F,hF,hInv,hval⟩ := hf
    exact ⟨F,hF,hInv,fun z => by simpa only [BoundedContinuousFunction.star_apply,star_trivial] using hval z⟩

variable [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem exists_uniformMarkedWindowTest {d : ℕ} (φ : Fin d → ℝ → ℝ) (a : Fin d → X) (o : X)
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (hφs : ∀ j, tsupport (φ j) ⊆ Ioo (-1:ℝ) 0)
    (f : CylinderCoordinates (WindowCylinderIndex X) →ᵇ ℝ)
    (hf : f ∈ cylinderPolynomials (WindowCylinderIndex X)) (hσ : ∀ x, σ x • o = x) :
    ∃ F : State G ℝ, UniformChartTest F ∧ FrameInvariant o F ∧
      (∀ (w : ReducedWindow o) (J : Finset ℕ) (hJ : J ⊆ Finset.range w.val.2.1),
        let r := windowRow o w J hJ σ
        F r.x r.c r.v r.I = f (normalizedCylinderCoordinates w.val)*windowExterior φ a (w.val,J)) ∧
      ∀ z : TerminalWindowChart (G := G) o, F z.history z.frame z.clock z.marks =
        if z.column.2.card = z.marks.card then
          f (normalizedCylinderCoordinates z.column.1)*windowExterior φ a z.column else 0 := by
  let Z := ReducedWindow o ⊕ TerminalWindowChart (G := G) o
  let R (w : ReducedWindow o) := windowRow o w ∅ (Finset.empty_subset _) σ
  let H : Z → History G := Sum.elim (fun w => (R w).x) TerminalWindowChart.history
  let C : Z → G := Sum.elim (fun w => (R w).c) TerminalWindowChart.frame
  let V : Z → ℤ → ℝ := Sum.elim (fun w => (R w).v) TerminalWindowChart.clock
  let coord : Z → CylinderCoordinates (WindowCylinderIndex X) :=
    Sum.elim (fun w => normalizedCylinderCoordinates w.val) (fun z => normalizedCylinderCoordinates z.column.1)
  have hbase (j : WindowCylinderIndex X) : ∃ F : State G ℝ, UniformChartTest F ∧ FrameInvariant o F ∧ ∀ z,
      F (H z) (C z) (V z) = Gr.scalar ((coord z j).val) := by
    let ψ := rationalCylinderBump j.2.val.1 j.2.val.2
    let b := (∫ t, ‖ψ t‖)+1
    let Q := bumpCylinderState (G := G) ψ o j.1
    have hψ : ContDiff ℝ ∞ ψ := contDiff_rationalCylinderBump _ _
    have hψi : Integrable ψ := integrable_rationalCylinderBump _ _
    have hInv : FrameInvariant o Q := by
      rw [show Q = cylinderState (G := G) ψ o j.1 from (cylinderState_eq_bumpCylinder ψ o j.1).symm]
      exact cylinderState_frameInvariant ψ o j.1
    refine ⟨fun x c v => b⁻¹ • Q x c v,(uniformChartTest_bumpCylinder hψ j.2.property o j.1).const_smul _,hInv.const_smul _,?_⟩
    intro z
    cases z with
    | inl w =>
      change b⁻¹ • Q (R w).x (R w).c (R w).v = Gr.scalar ((normalizedCylinderCoordinates w.val j).val)
      have h := bumpCylinderState_windowRow ψ hψi ((subset_tsupport _).trans j.2.property) o j.1 w ∅ (Finset.empty_subset _) σ hσ
      change Q (R w).x (R w).c (R w).v = _ at h
      rw [h]
      ext E
      simp only [Gr.smul_apply,Gr.scalar_apply,normalizedCylinderCoordinates,ψ,b,smul_eq_mul]
      split_ifs <;> ring
    | inr z =>
      let p := z.timeline
      have hprof : ∀ᵐ t ∂volume, t ∈ Ioo (-1:ℝ) 0 →
        ev (cosetIndicator o j.1 z.frame) (stepP z.clock z.history.b (z.clock 0) t) =
          labelTest j.1 ((reduceWindow (-1) 0 p).sample t) :=
        (z.profile j.1).mono fun t ht h => (ht h).trans (congrArg (labelTest j.1)
          (sample_reduceWindowCuts (-1) 0 p.initial p.cuts (z.ordered.imp fun e => e.le) h.1.le h.2).symm)
      change b⁻¹ • Q z.history z.frame z.clock = Gr.scalar ((normalizedCylinderCoordinates z.column.1 j).val)
      rw [show Q z.history z.frame z.clock = Gr.scalar (pathCylinder ψ j.1 (reduceWindow (-1) 0 p)) from
        bumpCylinderState_eq_pathCylinder_ae ψ hψi ((subset_tsupport _).trans j.2.property) o j.1 z.history z.frame z.clock _ hprof]
      ext E
      simp only [Gr.smul_apply,Gr.scalar_apply,normalizedCylinderCoordinates,TerminalWindowChart.column,
        decodeWindow_windowCoordinates,ψ,b,smul_eq_mul,p]
      split_ifs <;> ring
  obtain ⟨Q,hQ,hInv,hval⟩ := exists_uniformChartPolynomial o H C V coord hbase f hf
  let W := windowWedgeState (G := G) φ a o
  refine ⟨fun x c v => Q x c v*W x c v,hQ.mul (uniformChartTest_windowWedge o hφ hφs),hInv.mul (windowWedgeState_frameInvariant o hφ),?_,?_⟩
  · intro w J hJ r
    have h := hval (Sum.inl w)
    change Q r.x r.c r.v = _ at h
    change (Q r.x r.c r.v * W r.x r.c r.v) r.I = _
    rw [h,Gr.scalar_mul_apply]
    rw [show W r.x r.c r.v r.I = _ from windowWedgeState_windowRow φ a (fun j => (hφ j).continuous) o w J hJ σ hσ]
    rfl
  · intro z
    have h := hval (Sum.inr z)
    change Q z.history z.frame z.clock = _ at h
    change (Q z.history z.frame z.clock * W z.history z.frame z.clock) z.marks = _
    rw [h,Gr.scalar_mul_apply]
    have he := windowWedgeState_reduced φ a o (fun j => (hφ j).continuous)
      (fun j => (subset_tsupport _).trans (hφs j)) z.history z.frame z.clock z.marks
      z.negative z.orderedMarks z.timeline z.ordered z.cut
    change W z.history z.frame z.clock z.marks = (if z.column.2.card = z.marks.card then windowExterior φ a z.column else 0) at he
    rw [he]
    by_cases hc : z.column.2.card = z.marks.card
    · rw [ite_eq_left hc,ite_eq_left hc]; rfl
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]


omit [TopologicalSpace X] [DiscreteTopology X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem finiteJumps_rowLabel {o : X} (y : RowIndex o) : FiniteJumps (rowLabel y) := by
  apply (Set.finite_Ico (-(rowLength y : ℤ)) 0).subset
  intro i hi
  simp only [Set.mem_Ico]
  by_contra h
  exact hi (congrArg (rowInitial y) (Fin.ext (show min _ _ = min _ _ by omega)))

omit [TopologicalSpace X] [DiscreteTopology X] [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Countable X] in
omit [Group G] in
omit [TopologicalSpace G] [MulAction G X] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem testHistory_row {o : X} (y : RowIndex o) :
    testHistory σ (rowLabel y) = rowHistory σ y := by
  have h : (testHistory σ (rowLabel y)).b = (rowHistory σ y).b := by
    rw [testHistory_b σ (finiteJumps_rowLabel y)]
    funext i
    by_cases hi : i ≤ 0
    · simp [oldLift,min_eq_left hi,rowHistory]
    · simp only [oldLift,min_eq_right (le_of_not_ge hi),rowHistory]
      congr 1
      unfold rowLabel
      congr 1
      apply Fin.ext
      change min (rowLength y) ((rowLength y:ℤ)+0).toNat = min (rowLength y) ((rowLength y:ℤ)+i).toNat
      omega
  have extHistory {x y : History G} (h : x.b = y.b) : x = y := by cases x; cases y; cases h; rfl
  exact extHistory h

omit [Group G] [TopologicalSpace G] [MulAction G X] [IsTopologicalGroup G] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X] [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X] [Countable X] in
theorem rowHistory_windowHistory {o : X} (y : RowIndex o) :
    rowHistory σ y = windowHistory y.val.1.val σ := by
  have h : (rowHistory σ y).b = (windowHistory y.val.1.val σ).b := by
    funext i
    change σ (rowInitial y ⟨min (rowLength y) ((rowLength y:ℤ)+i).toNat,by omega⟩) =
      σ (beforeWindowCut y.val.1.val (windowSlot y.val.1.val i))
    congr 1
    let n := rowLength y
    let j : Fin (n+1) := ⟨min n ((n:ℤ)+i).toNat,by omega⟩
    have he : windowSlot y.val.1.val i = j.val := by simp [windowSlot,j,n,rowLength,add_comm]
    change rowInitial y j = _
    rw [he]
    refine Fin.cases ?_ (fun k => ?_) j
    · rfl
    · simp [rowInitial,beforeWindowCut]
  have extHistory {x y : History G} (h : x.b = y.b) : x = y := by cases x; cases y; cases h; rfl
  exact extHistory h

omit [TopologicalSpace X] [DiscreteTopology X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Countable X] in
omit [DecidableEq X] in
omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G X] in
theorem stateForm_row_read {o : X} (hσ : ∀ x, σ x • o = x) (y : RowIndex o)
    {F : State G ℝ} (hF : Supported F) :
    let r := windowRow o y.val.1 y.val.2 y.property σ
    stateForm (D := D) σ F (rowLabel y) (rowTimes y) (rowMarks y) = F r.x r.c r.v r.I • (1:D) := by
  intro r
  rw [stateForm_apply,testHistory_row,rowHistory_windowHistory]
  have he : windowHistory y.val.1.val σ = r.x := rfl
  rw [he]
  have hv : F r.x 1 (rowTimes y) = F r.x 1 r.v := by
    refine (hF r.x 1).eq _ _ fun i hi => ?_
    rcases History.mem_cuts.mp hi with rfl|hi
    · change rowTimes y 0 = windowClock y.val.1.val 0
      simp [rowTimes,windowClock]
    · have h := (windowRow_jump_iff o y.val.1 y.val.2 y.property σ hσ i).mp hi
      change -(rowLength y:ℤ) ≤ i ∧ i < 0 at h
      change rowTimes y i = windowClock y.val.1.val i
      unfold rowTimes windowClock
      simp only [h.2.not_ge,ite_false,h.1,ite_true]
      have hiN : ¬ i+(y.val.1.val.2.1:ℤ) < 0 := by change ¬ i+(rowLength y:ℤ) < 0; omega
      rw [ite_eq_right hiN]
      rfl
  rw [hv]
  rfl

end UniformTest


end Bost.Index
