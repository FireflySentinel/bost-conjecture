module

public import Bost.Almost.DeRhamGraphRegularization
public import Bost.Almost.DeRhamTestCodifferential

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
open Bost.Analytic Bost.Analytic.BanachPair

namespace Bost.Lafforgue.Chart

theorem rankSum_sandwich {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (P R : X →L[ℂ] X) (b : Fin n → StrongDual ℂ X) (a : Fin n → X) (hR : ∀ x, R x = ∑ i, b i x • a i)
    (β : Fin n → StrongDual ℂ X) (hβ : ∀ i f, β i f = b i (P f)) :
    ∑ i, (β i).smulRight (P (a i)) = P.comp (R.comp P) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [sum_apply,smulRight_apply,comp_apply,hR,map_sum,map_smul,hβ]

theorem rankSum_defect_sandwich {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}
    (P R L U : X →L[ℂ] X) (b : Fin n → StrongDual ℂ X) (a : Fin n → X) (hR : ∀ x, R x = ∑ i, b i x • a i)
    (β γ : Fin n → StrongDual ℂ X) (hβ : ∀ i f, β i f = b i (P f)) (hγ : ∀ i f, γ i f = b i (U f)) :
    ∑ i, ((β i).smulRight (L (a i))+(γ i).smulRight (P (a i))) = L.comp (R.comp P)+P.comp (R.comp U) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [sum_apply,smulRight_apply,add_apply,comp_apply,hR,map_sum,map_smul,hβ,hγ,Finset.sum_add_distrib]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hpt : p ≠ ∞) (hqt : q ≠ ∞)

local notation "X" => C.wLp s p
local notation "Y" => C.wLp (-s) q
local notation "D" => C.Edom s p
local notation "D'" => C.EdomDual (s := s) (p := p) (q := q)
local notation "B" => C.formBilinear (s := s) (p := p) (q := q)
local notation "Tr" => C.formTranspose (s := s) (p := p) (q := q) hp1 hpt

def plainRank {n : ℕ} (x : Fin n → D) (y : Fin n → D') : X →L[ℂ] X :=
  ∑ i, (B (y i).val.1).smulRight (x i).val.1

def plainRankDefect {n : ℕ} (x : Fin n → D) (y : Fin n → D') : X →L[ℂ] X :=
  ∑ i, ((B (y i).val.1).smulRight (x i).val.2 +(B (y i).val.2).smulRight (x i).val.1)

include hp1 hpt hqt in
theorem plainGraph_regularizedRank_approx (S H : X →L[ℂ] X)
    (hS : AnticommutatorOn D S H) (hSc : IsCompactOperator S) (hHc : IsCompactOperator H)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (a : Fin n → testFormSubmodule (V := V)) (b : Fin n → C.testDualCore),
      ‖S-C.plainRank (fun i => C.testFormGraphEmb (a i)) (fun i => C.testDualGraphEmb (s := s) (p := p) (q := q) (b i))‖ ≤ ε ∧
      ‖H-C.plainRankDefect (fun i => C.testFormGraphEmb (a i)) (fun i => C.testDualGraphEmb (s := s) (p := p) (q := q) (b i))‖ ≤ ε := by
  obtain ⟨A,M,φ,J,hφ,hφ1,hStrong⟩ := C.exists_graphRegularizer_sequence (s := s) (p := p) hpt
  let P (n : ℕ) := (J n).P
  let W (n : ℕ) := (J n).W
  let r (n : ℕ) := (n:ℝ)+1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let U (n : ℕ) := C.plainRegularizerU (s := s) (p := p) hpt (r n) (hr n) (φ n)
  let L (n : ℕ) := U n+W n
  have hP (n : ℕ) (f : X) : ((P n f : C.Amb) : V → Lam V) =ᵐ[C.vol] C.cutConvRaw (GraphCutoff.cut (r n)) (φ n) (f : C.Amb) := by
    rw [(J n).raw_P f]
    exact C.pt_coe_ambOf (C.cutConvRaw_continuous (GraphCutoff.contDiff_cut _).continuous (φ n)
      (C.locallyIntegrable_of_memLp_wt Fact.out hpt f.2)).aestronglyMeasurable
  have hPn (n : ℕ) : ‖P n‖ ≤ A*Real.exp |s| := (J n).norm_P
  have hD := C.plainDual_strong hp1 hpt P (C.formTranspose_sequence_strong hp1 hpt hqt P φ hφ hφ1 hPn hP)
  have hW : Tendsto W atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (J n).norm_W) ?_
    simpa only [mul_one] using (decay_div_nat_succ (M*Real.exp |s|) 1)
  have hL (n : ℕ) (f : X) : (P n f,L n f) ∈ D :=
    C.plainRegularizer_graph_left hpt (r n) (hr n) (φ n) A M (J n) f
  have hR (n : ℕ) (w : X × X) (hw : w ∈ D) : P n w.2 = (L n-W n) w.1 := by
    have he : L n-W n = U n := add_sub_cancel_right _ _
    rw [he]
    exact C.plainRegularizer_graph_right hpt (r n) (hr n) (φ n) A M (J n) w hw
  have hRank (n : ℕ) (δ : ℝ) (hδ : 0 < δ) : ∃ R : X →L[ℂ] X, IsRankSum R ∧ ‖P n-R‖ < δ :=
    C.cutConvOp_rankSum_approx_finite hp1 hpt (GraphCutoff.contDiff_cut _).continuous
      (show 0 < 2*r n by positivity) (fun x hx => GraphCutoff.cut_eq_zero (hr n) hx.le)
      (φ n) (P n) (hP n) δ hδ
  have hrank := compact_rankSum_approx (M := A*Real.exp |s|) (l := atTop) S hSc P (Eventually.of_forall hPn) hStrong hRank
  have happ := hS.exists_regularized_approx_explicit (M := A*Real.exp |s|) hSc hHc P W L hPn hStrong hD hW hL hR IsRankSum hrank ε hε
  obtain ⟨j,R,hRankR,hF,hG⟩ := happ
  obtain ⟨n,a,b,hR'⟩ := hRankR
  choose c hc using fun i : Fin n => C.formBilinear_surj (s := s) (p := p) (q := q) hp1 hpt (b i)
  let x (i : Fin n) : D := ⟨(P j (a i),L j (a i)),hL j (a i)⟩
  let y (i : Fin n) : D' := ⟨(Tr (P j) (c i),Tr (U j) (c i)),
    C.plainRegularizer_dual_graph hp1 hpt (r j) (hr j) (φ j) A M (J j) (c i)⟩
  have hxt (i : Fin n) : ∃ u : testFormSubmodule (V := V), C.testFormGraphEmb u = x i := by
    have ht := C.cutConvRaw_isTest (GraphCutoff.contDiff_cut (r j)) (GraphCutoff.hasCompactSupport_cut (hr j).ne')
      (φ j) (C.locallyIntegrable_of_memLp_wt Fact.out hpt (a i).2)
    obtain ⟨ω,hω,hraw⟩ := ht
    refine ⟨⟨ω,hω⟩,C.Edom_first_injective_all hp1 hpt ?_⟩
    apply Subtype.ext
    change C.ambOf (C.frmT ω) = (P j (a i) : C.Amb)
    exact (congrArg C.ambOf hraw).symm.trans ((J j).raw_P (a i)).symm
  have hyt (i : Fin n) : ∃ u : C.testDualCore, C.testDualGraphEmb u = y i := by
    obtain ⟨ω,hω,he⟩ := C.formTranspose_cutConv_test hp1 hpt (GraphCutoff.contDiff_cut (r j)).continuous
      (R := 2*r j) (fun x hx => GraphCutoff.cut_eq_zero (hr j) hx.le) (φ j) (P j) (hP j) hqt (c i)
    let u : testFormSubmodule (V := V) := ⟨ω,hω⟩
    refine ⟨⟨(u,C.testCodifferential u),C.testCodifferential_mem u⟩,C.plainDualGraph_first_inj hp1 hpt ?_⟩
    apply Subtype.ext
    exact he.symm
  choose ax hax using hxt
  choose bx hbx using hyt
  have hxe : (fun i => C.testFormGraphEmb (ax i)) = x := funext hax
  have hye : (fun i => C.testDualGraphEmb (s := s) (p := p) (q := q) (bx i)) = y := funext hbx
  refine ⟨n,ax,bx,?_,?_⟩
  · have he : C.plainRank x y = (P j).comp (R.comp (P j)) :=
      rankSum_sandwich (P j) R b a hR' (fun i => B (y i).val.1) (fun i f =>
        (C.formTranspose_pair hp1 hpt (P j) (c i) f).trans (congrArg (fun T => T (P j f)) (hc i)))
    exact (congrArg (fun T => ‖S-T‖) ((congrArg₂ (fun u v => C.plainRank u v) hxe hye).trans he)).trans_le hF
  · have he : C.plainRankDefect x y = (L j).comp (R.comp (P j))+(P j).comp (R.comp (U j)) :=
      rankSum_defect_sandwich (P j) R (L j) (U j) b a hR' (fun i => B (y i).val.1) (fun i => B (y i).val.2)
        (fun i f => (C.formTranspose_pair hp1 hpt (P j) (c i) f).trans (congrArg (fun T => T (P j f)) (hc i)))
        (fun i f => (C.formTranspose_pair hp1 hpt (U j) (c i) f).trans (congrArg (fun T => T (U j f)) (hc i)))
    have he' : L j-W j=U j := add_sub_cancel_right _ _
    exact (congrArg (fun T => ‖H-T‖) (((congrArg₂ (fun u v => C.plainRankDefect u v) hxe hye).trans he).trans
      (congrArg (fun T => (L j).comp (R.comp (P j))+(P j).comp (R.comp T)) he'.symm))).trans_le hG

end Bost.Lafforgue.Chart
