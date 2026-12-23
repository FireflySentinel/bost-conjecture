module

public import Bost.Almost.DeRhamTransposeCompatibility
public import Bost.Almost.DeRhamContraction
public import Bost.Almost.FormTranspose
public import Bost.Almost.DeRhamWeightedSection
public import Bost.Almost.DeRhamRightJGraph

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

section GraphAlgebra

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  (B : Y →L[ℂ] X →L[ℂ] ℂ) (D : Submodule ℂ (X × X))
  (J W P : X →L[ℂ] X) (Jt Wt Pt : Y →L[ℂ] Y) (a : ℂ)
  (hJ : ∀ y x, B (Jt y) x = B y (J x))
  (hW : ∀ y x, B (Wt y) x = B y (W x))
  (hP : ∀ y x, B (Pt y) x = B y (P x))
  (hR : ∀ x ∈ D, (J x.1,x.1-J (x.2+a • W x.1)-P x.1-a • W (J x.1)) ∈ D)

include hJ hW hP hR in
theorem pairingDualGraph_contraction (y : pairingDualGraph B D) :
    (Jt y.val.1,y.val.1-Jt y.val.2-a • Wt (Jt y.val.1)-Pt y.val.1-a • Jt (Wt y.val.1)) ∈
      pairingDualGraph B D := by
  intro x hx
  have he := y.property _ (hR x hx)
  change B y.val.2 (J x.1) = B y.val.1
    (x.1-J (x.2+a • W x.1)-P x.1-a • W (J x.1)) at he
  change B (y.val.1-Jt y.val.2-a • Wt (Jt y.val.1)-Pt y.val.1-a • Jt (Wt y.val.1)) x.1 =
    B (Jt y.val.1) x.2
  simp only [map_add,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,hJ,hW,hP] at he ⊢
  abel_nf at he ⊢
  linear_combination -he

def pairingDualGraphContraction (hJ : ∀ y x, B (Jt y) x = B y (J x))
    (hW : ∀ y x, B (Wt y) x = B y (W x))
    (hP : ∀ y x, B (Pt y) x = B y (P x))
    (hR : ∀ x ∈ D, (J x.1,x.1-J (x.2+a • W x.1)-P x.1-a • W (J x.1)) ∈ D) :
    pairingDualGraph B D →L[ℂ] pairingDualGraph B D :=
  let u := ContinuousLinearMap.fst ℂ Y Y
  let v := ContinuousLinearMap.snd ℂ Y Y
  let A₀ := Jt.comp u
  let B₀ := u-Jt.comp v-a • (Wt.comp Jt).comp u-Pt.comp u-a • (Jt.comp Wt).comp u
  ((A₀.prod B₀).comp (pairingDualGraph B D).subtypeL).codRestrict _
    (pairingDualGraph_contraction B D J W P Jt Wt Pt a hJ hW hP hR)


end GraphAlgebra

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
    (C : Chart V Q) {t a : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

local notation "X" => C.wLp t p
local notation "Y" => C.wLp (-t) q
local notation "E" => C.Edom t p
local notation "D" => C.EdomDual (s := t) (p := p) (q := q)
local notation "B" => C.formBilinear (s := t) (p := p) (q := q)
variable (ht : C.regionA t a p)

local notation "J" => C.deRhamThetaJForm (t := t) (p := p) a
local notation "one" => C.deRhamThetaOne a ht

def thetaRightPForm : X →L[ℂ] X :=
  (ContinuousLinearMap.toSpanSingleton ℂ one).comp (C.deRhamThetaAugCoeff a)

local notation "Jt" => C.formTranspose (s := t) (p := p) (q := q) (And.left (And.right (And.right ht))) (And.left (And.right (And.right (And.right ht)))) J
local notation "Wt" => C.formTranspose (s := t) (p := p) (q := q) (And.left (And.right (And.right ht))) (And.left (And.right (And.right (And.right ht)))) (C.rhoWedgeOp t p)
local notation "Pt" => C.formTranspose (s := t) (p := p) (q := q) (And.left (And.right (And.right ht))) (And.left (And.right (And.right (And.right ht)))) (C.thetaRightPForm ht)

private theorem hatPair_inr_right (y : ℂ × Y) (x : X) : C.hatPair y (0,x) = B y.2 x := by
  simp only [hatPair,mul_zero,zero_add]
  exact (C.formBilinear_apply (s := t) (p := p) (q := q) y.2 x).symm

private theorem hatPair_inr_left (y : Y) (x : ℂ × X) : C.hatPair (0,y) x = B y x.2 := by
  simp only [hatPair,zero_mul,zero_add]
  exact (C.formBilinear_apply (s := t) (p := p) (q := q) y x.2).symm

theorem thetaLeftJForm_JAtop (y : Y) : Jt y = (C.JAtop t a p q (0,y)).2 := by
  apply C.formPair_unique ht.2.2.1 ht.2.2.2.1
  intro x
  calc
    _ = B y (J x) := C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 _ y x
    _ = B y (C.JAop t a p (0,x)).2 := congrArg (B y) rfl
    _ = C.hatPair (0,y) (C.JAop t a p (0,x)) := (C.hatPair_inr_left y _).symm
    _ = C.hatPair (C.JAtop t a p q (0,y)) (0,x) := (C.JAtop_pair ht (0,y) (0,x)).symm
    _ = _ := C.hatPair_inr_right _ x

omit [p.HolderConjugate q] in
private theorem hatPair_scalar_left (c : ℂ) (x : ℂ × X) : C.hatPair (c,(0 : Y)) x = c*x.1 := by
  have he : (∫ z, Lam.bil V ((0 : C.Amb) z) ((x.2 : C.Amb) z) ∂C.vol) = 0 := by
    rw [← integral_zero V ℂ]
    apply integral_congr_ae
    filter_upwards [AEEqFun.coeFn_zero (μ := C.vol) (β := Lam V)] with z hz
    rw [hz,Lam.bil_comm]
    exact map_zero (Lam.bilLinear _)
  exact (congrArg (c*x.1+·) he).trans (add_zero _)


private theorem pairing_rank_one {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (B₀ : U →L[ℂ] W →L[ℂ] ℂ)
    (u v : U) (x z : W) (c : ℂ) (h : B₀ v x = c) :
    B₀ u (c • z) = B₀ (B₀ u z • v) x := by
  rw [map_smul,map_smul,smul_apply,h,smul_eq_mul,smul_eq_mul,mul_comm]

theorem thetaLeftPForm_JAtop (y : Y) :
    Pt y = B y one • (C.JAtop t a p q (1,0)).2 := by
  apply C.formPair_unique ht.2.2.1 ht.2.2.2.1
  intro x
  have h := C.JAtop_pair ht (1,(0 : Y)) (0,x)
  have h₁ : B (C.JAtop t a p q (1,0)).2 x = (C.JAop t a p (0,x)).1 :=
    (C.hatPair_inr_right (C.JAtop t a p q (1,0)) x).symm.trans
      (h.trans ((C.hatPair_scalar_left (q := q) 1 (C.JAop t a p (0,x))).trans (one_mul _)))
  have e := pairing_rank_one B y (C.JAtop t a p q (1,0)).2 x one (C.JAop t a p (0,x)).1 h₁
  have h := C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 (C.thetaRightPForm ht) y x
  have h' := h.trans e
  exact h'

theorem thetaRightContraction_mem (x : X × X) (hx : x ∈ E) :
    (J x.1,x.1-J (x.2+(a:ℂ) • C.rhoWedgeOp t p x.1)
      -C.thetaRightPForm ht x.1-(a:ℂ) • C.rhoWedgeOp t p (J x.1)) ∈ E :=
  (C.deRhamThetaJ_val a ht ⟨x,hx⟩) ▸ (C.deRhamThetaJ a ht ⟨x,hx⟩).property

def thetaLeftContraction : D →L[ℂ] D :=
  pairingDualGraphContraction B E J (C.rhoWedgeOp t p) (C.thetaRightPForm ht)
    Jt Wt Pt (a:ℂ)
    (C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 _) (C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 _)
    (C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 _) (C.thetaRightContraction_mem ht)

theorem thetaLeftContraction_val (y : D) :
    (C.thetaLeftContraction ht y).val =
      (Jt y.val.1,y.val.1-Jt y.val.2-(a:ℂ) • Wt (Jt y.val.1)-Pt y.val.1-(a:ℂ) • Jt (Wt y.val.1)) := rfl

theorem thetaContraction_pair (y : D) (x : E) :
    B (C.thetaLeftContraction ht y).val.1 x.val.1 = B y.val.1 (C.thetaRightContraction ht.2.2 rfl x).val.1 := by
  have h := C.formTranspose_pair ht.2.2.1 ht.2.2.2.1 J y.val.1 x.val.1
  have h₁ := congrArg (fun z : Y × Y => B z.1 x.val.1) (C.thetaLeftContraction_val ht y)
  have h₂ := congrArg (B y.val.1) (C.deRhamThetaJ_first a ht x)
  exact h₁.trans (h.trans h₂.symm)

section UniformNorm

private theorem graphContraction_norm_aux {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {D₀ : Submodule ℂ (U × U)} (J₀ W₀ P₀ : U →L[ℂ] U) (T₀ : D₀ →L[ℂ] D₀) (a : ℂ)
    (hT : ∀ y : D₀, (T₀ y).val = (J₀ y.val.1,
      y.val.1-J₀ y.val.2-a • W₀ (J₀ y.val.1)-P₀ y.val.1-a • J₀ (W₀ y.val.1))) :
    ‖T₀‖ ≤ 1+‖J₀‖+‖P₀‖+2*‖a‖*‖J₀‖*‖W₀‖ := by
  have hJ := norm_nonneg J₀
  have hW := norm_nonneg W₀
  have hP := norm_nonneg P₀
  have ha := norm_nonneg a
  apply opNorm_le_bound _ (by positivity)
  intro y
  change ‖(T₀ y).val‖ ≤ _ * ‖y.val‖
  rw [hT y,Prod.norm_def,max_le_iff]
  have h₁ : ‖J₀ y.val.1‖ ≤ ‖J₀‖*‖y.val‖ :=
    (J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hJ)
  have h₂ : ‖J₀ y.val.2‖ ≤ ‖J₀‖*‖y.val‖ :=
    (J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) hJ)
  have h₃ : ‖a • W₀ (J₀ y.val.1)‖ ≤ ‖a‖*(‖W₀‖*(‖J₀‖*‖y.val‖)) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((W₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ hW)) ha
  have h₄ : ‖P₀ y.val.1‖ ≤ ‖P₀‖*‖y.val‖ :=
    (P₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hP)
  have h₅ : ‖a • J₀ (W₀ y.val.1)‖ ≤ ‖a‖*(‖J₀‖*(‖W₀‖*‖y.val‖)) := by
    rw [norm_smul]
    have hW' := (W₀.le_opNorm y.val.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) hW)
    exact mul_le_mul_of_nonneg_left ((J₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left hW' hJ)) ha
  constructor
  · exact h₁.trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg ha hJ) hW]) (norm_nonneg _))
  · have h6 := norm_sub_le y.val.1 (J₀ y.val.2)
    have h7 := (norm_sub_le (y.val.1-J₀ y.val.2) (a • W₀ (J₀ y.val.1))).trans (add_le_add h6 le_rfl)
    have h8 := (norm_sub_le (y.val.1-J₀ y.val.2-a • W₀ (J₀ y.val.1)) (P₀ y.val.1)).trans (add_le_add h7 le_rfl)
    calc
      _ ≤ ((‖y.val.1‖+‖J₀ y.val.2‖)+‖a • W₀ (J₀ y.val.1)‖+‖P₀ y.val.1‖)+‖a • J₀ (W₀ y.val.1)‖ :=
        (norm_sub_le _ _).trans (add_le_add h8 le_rfl)
      _ ≤ _ := by
        calc
          _ ≤ ((‖y.val‖+‖J₀‖*‖y.val‖)+‖a‖*(‖W₀‖*(‖J₀‖*‖y.val‖))+‖P₀‖*‖y.val‖)+‖a‖*(‖J₀‖*(‖W₀‖*‖y.val‖)) :=
            add_le_add (add_le_add (add_le_add (add_le_add (norm_fst_le _) h₂) h₃) h₄) h₅
          _ = _ := by ring

theorem thetaLeftJForm_norm_le (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ y : ℂ × Y, ‖C.JAtop t a p q y‖ ≤ M*‖y‖) : ‖Jt‖ ≤ M := by
  apply opNorm_le_bound _ hM
  intro y
  have h := congrArg norm (C.thetaLeftJForm_JAtop ht y)
  calc
    _ = ‖(C.JAtop t a p q (0,y)).2‖ := h
    _ ≤ ‖C.JAtop t a p q (0,y)‖ := _root_.norm_snd_le _
    _ ≤ M*‖((0,y) : ℂ × Y)‖ := hJ _
    _ = _ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem thetaLeftPForm_norm_le (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hJ : ∀ y : ℂ × Y, ‖C.JAtop t a p q y‖ ≤ M*‖y‖) (hOne : ‖one‖ ≤ N) : ‖Pt‖ ≤ M*N := by
  apply opNorm_le_bound _ (mul_nonneg hM hN)
  intro y
  have hPair : ‖B y one‖ ≤ ‖y‖*N := by
    have hC := ((B).le_opNorm y)
    have hB : ‖B‖ ≤ 1 := C.formBilinear_norm
    exact ((B y).le_opNorm one).trans (mul_le_mul ((hC.trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))).trans_eq (one_mul _)) hOne (norm_nonneg _) (norm_nonneg _))
  have hJ₁ : ‖(C.JAtop t a p q (1,0)).2‖ ≤ M :=
    (_root_.norm_snd_le _).trans ((hJ (1,0)).trans_eq (by rw [Prod.norm_def,norm_one,norm_zero,max_eq_left zero_le_one,mul_one]))
  rw [C.thetaLeftPForm_JAtop ht,norm_smul]
  exact (mul_le_mul hPair hJ₁ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hN)).trans_eq (by ring)

local instance leftGraphSeminorm : SeminormedAddCommGroup D := Submodule.seminormedAddCommGroup D
local instance leftGraphNorm : NormedAddCommGroup D := Submodule.normedAddCommGroup D
local instance leftGraphSpace : NormedSpace ℂ D := Submodule.normedSpace D

theorem thetaLeftContraction_norm_le (M N A : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hJ : ∀ y : ℂ × Y, ‖C.JAtop t a p q y‖ ≤ M*‖y‖) (hOne : ‖one‖ ≤ N) (ha : |a| ≤ A) :
    ‖C.thetaLeftContraction (q := q) ht‖ ≤ 1+M+M*N+2*A*M*C.rhoWedgeBound := by
  have hj := C.thetaLeftJForm_norm_le ht M hM hJ
  have hp := C.thetaLeftPForm_norm_le ht M N hM hN hJ hOne
  have hw : ‖Wt‖ ≤ C.rhoWedgeBound := (C.formTranspose_norm ht.2.2.1 ht.2.2.2.1 _).trans C.rhoWedgeOp_norm
  have ha' : ‖(a:ℂ)‖ ≤ A := (Complex.norm_real a).trans_le (by simpa only [Real.norm_eq_abs] using ha)
  refine (graphContraction_norm_aux Jt Wt Pt (C.thetaLeftContraction ht) (a:ℂ) (C.thetaLeftContraction_val ht)).trans ?_
  gcongr

end UniformNorm

end Bost.Lafforgue.Chart
