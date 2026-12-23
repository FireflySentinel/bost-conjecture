module

public import Bost.Almost.DeRhamRightFieldOperator
public import Bost.Almost.DeRhamThetaOneBound

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace Bost.Lafforgue.Chart

theorem graphContraction_norm_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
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


theorem thetaRightProjection_norm_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    (ℓ : U →L[ℂ] ℂ) (v : U) (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hℓ : ‖ℓ‖ ≤ M) (hv : ‖v‖ ≤ N) : ‖ℓ.smulRight v‖ ≤ M*N := by
  apply opNorm_le_bound _ (mul_nonneg hM hN)
  intro y
  rw [ContinuousLinearMap.smulRight_apply,norm_smul]
  exact (mul_le_mul ((ℓ.le_opNorm y).trans (mul_le_mul_of_nonneg_right hℓ (norm_nonneg _))) hv (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).trans_eq (by ring)

theorem graphContraction_norm_bound' {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {D₀ : Submodule ℂ (U × U)} (J₀ W₀ P₀ : U →L[ℂ] U) (T₀ : D₀ →L[ℂ] D₀) (a : ℂ)
    (hT : ∀ y : D₀, (T₀ y).val = (J₀ y.val.1,
      y.val.1-J₀ (y.val.2+a • W₀ y.val.1)-P₀ y.val.1-a • W₀ (J₀ y.val.1))) :
    ‖T₀‖ ≤ 1+‖J₀‖+‖P₀‖+2*‖a‖*‖J₀‖*‖W₀‖ := by
  apply graphContraction_norm_bound J₀ W₀ P₀ T₀ a
  intro y
  rw [hT y,map_add,map_smul]
  congr 1
  abel

theorem graphContraction_norm_bound'' {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    {D₀ : Submodule ℂ (U × U)} (J₀ W₀ : U →L[ℂ] U) (ℓ : U →L[ℂ] ℂ) (v : U)
    (T₀ : D₀ →L[ℂ] D₀) (a : ℂ) (M N A R : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hA : 0 ≤ A) (hJ : ‖J₀‖ ≤ M) (hW : ‖W₀‖ ≤ R) (hℓ : ‖ℓ‖ ≤ M) (hv : ‖v‖ ≤ N) (ha : ‖a‖ ≤ A)
    (hT : ∀ y : D₀, (T₀ y).val = (J₀ y.val.1,
      y.val.1-J₀ (y.val.2+a • W₀ y.val.1)-ℓ y.val.1 • v-a • W₀ (J₀ y.val.1))) :
    ‖T₀‖ ≤ 1+M+M*N+2*A*M*R := by
  have hp := thetaRightProjection_norm_bound ℓ v M N hM hN hℓ hv
  refine (graphContraction_norm_bound' J₀ W₀ (ℓ.smulRight v) T₀ a hT).trans ?_
  gcongr


set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)
    {t : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ℝ) (hz : C.regionA t a p)

local notation "Y" => C.wLp t p
local notation "D" => C.Edom t p
local notation "J" => C.deRhamThetaJForm (t := t) (p := p) a
local notation "L" => C.deRhamThetaAugCoeff (t := t) (p := p) a
local notation "W" => C.rhoWedgeOp t p

theorem thetaRightJForm_norm_le (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ y : ℂ × Y, ‖C.JAop t a p y‖ ≤ M*‖y‖) : ‖J‖ ≤ M := by
  apply opNorm_le_bound _ hM
  intro y
  calc
    _ = ‖(C.JAop t a p (0,y)).2‖ := rfl
    _ ≤ ‖C.JAop t a p (0,y)‖ := _root_.norm_snd_le _
    _ ≤ M*‖((0,y) : ℂ × Y)‖ := hJ _
    _ = _ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem thetaRightAugCoeff_norm_le (M : ℝ) (hM : 0 ≤ M)
    (hJ : ∀ y : ℂ × Y, ‖C.JAop t a p y‖ ≤ M*‖y‖) : ‖L‖ ≤ M := by
  apply opNorm_le_bound _ hM
  intro y
  calc
    _ = ‖(C.JAop t a p (0,y)).1‖ := rfl
    _ ≤ ‖C.JAop t a p (0,y)‖ := _root_.norm_fst_le _
    _ ≤ M*‖((0,y) : ℂ × Y)‖ := hJ _
    _ = _ := by rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem thetaRightContraction_norm_le (M N A : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hJ : ∀ y : ℂ × Y, ‖C.JAop t a p y‖ ≤ M*‖y‖) (hOne : ‖C.deRhamThetaOne a hz‖ ≤ N) (ha : |a| ≤ A) :
    ‖C.deRhamThetaJ a hz‖ ≤ 1+M+M*N+2*A*M*C.rhoWedgeBound := by
  have hj := C.thetaRightJForm_norm_le (t := t) (p := p) a M hM hJ
  have hℓ := C.thetaRightAugCoeff_norm_le (t := t) (p := p) a M hM hJ
  have hw : ‖W‖ ≤ C.rhoWedgeBound := C.rhoWedgeOp_norm
  have ha' : ‖(a:ℂ)‖ ≤ A := (Complex.norm_real a).trans_le (by simpa only [Real.norm_eq_abs] using ha)
  exact graphContraction_norm_bound'' J W L (C.deRhamThetaOne a hz) (C.deRhamThetaJ a hz) (a:ℂ)
    M N A C.rhoWedgeBound hM hN hA hj hw hℓ hOne ha' (C.deRhamThetaJ_val a hz)

section Field

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (ρ : Z → ℝ × Ioi (0:ℝ)) (α : Z → ℝ) (hρ : Continuous ρ) (hα : Continuous α)
    (hr : ∀ z, C.regionA (ρ z).1 (α z) (ENNReal.ofReal (ρ z).2.val))
    [∀ z, Fact (1 ≤ ENNReal.ofReal (ρ z).2.val)]

local notation "F" => C.deRhamRightField ρ hρ

include hρ hα hr in
theorem uniform_JAop_field_bound : ∃ M : ℝ, 0 ≤ M ∧
    ∀ z (y : ℂ × C.wLp (ρ z).1 (ENNReal.ofReal (ρ z).2.val)),
    ‖C.JAop (ρ z).1 (α z) (ENNReal.ofReal (ρ z).2.val) y‖ ≤ M*‖y‖ := by
  let H (z : Z) : ℝ × ℝ × ℝ≥0∞ := ((ρ z).1,α z,ENNReal.ofReal (ρ z).2.val)
  have hH : Continuous H := hρ.fst.prodMk (hα.prodMk (ENNReal.continuous_ofReal.comp (continuous_subtype_val.comp hρ.snd)))
  have hk : ∀ w ∈ Set.range H, C.regionA w.1 w.2.1 w.2.2 := by rintro w ⟨z,rfl⟩; exact hr z
  obtain ⟨M,hM⟩ := C.JAop_bound (Set.range H) (isCompact_range hH) hk
  exact ⟨|M|,abs_nonneg _,fun z y => (hM (H z) ⟨z,rfl⟩ inferInstance y).trans
    (mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _))⟩

include hα in
theorem deRhamRightJFiber_uniform : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖C.deRhamRightJFiber ρ α hρ hr z‖ ≤ M := by
  obtain ⟨M,hM,hM'⟩ := C.uniform_JAop_field_bound ρ α hρ hα hr
  have hp1 (z : Z) : 1 < (ρ z).2.val := (ENNReal.one_lt_ofReal).mp (hr z).2.2.1
  obtain ⟨N,hN,hN'⟩ := C.uniform_deRhamThetaOne_norm (fun z => (ρ z).1) α (fun z => (ρ z).2.val)
    hρ.fst hα (continuous_subtype_val.comp hρ.snd) hp1 hr
  obtain ⟨A,hA⟩ := (isCompact_univ : IsCompact (univ : Set Z)).exists_bound_of_continuousOn hα.continuousOn
  have hW := C.rhoWedgeBound_nonneg
  refine ⟨1+M+M*N+2 * |A| * M*C.rhoWedgeBound,by positivity,fun z => ?_⟩
  have ha : |α z| ≤ |A| := (show |α z| ≤ A from by rw [← Real.norm_eq_abs]; exact hA z (mem_univ z)).trans (le_abs_self A)
  exact C.thetaRightContraction_norm_le (α z) (hr z) M N |A| hM hN (abs_nonneg A) (hM' z) (hN' z) ha

variable [T2Space Z]

include hα in
def deRhamRightJSectionOp : (F).sections →L[ℂ] (F).sections := by
  let h := C.deRhamRightJFiber_uniform ρ α hρ hα hr
  exact (F).fieldOp (C.deRhamRightJFiber ρ α hρ hr) (Classical.choose h)
    (Classical.choose_spec h).1 (Classical.choose_spec h).2
    (C.deRhamRightJFiber_core_approx ρ α hρ hα hr)

include hα in
theorem deRhamRightJSectionOp_eval (x : (F).sections) (z : Z) :
    (F).evalSec z (C.deRhamRightJSectionOp ρ α hρ hα hr x) =
      C.deRhamRightJFiber ρ α hρ hr z ((F).evalSec z x) := rfl

end Field

end Bost.Lafforgue.Chart
