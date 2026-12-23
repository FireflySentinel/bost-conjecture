module

public import Bost.Lafforgue.Poincare.WeilBase

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem top_ne_zero_wa : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp

theorem top_add_one_le_wa : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  le_of_eq rfl

theorem minSmoothness_le_wa : minSmoothness ℝ 2 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  simp

omit [FiniteDimensional ℝ V] in
theorem smulRight_add_wa {k : ℕ} (a : V →L[ℝ] ℝ) (u w : Alt V k) :
    a.smulRight (u + w) = a.smulRight u + a.smulRight w := by
  ext v : 1
  rw [add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smulRight_apply]
  exact smul_add (A := Alt V k) (a v) u w

omit [FiniteDimensional ℝ V] in
theorem smulRight_smul_wa {k : ℕ} (a : V →L[ℝ] ℝ) (c : ℝ) (u : Alt V k) :
    a.smulRight (c • u) = c • a.smulRight u := by
  ext v : 1
  rw [smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smulRight_apply]
  exact smul_comm (α := Alt V k) (a v) c u

omit [FiniteDimensional ℝ V] in
theorem smulRight_zero_wa {k : ℕ} (a : V →L[ℝ] ℝ) : a.smulRight (0 : Alt V k) = 0 := by
  ext v : 1
  rw [ContinuousLinearMap.smulRight_apply, zero_apply]
  exact smul_zero (A := Alt V k) (a v)

omit [FiniteDimensional ℝ V] in
theorem au_zero_wa {k : ℕ} :
    ContinuousAlternatingMap.alternatizeUncurryFin (0 : V →L[ℝ] Alt V k) = 0 :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).map_zero

omit [FiniteDimensional ℝ V] in
theorem wedge1_eq_wa {k : ℕ} (α : V →L[ℝ] ℝ) (ω : Alt V k) :
    wedge1 α ω = ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ (α.smulRight ω) := by
  simp [wedge1]

omit [FiniteDimensional ℝ V] in
theorem extDeriv_smul_fun_wa {k : ℕ} {f : V → ℝ} {ω : V → Alt V k} {y : V}
    (hf : DifferentiableAt ℝ f y) (hω : DifferentiableAt ℝ ω y) :
    extDeriv (fun A => f A • ω A) y = wedge1 (fderiv ℝ f y) (ω y) + f y • extDeriv ω y := by
  simp only [extDeriv, wedge1, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
  rw [fderiv_fun_smul hf hω, map_add, map_smul]
  exact add_comm _ _

theorem sgn_succ_wa {M : Type*} [AddCommGroup M] [Module ℝ M] (m : ℕ) (x : M) :
    -((-1 : ℝ) ^ m • x) = (-1 : ℝ) ^ (m + 1) • x := by
  rw [pow_succ, mul_neg_one, neg_smul]

namespace TForm

theorem smooth_smulFun_wa {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {ω : TForm V}
    (hω : ω.Smooth) : (smulFun f ω).Smooth :=
  fun k => hf.smul (hω k)

theorem smooth_wedge_wa {α : V → V →L[ℝ] ℝ} (hα : ContDiff ℝ (⊤ : ℕ∞) α) {ω : TForm V}
    (hω : ω.Smooth) : (wedge α ω).Smooth := by
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    show ContDiff ℝ _ fun y => wedge1 (α y) (ω k y)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp
      (hα.smulRight (hω k))

theorem smooth_wedgeList_wa (m : ℕ) {αs : Fin m → V → V →L[ℝ] ℝ}
    (hα : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (αs i)) {ω : TForm V} (hω : ω.Smooth) :
    (wedgeList m αs ω).Smooth := by
  induction m with
  | zero => exact hω
  | succ m ih => exact smooth_wedge_wa (hα 0) (ih (fun i => hα i.succ))

theorem wedge_add_wa (α : V → V →L[ℝ] ℝ) (ω η : TForm V) :
    wedge α (ω + η) = wedge α ω + wedge α η := by
  funext k
  cases k with
  | zero =>
    show (0 : V → Alt V 0) = 0 + 0
    simp
  | succ k =>
    funext A
    show wedge1 (α A) (ω k A + η k A) = wedge1 (α A) (ω k A) + wedge1 (α A) (η k A)
    rw [wedge1_eq_wa, wedge1_eq_wa, wedge1_eq_wa, smulRight_add_wa, map_add]

theorem wedge_smul_wa (α : V → V →L[ℝ] ℝ) (c : ℝ) (ω : TForm V) :
    wedge α (c • ω) = c • wedge α ω := by
  funext k
  cases k with
  | zero =>
    funext x
    exact (smul_zero (A := Alt V 0) c).symm
  | succ k =>
    funext A
    show wedge1 (α A) (c • ω k A) = c • wedge1 (α A) (ω k A)
    rw [wedge1_eq_wa, wedge1_eq_wa, smulRight_smul_wa, map_smul]

theorem wedge_zero_wa (α : V → V →L[ℝ] ℝ) : wedge α (0 : TForm V) = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    funext A
    show wedge1 (α A) (0 : Alt V k) = 0
    rw [wedge1_eq_wa, smulRight_zero_wa]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).map_zero

theorem wedgeList_zero_wa (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) :
    wedgeList m αs (0 : TForm V) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show wedge (αs 0) (wedgeList m (Fin.tail αs) 0) = 0
    rw [ih, wedge_zero_wa]

theorem smulFun_zero_wa (f : V → ℝ) : smulFun f (0 : TForm V) = 0 := by
  funext k A
  show f A • (0 : Alt V k) = 0
  exact smul_zero (A := Alt V k) (f A)

end TForm

end Bost.Lafforgue
