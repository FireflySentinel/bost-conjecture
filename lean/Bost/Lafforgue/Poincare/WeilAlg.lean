module

public import Bost.Lafforgue.Poincare.WeilSmooth
public import Bost.Lafforgue.Poincare.WeilAlgCore

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem alt_eq_zero_of_lt {m : ℕ} (hm : Module.finrank ℝ V < m) (a : Alt V m) : a = 0 := by
  ext v
  have h : ¬ LinearIndependent ℝ v := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  simpa using a.toAlternatingMap.map_linearDependent v h

namespace TForm

theorem d_add {ω η : TForm V} (hω : ω.Smooth) (hη : η.Smooth) : (ω + η).d = ω.d + η.d := by
  funext k
  cases k with
  | zero =>
    show (0 : V → Alt V 0) = 0 + 0
    simp
  | succ k =>
    funext x
    exact extDeriv_add (((hω k).differentiable top_ne_zero_wa) x)
      (((hη k).differentiable top_ne_zero_wa) x)

theorem d_sub {ω η : TForm V} (hω : ω.Smooth) (hη : η.Smooth) : (ω - η).d = ω.d - η.d := by
  funext k
  cases k with
  | zero =>
    show (0 : V → Alt V 0) = 0 - 0
    simp
  | succ k =>
    funext x
    show extDeriv (ω k - η k) x = extDeriv (ω k) x - extDeriv (η k) x
    simp only [extDeriv, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]
    rw [fderiv_sub (((hω k).differentiable top_ne_zero_wa) x)
      (((hη k).differentiable top_ne_zero_wa) x), map_sub]

theorem d_d {ω : TForm V} (hω : ω.Smooth) : ω.d.d = 0 := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero =>
      funext x
      show extDeriv (fun _ => (0 : Alt V 0)) x = 0
      simp [extDeriv, au_zero_wa]
    | succ k =>
      show extDeriv (extDeriv (ω k)) = 0
      exact extDeriv_extDeriv (hω k) minSmoothness_le_wa

theorem smooth_d {ω : TForm V} (hω : ω.Smooth) : ω.d.Smooth := by
  exact hω.d

theorem d_smulFun {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {ω : TForm V} (hω : ω.Smooth) :
    (smulFun f ω).d = wedge (fun y => fderiv ℝ f y) ω + smulFun f ω.d := by
  funext k
  cases k with
  | zero =>
    funext A
    show (0 : Alt V 0) = 0 + f A • (0 : Alt V 0)
    exact ((zero_add _).trans (smul_zero (A := Alt V 0) (f A))).symm
  | succ k =>
    funext y
    exact extDeriv_smul_fun_wa ((hf.differentiable top_ne_zero_wa) y)
      (((hω k).differentiable top_ne_zero_wa) y)

theorem d_wedge_fderiv {f : V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) {ω : TForm V}
    (hω : ω.Smooth) : (wedge (fun y => fderiv ℝ f y) ω).d = -wedge (fun y => fderiv ℝ f y) ω.d := by
  have hw : wedge (fun y => fderiv ℝ f y) ω = (smulFun f ω).d - smulFun f ω.d := by
    rw [d_smulFun hf hω, add_sub_cancel_right]
  rw [hw, d_sub (smooth_d (smooth_smulFun_wa hf hω)) (smooth_smulFun_wa hf (smooth_d hω)),
    d_d (smooth_smulFun_wa hf hω), d_smulFun hf (smooth_d hω), d_d hω, smulFun_zero_wa]
  abel

theorem d_wedgeList (m : ℕ) {fs : Fin m → V → ℝ} (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fs i))
    {ω : TForm V} (hω : ω.Smooth) :
    (wedgeList m (fun i y => fderiv ℝ (fs i) y) ω).d =
      ((-1 : ℝ) ^ m) • wedgeList m (fun i y => fderiv ℝ (fs i) y) ω.d := by
  induction m with
  | zero =>
    show ω.d = ((-1 : ℝ) ^ 0) • ω.d
    rw [pow_zero, one_smul]
  | succ m ih =>
    have hs := smooth_wedgeList_wa m (αs := fun i y => fderiv ℝ (fs i.succ) y)
      (fun i => (hf i.succ).fderiv_right top_add_one_le_wa) hω
    show (wedge (fun y => fderiv ℝ (fs 0) y)
        (wedgeList m (fun i y => fderiv ℝ (fs i.succ) y) ω)).d =
      ((-1 : ℝ) ^ (m + 1)) • wedge (fun y => fderiv ℝ (fs 0) y)
        (wedgeList m (fun i y => fderiv ℝ (fs i.succ) y) ω.d)
    rw [d_wedge_fderiv (hf 0) hs, ih (fun i => hf i.succ), wedge_smul_wa]
    exact sgn_succ_wa (M := TForm V) m _

theorem wedgeList_add (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (ω η : TForm V) :
    wedgeList m αs (ω + η) = wedgeList m αs ω + wedgeList m αs η := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show wedge (αs 0) (wedgeList m (Fin.tail αs) (ω + η)) =
      wedge (αs 0) (wedgeList m (Fin.tail αs) ω) + wedge (αs 0) (wedgeList m (Fin.tail αs) η)
    rw [ih, wedge_add_wa]

theorem wedgeList_smul (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (c : ℝ) (ω : TForm V) :
    wedgeList m αs (c • ω) = c • wedgeList m αs ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show wedge (αs 0) (wedgeList m (Fin.tail αs) (c • ω)) =
      c • wedge (αs 0) (wedgeList m (Fin.tail αs) ω)
    rw [ih, wedge_smul_wa]

theorem wedgeList_sub (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) (ω η : TForm V) :
    wedgeList m αs (ω - η) = wedgeList m αs ω - wedgeList m αs η := by
  rw [eq_sub_iff_add_eq, ← wedgeList_add, sub_add_cancel]

theorem wedgeList_sum (m : ℕ) (αs : Fin m → V → V →L[ℝ] ℝ) {ι : Type} (s : Finset ι)
    (ω : ι → TForm V) : wedgeList m αs (∑ i ∈ s, ω i) = ∑ i ∈ s, wedgeList m αs (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, wedgeList_zero_wa]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wedgeList_add, ih]

theorem smulFun_add (f : V → ℝ) (ω η : TForm V) :
    smulFun f (ω + η) = smulFun f ω + smulFun f η := by
  funext k A
  show f A • (ω k A + η k A) = f A • ω k A + f A • η k A
  exact smul_add (f A) (ω k A) (η k A)

theorem smulFun_smul (f : V → ℝ) (c : ℝ) (ω : TForm V) : smulFun f (c • ω) = c • smulFun f ω := by
  funext k A
  show f A • (c • ω k A) = c • (f A • ω k A)
  exact smul_comm (f A) c (ω k A)

theorem smulFun_sub (f : V → ℝ) (ω η : TForm V) :
    smulFun f (ω - η) = smulFun f ω - smulFun f η := by
  rw [eq_sub_iff_add_eq, ← smulFun_add, sub_add_cancel]

theorem smulFun_sum (f : V → ℝ) {ι : Type} (s : Finset ι) (ω : ι → TForm V) :
    smulFun f (∑ i ∈ s, ω i) = ∑ i ∈ s, smulFun f (ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, smulFun_zero_wa]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smulFun_add, ih]

end TForm

end Bost.Lafforgue
