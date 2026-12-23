module

public import Bost.Lafforgue.Poincare.WeilSmoothParam

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace TForm

variable {P P' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P']

theorem JSmooth.comp {Ω : P → TForm V} (hΩ : JSmooth Ω) {φ : P' → P}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : JSmooth (Ω ∘ φ) := by
  intro k
  exact (hΩ k).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)

theorem JSmooth.smooth {Ω : P → TForm V} (hΩ : JSmooth Ω) (p : P) : (Ω p).Smooth := by
  intro k
  exact (hΩ k).comp (contDiff_const.prodMk contDiff_id)

theorem jsmooth_const {ω : TForm V} (hω : ω.Smooth) : JSmooth (fun _ : P => ω) := by
  intro k
  exact (hω k).comp contDiff_snd

theorem JSmooth.add {Ω Ω' : P → TForm V} (h : JSmooth Ω) (h' : JSmooth Ω') :
    JSmooth (fun p => Ω p + Ω' p) := by
  intro k
  exact (h k).add (h' k)

theorem JSmooth.smul {Ω : P → TForm V} (h : JSmooth Ω) (c : ℝ) : JSmooth (fun p => c • Ω p) := by
  intro k
  exact (h k).const_smul c

theorem JSmooth.sum {ι : Type} (s : Finset ι) {Ω : ι → P → TForm V}
    (h : ∀ i ∈ s, JSmooth (Ω i)) : JSmooth (fun p => ∑ i ∈ s, Ω i p) := by
  intro k
  have := ContDiff.sum (s := s) (f := fun i (q : P × V) => Ω i q.1 k q.2) (fun i hi => h i hi k)
  convert this using 1
  ext q
  simp [Finset.sum_apply]

theorem JSmooth.wedge {α : P → V → V →L[ℝ] ℝ}
    (hα : ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => α q.1 q.2) {Ω : P → TForm V} (hΩ : JSmooth Ω) :
    JSmooth (fun p => TForm.wedge (α p) (Ω p)) := by
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    show ContDiff ℝ _ fun q : P × V => wedge1 (α q.1 q.2) (Ω q.1 k q.2)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp
      (hα.smulRight (hΩ k))

theorem JSmooth.smulFun {f : P → V → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => f q.1 q.2)
    {Ω : P → TForm V} (hΩ : JSmooth Ω) : JSmooth (fun p => TForm.smulFun (f p) (Ω p)) := by
  intro k
  exact hf.smul (hΩ k)

theorem JSmooth.wedgeList_aux (m : ℕ) (αs : P → Fin m → V → V →L[ℝ] ℝ)
    (hα : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => αs q.1 i q.2) {Ω : P → TForm V}
    (hΩ : JSmooth Ω) : JSmooth (fun p => TForm.wedgeList m (αs p) (Ω p)) := by
  induction m with
  | zero => exact hΩ
  | succ m ih =>
    exact JSmooth.wedge (hα 0) (ih (fun p => Fin.tail (αs p)) (fun i => hα i.succ))

theorem JSmooth.wedgeList (m : ℕ) {αs : P → Fin m → V → V →L[ℝ] ℝ}
    (hα : ∀ i, ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => αs q.1 i q.2) {Ω : P → TForm V}
    (hΩ : JSmooth Ω) : JSmooth (fun p => TForm.wedgeList m (αs p) (Ω p)) := by
  exact JSmooth.wedgeList_aux m αs hα hΩ

theorem JSmooth.d {Ω : P → TForm V} (hΩ : JSmooth Ω) : JSmooth (fun p => (Ω p).d) := by
  intro k
  cases k with
  | zero => exact contDiff_const
  | succ k =>
    show ContDiff ℝ _ fun q : P × V => extDeriv (Ω q.1 k) q.2
    have hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (q : P × V) (y : V) => Ω q.1 k y) :=
      (hΩ k).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have h : ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => fderiv ℝ (Ω q.1 k) q.2 :=
      ContDiff.fderiv (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
        (f := fun (q : P × V) (y : V) => Ω q.1 k y) (g := fun q => q.2)
        hu contDiff_snd (by simp)
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ V ℂ).contDiff.comp h

theorem jsmooth_constForm {c : P → ℂ} (hc : ContDiff ℝ (⊤ : ℕ∞) c) :
    JSmooth (fun p => constForm (V := V) (c p)) := by
  intro k
  cases k with
  | zero =>
    show ContDiff ℝ _ fun q : P × V => ContinuousAlternatingMap.constOfIsEmpty ℝ V (Fin 0) (c q.1)
    exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ V ℂ (Fin 0)).contDiff.comp
      (hc.comp contDiff_fst)
  | succ k => exact contDiff_const

end TForm

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

theorem contDiff_tauW' : ContDiff ℝ (⊤ : ℕ∞) fun q : V × V => C.tauW q.1 q.2 := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub C.contDiff_dist_sq)).div_const _

theorem contDiff_dtau : ContDiff ℝ (⊤ : ℕ∞) fun q : V × V => C.dtau q.1 q.2 := by
  have hu : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (q : V × V) (y : V) => C.tauW q.1 y) := by
    have e : (Function.uncurry fun (q : V × V) (y : V) => C.tauW q.1 y) =
        (fun q : V × V => C.tauW q.1 q.2) ∘ (fun r : (V × V) × V => (r.1.1, r.2)) :=
      funext fun r => rfl
    rw [e]
    exact C.contDiff_tauW'.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact ContDiff.fderiv (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
    (f := fun (q : V × V) (y : V) => C.tauW q.1 y) (g := fun q : V × V => q.2)
    hu contDiff_snd (by simp)

theorem tauW_eq_zero' (x y : V) (h : 2 ≤ C.dist x y ^ 2) : C.tauW x y = 0 := by
  simp only [tauW, bumpR]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_div]

theorem dtau_eq_zero (x y : V) (h : 2 < C.dist x y ^ 2) : C.dtau x y = 0 := by
  have hev : C.tauW x =ᶠ[𝓝 y] fun _ => 0 := by
    have ho : IsOpen {y' : V | 2 < C.dist x y' ^ 2} :=
      isOpen_lt continuous_const
        ((C.continuous_dist.comp (by fun_prop : Continuous fun y' : V => (x, y'))).pow 2)
    filter_upwards [ho.mem_nhds h] with y' hy'
    exact C.tauW_eq_zero' x y' (le_of_lt hy')
  show fderiv ℝ (C.tauW x) y = 0
  rw [hev.fderiv_eq]
  simp

end Chart

end Bost.Lafforgue
