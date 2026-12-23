module

public import Bost.Lafforgue.Poincare.BoundsGeo
public import Bost.Lafforgue.Poincare.BoundsHolder

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def schP (x : V) (F : V → ℝ≥0∞) (y : V) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (C.tauW x u) *
    (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * F (C.geod u t y)) ∂C.vol

noncomputable def schQ (x : V) (F : V → ℝ≥0∞) (_y : V) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (C.tauW x u) * F u ∂C.vol

noncomputable def schChain (O : V → (V → ℝ≥0∞) → V → ℝ≥0∞) :
    (j : ℕ) → (Fin (j + 1) → V) → (V → ℝ≥0∞) → V → ℝ≥0∞
  | 0, xs, F => O (xs 0) F
  | j + 1, xs, F => O (xs (Fin.last (j + 1))) (schChain C.schP j (Fin.init xs) F)

def schS (j : ℕ) (y : V) (ρ : ℝ) : Set (Fin (j + 1) → V) := {xs | ∀ i, C.dist (xs i) y ≤ ρ}

noncomputable def schT (O : V → (V → ℝ≥0∞) → V → ℝ≥0∞) (j : ℕ) (F : V → ℝ≥0∞) (y : V) :
    ℝ≥0∞ :=
  ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F y) xs
    ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)

def IsSchOp (O : V → (V → ℝ≥0∞) → V → ℝ≥0∞) : Prop := O = C.schP ∨ O = C.schQ

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_continuous_dist_comp {X : Type*} [TopologicalSpace X] {f g : X → V}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => C.dist (f x) (g x) :=
  C.continuous_dist.comp (hf.prodMk hg)

theorem sch_measurable_dist_comp {X : Type*} [MeasurableSpace X] {f g : X → V}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ENNReal.ofReal (C.dist (f x) (g x)) :=
  ENNReal.measurable_ofReal.comp (C.continuous_dist.measurable.comp (hf.prodMk hg))

theorem sch_measurable_tauW_comp {X : Type*} [MeasurableSpace X] {f g : X → V}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ENNReal.ofReal (C.tauW (f x) (g x)) := by
  have h := (ENNReal.measurable_ofReal.comp C.sch_continuous_tauW.measurable).comp (hf.prodMk hg)
  simpa only [Function.comp_def] using h

theorem sch_measurable_geod_comp {X : Type*} [MeasurableSpace X] {f g : X → V} {t : X → ℝ}
    (hf : Measurable f) (ht : Measurable t) (hg : Measurable g) :
    Measurable fun x => C.geod (f x) (t x) (g x) :=
  C.sch_continuous_geod.measurable.comp (hf.prodMk (ht.prodMk hg))

theorem sch_measurableSet_S (j : ℕ) (y : V) (ρ : ℝ) : MeasurableSet (C.schS j y ρ) := by
  have : C.schS j y ρ = ⋂ i, {xs : Fin (j + 1) → V | C.dist (xs i) y ≤ ρ} := by
    ext xs
    simp [schS]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous fun xs : Fin (j + 1) → V => C.dist (xs i) y :=
    C.sch_continuous_dist_comp (continuous_apply i) continuous_const
  exact (isClosed_le hc continuous_const).measurableSet

theorem sch_chain_zero (O : V → (V → ℝ≥0∞) → V → ℝ≥0∞) (xs : Fin (0 + 1) → V) (F : V → ℝ≥0∞) :
    C.schChain O 0 xs F = O (xs 0) F := rfl

theorem sch_chain_succ (O : V → (V → ℝ≥0∞) → V → ℝ≥0∞) (j : ℕ) (xs : Fin (j + 1 + 1) → V)
    (F : V → ℝ≥0∞) :
    C.schChain O (j + 1) xs F = O (xs (Fin.last (j + 1))) (C.schChain C.schP j (Fin.init xs) F) :=
  rfl

theorem sch_measurable_schP_param {α : Type} [MeasurableSpace α] {H : α × V → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun q : α × V × V => C.schP q.2.1 (fun z => H (q.1, z)) q.2.2 := by
  unfold schP
  have hτ : Measurable fun r : (α × V × V) × V => ENNReal.ofReal (C.tauW r.1.2.1 r.2) :=
    C.sch_measurable_tauW_comp (by fun_prop) (by fun_prop)
  set f : (α × V × V) × V → ℝ → ℝ≥0∞ := fun r t =>
    ENNReal.ofReal (C.dist r.2 r.1.2.2) * H (r.1.1, C.geod r.2 t r.1.2.2) with hf
  have hin : Measurable (Function.uncurry f) := by
    refine (C.sch_measurable_dist_comp (by fun_prop) (by fun_prop)).mul ?_
    exact hH.comp ((by fun_prop : Measurable fun r : ((α × V × V) × V) × ℝ => r.1.1.1).prodMk
      (C.sch_measurable_geod_comp (by fun_prop) (by fun_prop) (by fun_prop)))
  have h1 : Measurable fun r : (α × V × V) × V => ∫⁻ t in Ioc (0 : ℝ) 1, f r t :=
    hin.lintegral_prod_right
  set g : (α × V × V) → V → ℝ≥0∞ := fun q u =>
    ENNReal.ofReal (C.tauW q.2.1 u) * ∫⁻ t in Ioc (0 : ℝ) 1, f (q, u) t with hg
  have h2 : Measurable (Function.uncurry g) := hτ.mul h1
  exact h2.lintegral_prod_right

theorem sch_measurable_schQ_param {α : Type} [MeasurableSpace α] {H : α × V → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun q : α × V × V => C.schQ q.2.1 (fun z => H (q.1, z)) q.2.2 := by
  unfold schQ
  set g : (α × V × V) → V → ℝ≥0∞ := fun q u => ENNReal.ofReal (C.tauW q.2.1 u) * H (q.1, u)
    with hg
  have h2 : Measurable (Function.uncurry g) :=
    (C.sch_measurable_tauW_comp (by fun_prop) (by fun_prop)).mul (hH.comp (by fun_prop))
  exact h2.lintegral_prod_right

theorem sch_measurable_O_param {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O)
    {α : Type} [MeasurableSpace α] {H : α × V → ℝ≥0∞} (hH : Measurable H) :
    Measurable fun q : α × V × V => O q.2.1 (fun z => H (q.1, z)) q.2.2 := by
  rcases hO with rfl | rfl
  · exact C.sch_measurable_schP_param hH
  · exact C.sch_measurable_schQ_param hH

theorem sch_measurable_chain {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F : V → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun p : (Fin (j + 1) → V) × V => C.schChain O j p.1 F p.2 := by
  induction j generalizing O with
  | zero =>
    have h := C.sch_measurable_O_param hO (α := Fin (0 + 1) → V) (H := fun p => F p.2)
      (hF.comp measurable_snd)
    exact h.comp (measurable_fst.prodMk
      (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd))
  | succ j ih =>
    have hi : Measurable fun p : (Fin (j + 1 + 1) → V) × V => (Fin.init p.1, p.2) :=
      ((measurable_pi_iff.2 fun _ => measurable_pi_apply _).comp measurable_fst).prodMk
        measurable_snd
    have hH : Measurable fun p : (Fin (j + 1 + 1) → V) × V =>
        C.schChain C.schP j (Fin.init p.1) F p.2 :=
      (ih (Or.inl rfl)).comp hi
    have h := C.sch_measurable_O_param hO hH
    exact h.comp (measurable_fst.prodMk
      (((measurable_pi_apply (Fin.last (j + 1))).comp measurable_fst).prodMk measurable_snd))

theorem sch_measurable_T {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {F : V → ℝ≥0∞} (hF : Measurable F) : Measurable (C.schT O j F) := by
  set S : Set (V × (Fin (j + 1) → V)) := {p | ∀ i, C.dist (p.2 i) p.1 ≤ Real.sqrt 2} with hSdef
  have hS : MeasurableSet S := by
    have : S = ⋂ i, {p : V × (Fin (j + 1) → V) | C.dist (p.2 i) p.1 ≤ Real.sqrt 2} := by
      ext
      simp [hSdef]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have hc : Continuous fun p : V × (Fin (j + 1) → V) => C.dist (p.2 i) p.1 :=
      C.sch_continuous_dist_comp ((continuous_apply i).comp continuous_snd) continuous_fst
    exact (isClosed_le hc continuous_const).measurableSet
  have hg : Measurable fun p : V × (Fin (j + 1) → V) =>
      S.indicator (fun p => C.schChain O j p.2 F p.1) p :=
    ((C.sch_measurable_chain hO j hF).comp measurable_swap).indicator hS
  have heq : C.schT O j F = fun y => ∫⁻ xs, S.indicator (fun p => C.schChain O j p.2 F p.1) (y, xs)
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    funext y
    rfl
  rw [heq]
  exact hg.lintegral_prod_right'

theorem sch_schP_mono (x : V) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schP x F y ≤ C.schP x G y :=
  lintegral_mono fun _ => mul_le_mul_right (lintegral_mono fun _ => mul_le_mul_right (h _) _) _

theorem sch_schQ_mono (x : V) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schQ x F y ≤ C.schQ x G y :=
  lintegral_mono fun _ => mul_le_mul_right (h _) _

theorem sch_O_mono {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (x : V)
    {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) : O x F y ≤ O x G y := by
  rcases hO with rfl | rfl
  · exact C.sch_schP_mono x h y
  · exact C.sch_schQ_mono x h y

theorem sch_chain_mono {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    (xs : Fin (j + 1) → V) {F G : V → ℝ≥0∞} (h : F ≤ G) (y : V) :
    C.schChain O j xs F y ≤ C.schChain O j xs G y := by
  induction j generalizing O y with
  | zero => exact C.sch_O_mono hO _ h y
  | succ j ih =>
    rw [sch_chain_succ, sch_chain_succ]
    exact C.sch_O_mono hO _ (fun z => ih (Or.inl rfl) _ z) y

theorem sch_schP_const_mul (x : V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schP x (fun z => c * F z) y = c * C.schP x F y := by
  unfold schP
  have hin : ∀ u, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * (c * F (C.geod u t y)) =
      c * ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (C.dist u y) * F (C.geod u t y) := by
    intro u
    rw [← lintegral_const_mul' c _ hc]
    congr 1
    funext t
    ring
  simp only [hin]
  rw [← lintegral_const_mul' c _ hc]
  congr 1
  funext u
  ring

theorem sch_schQ_const_mul (x : V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schQ x (fun z => c * F z) y = c * C.schQ x F y := by
  unfold schQ
  rw [← lintegral_const_mul' c _ hc]
  congr 1
  funext u
  ring

theorem sch_O_const_mul {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (x : V)
    {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    O x (fun z => c * F z) y = c * O x F y := by
  rcases hO with rfl | rfl
  · exact C.sch_schP_const_mul x hc F y
  · exact C.sch_schQ_const_mul x hc F y

theorem sch_chain_const_mul {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    (xs : Fin (j + 1) → V) {c : ℝ≥0∞} (hc : c ≠ ∞) (F : V → ℝ≥0∞) (y : V) :
    C.schChain O j xs (fun z => c * F z) y = c * C.schChain O j xs F y := by
  induction j generalizing O y with
  | zero => exact C.sch_O_const_mul hO _ hc F y
  | succ j ih =>
    rw [sch_chain_succ, sch_chain_succ]
    have : C.schChain C.schP j (Fin.init xs) (fun z => c * F z) =
        fun z => c * C.schChain C.schP j (Fin.init xs) F z := by
      funext z
      exact ih (Or.inl rfl) _ z
    rw [this]
    exact C.sch_O_const_mul hO _ hc _ y

theorem sch_dist_le_of_tauW_ne' {x u : V} (h : C.tauW x u ≠ 0) : C.dist u x ≤ Real.sqrt 2 := by
  rw [C.dist_comm]
  exact C.sch_dist_le_of_tauW_ne x u h

theorem sch_schP_local {x c : V} {ρ R : ℝ} (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R)
    {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z) {y : V}
    (hy : y ∈ C.schBall c R) : C.schP x F y = C.schP x G y := by
  unfold schP
  refine lintegral_congr fun u => ?_
  by_cases hτ : C.tauW x u = 0
  · simp [hτ]
  have hu : C.dist u c ≤ R := by
    have h1 := C.sch_dist_le_of_tauW_ne' hτ
    have h2 := C.dist_triangle u x c
    linarith
  have hyc : C.dist y c ≤ R := by
    have : C.dist c y ≤ R := hy
    rwa [C.dist_comm]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  rw [hFG]
  show C.dist c (C.geod u t y) ≤ R
  rw [C.dist_comm]
  exact C.sch_dist_geod_le_of_le u y c ⟨ht.1.le, ht.2⟩ hyc hu

theorem sch_schQ_local {x c : V} {ρ R : ℝ} (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R)
    {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z) (y : V) :
    C.schQ x F y = C.schQ x G y := by
  unfold schQ
  refine lintegral_congr fun u => ?_
  by_cases hτ : C.tauW x u = 0
  · simp [hτ]
  have h1 := C.sch_dist_le_of_tauW_ne x u hτ
  have h2 := C.dist_triangle c x u
  rw [hFG u (show C.dist c u ≤ R by rw [C.dist_comm c x] at h2; linarith)]

theorem sch_O_local {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) {x c : V} {ρ R : ℝ}
    (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R)
    {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z) {y : V}
    (hy : y ∈ C.schBall c R) : O x F y = O x G y := by
  rcases hO with rfl | rfl
  · exact C.sch_schP_local hx hR hFG hy
  · exact C.sch_schQ_local hx hR hFG y

theorem sch_chain_local {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    (xs : Fin (j + 1) → V) {c : V} {ρ R : ℝ} (hxs : ∀ i, C.dist (xs i) c ≤ ρ)
    (hR : ρ + Real.sqrt 2 ≤ R) {F G : V → ℝ≥0∞} (hFG : ∀ z ∈ C.schBall c R, F z = G z)
    {y : V} (hy : y ∈ C.schBall c R) :
    C.schChain O j xs F y = C.schChain O j xs G y := by
  induction j generalizing O y with
  | zero => exact C.sch_O_local hO (hxs 0) hR hFG hy
  | succ j ih =>
    rw [sch_chain_succ, sch_chain_succ]
    exact C.sch_O_local hO (hxs _) hR
      (fun z hz => ih (Or.inl rfl) _ (fun i => hxs _) hz) hy

theorem sch_max_ne_top {a : ℝ≥0∞} (ha : a ≠ ∞) : max a 1 ≠ ∞ :=
  (max_lt ha.lt_top ENNReal.one_lt_top).ne

theorem sch_const_rpow_le {A B : ℝ≥0∞} {p : ℝ} (hp : 1 ≤ p) :
    A ^ (p - 1) * B ≤ (max A 1 * max B 1) ^ p :=
  calc A ^ (p - 1) * B ≤ max A 1 ^ (p - 1) * max B 1 :=
        mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) (by linarith)) (le_max_left _ _)
    _ ≤ _ := sch_rpow_sub_one_mul_le (le_max_right _ _) (le_max_right _ _) hp

theorem sch_ofReal_inv_pow_le {s : ℝ} (hs : 1 / 2 ≤ s) (n : ℕ) :
    ENNReal.ofReal ((s ^ n)⁻¹) ≤ 2 ^ n := by
  have hs0 : 0 < s := by linarith
  have h2 : (s ^ n)⁻¹ ≤ (2 : ℝ) ^ n := by
    rw [← inv_pow]
    refine pow_le_pow_left₀ (inv_nonneg.2 hs0.le) ?_ n
    rw [inv_le_comm₀ hs0 (by norm_num)]
    have : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
    linarith
  calc ENNReal.ofReal ((s ^ n)⁻¹) ≤ ENNReal.ofReal (2 ^ n) := ENNReal.ofReal_le_ofReal h2
    _ = 2 ^ n := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

theorem sch_measurable_chain_y {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    (xs : Fin (j + 1) → V) {F : V → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun y => C.schChain O j xs F y := by
  have h1 : Measurable fun y : V => (xs, y) := measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using (C.sch_measurable_chain hO j hF).comp h1

theorem sch_vol_closedBall_ne_top (R : ℝ) : C.vol (Metric.closedBall (0 : V) R) ≠ ∞ := by
  rw [← C.sch_vol_ball 0 R]
  exact (C.sch_vol_ball_lt_top 0 R).ne

theorem sch_tau_le_ind {Ct : ℝ} (hCt : ∀ x y, C.tauW x y ≤ Ct) {x c : V} {ρ R : ℝ}
    (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R) (u : V) :
    ENNReal.ofReal (C.tauW x u) ≤ (C.schBall c R).indicator (fun _ => ENNReal.ofReal Ct) u := by
  by_cases hu : u ∈ C.schBall c R
  · rw [indicator_of_mem hu]
    exact ENNReal.ofReal_le_ofReal (hCt x u)
  · have h0 : C.tauW x u = 0 := by
      by_contra hne
      apply hu
      have h1 := C.sch_dist_le_of_tauW_ne x u hne
      have h2 := C.dist_triangle c x u
      rw [C.dist_comm c x] at h2
      show C.dist c u ≤ R
      linarith
    rw [h0, ENNReal.ofReal_zero]
    exact zero_le

theorem sch_schQ_le_ball {Ct : ℝ} (hCt : ∀ x y, C.tauW x y ≤ Ct) {x c : V} {ρ R : ℝ}
    (hx : C.dist x c ≤ ρ) (hR : ρ + Real.sqrt 2 ≤ R) (F : V → ℝ≥0∞) (y : V) :
    C.schQ x F y ≤ ENNReal.ofReal Ct * ∫⁻ z in C.schBall c R, F z ∂C.vol := by
  unfold schQ
  rw [← lintegral_indicator (C.sch_measurableSet_ball c R),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  have h := C.sch_tau_le_ind hCt hx hR u
  by_cases hu : u ∈ C.schBall c R
  · rw [indicator_of_mem hu] at h ⊢
    exact mul_le_mul_left h _
  · rw [indicator_of_notMem hu] at h ⊢
    rw [nonpos_iff_eq_zero.1 h, zero_mul, mul_zero]

theorem sch_schQ_ball_bound {ρ R : ℝ} (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ p : ℝ, 1 ≤ p → ∀ (x c : V), C.dist x c ≤ ρ →
      ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, C.schQ x F y ^ p ∂C.vol ≤
          D ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  obtain ⟨Ct, -, hCt⟩ := C.sch_tauW_le
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ≥0∞, A = ENNReal.ofReal Ct * C.vol (Metric.closedBall (0 : V) R) :=
    ⟨_, rfl⟩
  have hA : A ≠ ∞ := by
    rw [hAdef]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (C.sch_vol_closedBall_ne_top R)
  refine ⟨max A 1 * max A 1, ENNReal.mul_ne_top (sch_max_ne_top hA) (sch_max_ne_top hA), ?_⟩
  intro p hp x c hx F hF
  have hBm := C.sch_measurableSet_ball c R
  have hvol : C.vol (C.schBall c R) = C.vol (Metric.closedBall (0 : V) R) := C.sch_vol_ball c R
  have hτ : Measurable fun u => ENNReal.ofReal (C.tauW x u) :=
    C.sch_measurable_tauW_comp measurable_const measurable_id
  have hmass : ∫⁻ u, ENNReal.ofReal (C.tauW x u) ∂C.vol ≤ A := by
    calc ∫⁻ u, ENNReal.ofReal (C.tauW x u) ∂C.vol ≤
          ∫⁻ u, (C.schBall c R).indicator (fun _ => ENNReal.ofReal Ct) u ∂C.vol :=
          lintegral_mono (C.sch_tau_le_ind hCt hx hR)
      _ = A := by rw [lintegral_indicator_const hBm, hvol, hAdef]
  have hpt : ∀ y, C.schQ x F y ^ p ≤
      A ^ (p - 1) * (ENNReal.ofReal Ct * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol) := by
    intro y
    calc C.schQ x F y ^ p ≤ (∫⁻ u, ENNReal.ofReal (C.tauW x u) ∂C.vol) ^ (p - 1) *
          ∫⁻ u, ENNReal.ofReal (C.tauW x u) * F u ^ p ∂C.vol :=
          sch_lintegral_holder _ hτ.aemeasurable hF.aemeasurable hp
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hmass (by linarith))
          (C.sch_schQ_le_ball hCt hx hR (fun z => F z ^ p) y)
  calc ∫⁻ y in C.schBall c R, C.schQ x F y ^ p ∂C.vol ≤
        ∫⁻ y in C.schBall c R, A ^ (p - 1) *
          (ENNReal.ofReal Ct * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol) ∂C.vol :=
        lintegral_mono fun y => hpt y
    _ = A ^ (p - 1) * A * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
        rw [setLIntegral_const, hvol, hAdef]
        ring
    _ ≤ (max A 1 * max A 1) ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol :=
        mul_le_mul_left (sch_const_rpow_le hp) _

theorem sch_double_geod_le {R : ℝ} {M : ℝ≥0∞}
    (hM : ∀ (c : V) (t : ℝ), 0 < t → t ≤ 1 → ∀ h : V → ℝ≥0∞, Measurable h →
      ∫⁻ y in C.schBall c (2 * R), h (C.geod c t y) ∂C.vol ≤
        M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol)
    (c : V) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {h : V → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y in C.schBall c R, ∫⁻ u in C.schBall c R, h (C.geod u t y) ∂C.vol ∂C.vol ≤
      C.vol (C.schBall c R) * (M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol) := by
  have hBm := C.sch_measurableSet_ball c R
  have hsub : ∀ u ∈ C.schBall c R, C.schBall c R ⊆ C.schBall u (2 * R) := by
    intro u hu z hz
    have h1 : C.dist c u ≤ R := hu
    have h2 : C.dist c z ≤ R := hz
    have h3 := C.dist_triangle u c z
    rw [C.dist_comm u c] at h3
    show C.dist u z ≤ 2 * R
    linarith
  rcases le_or_gt (1 / 2) t with h2 | h2
  · have hmeas : Measurable fun q : V × V => h (C.geod q.2 t q.1) :=
      hh.comp (C.sch_measurable_geod_comp measurable_snd measurable_const measurable_fst)
    rw [lintegral_lintegral_swap (f := fun y u => h (C.geod u t y)) hmeas.aemeasurable]
    calc ∫⁻ u in C.schBall c R, ∫⁻ y in C.schBall c R, h (C.geod u t y) ∂C.vol ∂C.vol
        ≤ ∫⁻ u in C.schBall c R, M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol ∂C.vol := by
          refine setLIntegral_mono' hBm fun u hu => ?_
          calc ∫⁻ y in C.schBall c R, h (C.geod u t y) ∂C.vol ≤
                ∫⁻ y in C.schBall u (2 * R), h (C.geod u t y) ∂C.vol :=
                lintegral_mono_set (hsub u hu)
            _ ≤ M * ENNReal.ofReal ((t ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol :=
                hM u t ht.1 ht.2 h hh
            _ ≤ M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol :=
                mul_le_mul_left (mul_le_mul_right (sch_ofReal_inv_pow_le h2 _) M) _
      _ = _ := by rw [setLIntegral_const, mul_comm]
  · calc ∫⁻ y in C.schBall c R, ∫⁻ u in C.schBall c R, h (C.geod u t y) ∂C.vol ∂C.vol
        ≤ ∫⁻ y in C.schBall c R, M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol ∂C.vol := by
          refine setLIntegral_mono' hBm fun y hy => ?_
          have he : ∀ u, C.geod u t y = C.geod y (1 - t) u := fun u => C.geod_symm u t y
          simp only [he]
          calc ∫⁻ u in C.schBall c R, h (C.geod y (1 - t) u) ∂C.vol ≤
                ∫⁻ u in C.schBall y (2 * R), h (C.geod y (1 - t) u) ∂C.vol :=
                lintegral_mono_set (hsub y hy)
            _ ≤ M * ENNReal.ofReal (((1 - t) ^ Module.finrank ℝ V)⁻¹) * ∫⁻ v, h v ∂C.vol :=
                hM y (1 - t) (by linarith) (by linarith [ht.1]) h hh
            _ ≤ M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol :=
                mul_le_mul_left (mul_le_mul_right (sch_ofReal_inv_pow_le (by linarith) _) M) _
      _ = _ := by rw [setLIntegral_const, mul_comm]

theorem sch_schP_ball_bound {ρ R : ℝ} (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ p : ℝ, 1 ≤ p → ∀ (x c : V), C.dist x c ≤ ρ →
      ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, C.schP x F y ^ p ∂C.vol ≤
          D ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  obtain ⟨Ct, -, hCt⟩ := C.sch_tauW_le
  obtain ⟨M, hMt, hM⟩ := C.sch_lintegral_geod_le (2 * R)
  obtain ⟨vB, hvB⟩ : ∃ v : ℝ≥0∞, v = C.vol (Metric.closedBall (0 : V) R) := ⟨_, rfl⟩
  have hvBt : vB ≠ ∞ := hvB ▸ C.sch_vol_closedBall_ne_top R
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ≥0∞, κ = ENNReal.ofReal Ct * ENNReal.ofReal (2 * R) := ⟨_, rfl⟩
  have hκ : κ ≠ ∞ := hκdef ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hA : κ * vB ≠ ∞ := ENNReal.mul_ne_top hκ hvBt
  have hB0 : κ * (vB * (M * 2 ^ Module.finrank ℝ V)) ≠ ∞ :=
    ENNReal.mul_ne_top hκ (ENNReal.mul_ne_top hvBt
      (ENNReal.mul_ne_top hMt (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))
  refine ⟨max (κ * vB) 1 * max (κ * (vB * (M * 2 ^ Module.finrank ℝ V))) 1,
    ENNReal.mul_ne_top (sch_max_ne_top hA) (sch_max_ne_top hB0), ?_⟩
  intro p hp x c hx F hF
  have hp0 : 0 < p := by linarith
  have hBm := C.sch_measurableSet_ball c R
  have hvol : C.vol (C.schBall c R) = vB := by rw [hvB]; exact C.sch_vol_ball c R
  have hG : Measurable ((C.schBall c R).indicator F) := hF.indicator hBm
  obtain ⟨h, hhdef⟩ : ∃ h : V → ℝ≥0∞, h = fun z => (C.schBall c R).indicator F z ^ p := ⟨_, rfl⟩
  have hh : Measurable h := by rw [hhdef]; exact hG.pow_const p
  have hhint : ∫⁻ v, h v ∂C.vol = ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
    rw [← lintegral_indicator hBm, hhdef]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ C.schBall c R
    · rw [indicator_of_mem hz, indicator_of_mem hz]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, ENNReal.zero_rpow_of_pos hp0]
  have hpt : ∀ y ∈ C.schBall c R, C.schP x F y ^ p ≤ (κ * vB) ^ (p - 1) *
      (κ * ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol) := by
    intro y hy
    have hloc : C.schP x F y = C.schP x ((C.schBall c R).indicator F) y :=
      C.sch_schP_local hx hR (fun z hz => (indicator_of_mem hz F).symm) hy
    have ha : Measurable fun q : V × ℝ =>
        ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y) :=
      (C.sch_measurable_tauW_comp measurable_const measurable_fst).mul
        (C.sch_measurable_dist_comp measurable_fst measurable_const)
    have hH : Measurable fun q : V × ℝ => (C.schBall c R).indicator F (C.geod q.1 q.2 y) :=
      hG.comp (C.sch_measurable_geod_comp measurable_fst measurable_snd measurable_const)
    have heq : C.schP x ((C.schBall c R).indicator F) y =
        ∫⁻ q, (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
          (C.schBall c R).indicator F (C.geod q.1 q.2 y)
          ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      rw [lintegral_prod (fun q : V × ℝ =>
        (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
          (C.schBall c R).indicator F (C.geod q.1 q.2 y)) (ha.mul hH).aemeasurable]
      unfold schP
      refine lintegral_congr fun u => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun t => ?_
      simp only [mul_assoc]
    have ha_le : ∀ q : V × ℝ, ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y) ≤
        (C.schBall c R ×ˢ (univ : Set ℝ)).indicator (fun _ => κ) q := by
      intro q
      have h1 := C.sch_tau_le_ind hCt hx hR q.1
      by_cases hq : q.1 ∈ C.schBall c R
      · rw [indicator_of_mem (show q ∈ C.schBall c R ×ˢ (univ : Set ℝ) from ⟨hq, mem_univ _⟩),
          hκdef]
        rw [indicator_of_mem hq] at h1
        refine mul_le_mul' h1 (ENNReal.ofReal_le_ofReal ?_)
        have e1 : C.dist c q.1 ≤ R := hq
        have e2 : C.dist c y ≤ R := hy
        have e3 := C.dist_triangle q.1 c y
        rw [C.dist_comm q.1 c] at e3
        linarith
      · rw [indicator_of_notMem hq] at h1
        rw [nonpos_iff_eq_zero.1 h1, zero_mul]
        exact zero_le
    have hmass : ∫⁻ q, ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)
        ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) ≤ κ * vB := by
      calc ∫⁻ q, ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)
            ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) ≤
            ∫⁻ q, (C.schBall c R ×ˢ (univ : Set ℝ)).indicator (fun _ => κ) q
              ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) := lintegral_mono ha_le
        _ = κ * vB := by
            rw [lintegral_indicator_const (hBm.prod MeasurableSet.univ), Measure.prod_prod, hvol,
              Measure.restrict_apply_univ, Real.volume_Ioc]
            simp
    have hsecond : ∫⁻ q, (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
        (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p
          ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) ≤
        κ * ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol := by
      calc ∫⁻ q, (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
            (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p
              ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) ≤
            ∫⁻ q, (C.schBall c R ×ˢ (univ : Set ℝ)).indicator (fun _ => κ) q *
              (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p
              ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
            lintegral_mono fun q => mul_le_mul_left (ha_le q) _
        _ = ∫⁻ q, κ * (C.schBall c R ×ˢ (univ : Set ℝ)).indicator
              (fun q => (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p) q
              ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
            refine lintegral_congr fun q => ?_
            by_cases hq : q ∈ C.schBall c R ×ˢ (univ : Set ℝ)
            · rw [indicator_of_mem hq, indicator_of_mem hq]
            · rw [indicator_of_notMem hq, indicator_of_notMem hq, zero_mul, mul_zero]
        _ = κ * ∫⁻ q in C.schBall c R ×ˢ (univ : Set ℝ),
              (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p
              ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
            rw [lintegral_const_mul' _ _ hκ, lintegral_indicator (hBm.prod MeasurableSet.univ)]
        _ = κ * ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol := by
            rw [← Measure.prod_restrict, Measure.restrict_univ,
              lintegral_prod _ (hH.pow_const p).aemeasurable, hhdef]
    calc C.schP x F y ^ p = (∫⁻ q, (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
          (C.schBall c R).indicator F (C.geod q.1 q.2 y)
          ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1)))) ^ p := by rw [hloc, heq]
      _ ≤ (∫⁻ q, ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)
            ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1)))) ^ (p - 1) *
          ∫⁻ q, (ENNReal.ofReal (C.tauW x q.1) * ENNReal.ofReal (C.dist q.1 y)) *
            (C.schBall c R).indicator F (C.geod q.1 q.2 y) ^ p
            ∂(C.vol.prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
          sch_lintegral_holder _ ha.aemeasurable hH.aemeasurable hp
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow hmass (by linarith)) hsecond
  have hm3 : Measurable fun q : (V × ℝ) × V => h (C.geod q.2 q.1.2 q.1.1) :=
    hh.comp (C.sch_measurable_geod_comp measurable_snd measurable_fst.snd measurable_fst.fst)
  have hm2 : Measurable fun q : V × ℝ => ∫⁻ u in C.schBall c R, h (C.geod u q.2 q.1) ∂C.vol :=
    hm3.lintegral_prod_right'
  have hinner : ∀ y, ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol =
      ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ u in C.schBall c R, h (C.geod u t y) ∂C.vol ∂volume := by
    intro y
    have hm : Measurable fun q : V × ℝ => h (C.geod q.1 q.2 y) :=
      hh.comp (C.sch_measurable_geod_comp measurable_fst measurable_snd measurable_const)
    exact lintegral_lintegral_swap (f := fun u t => h (C.geod u t y)) hm.aemeasurable
  calc ∫⁻ y in C.schBall c R, C.schP x F y ^ p ∂C.vol
      ≤ ∫⁻ y in C.schBall c R, (κ * vB) ^ (p - 1) *
          (κ * ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol)
          ∂C.vol := setLIntegral_mono' hBm hpt
    _ = (κ * vB) ^ (p - 1) * (κ * ∫⁻ y in C.schBall c R,
          ∫⁻ u in C.schBall c R, ∫⁻ t in Ioc (0 : ℝ) 1, h (C.geod u t y) ∂volume ∂C.vol
          ∂C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA),
          lintegral_const_mul' _ _ hκ]
    _ = (κ * vB) ^ (p - 1) * (κ * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in C.schBall c R,
          ∫⁻ u in C.schBall c R, h (C.geod u t y) ∂C.vol ∂C.vol ∂volume) := by
        congr 2
        refine (lintegral_congr fun y => hinner y).trans ?_
        exact lintegral_lintegral_swap
          (f := fun y t => ∫⁻ u in C.schBall c R, h (C.geod u t y) ∂C.vol) hm2.aemeasurable
    _ ≤ (κ * vB) ^ (p - 1) * (κ * ∫⁻ t in Ioc (0 : ℝ) 1,
          vB * (M * 2 ^ Module.finrank ℝ V * ∫⁻ v, h v ∂C.vol) ∂volume) := by
        refine mul_le_mul_right (mul_le_mul_right ?_ κ) _
        refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
        have := C.sch_double_geod_le hM c ht hh
        rwa [hvol] at this
    _ = (κ * vB) ^ (p - 1) * (κ * (vB * (M * 2 ^ Module.finrank ℝ V))) *
          ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
        rw [setLIntegral_const, Real.volume_Ioc, hhint]
        simp only [sub_zero, ENNReal.ofReal_one, mul_one]
        ring
    _ ≤ _ := mul_le_mul_left (sch_const_rpow_le hp) _

theorem sch_O_ball_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) {ρ R : ℝ}
    (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ p : ℝ, 1 ≤ p → ∀ (x c : V), C.dist x c ≤ ρ →
      ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, O x F y ^ p ∂C.vol ≤
          D ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  rcases hO with rfl | rfl
  · exact C.sch_schP_ball_bound hR
  · exact C.sch_schQ_ball_bound hR

theorem sch_chain_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ)
    {ρ R : ℝ} (hR : ρ + Real.sqrt 2 ≤ R) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ p : ℝ, 1 ≤ p → ∀ (c : V) (xs : Fin (j + 1) → V),
      (∀ i, C.dist (xs i) c ≤ ρ) → ∀ F : V → ℝ≥0∞, Measurable F →
        ∫⁻ y in C.schBall c R, C.schChain O j xs F y ^ p ∂C.vol ≤
          D ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
  induction j generalizing O with
  | zero =>
    obtain ⟨D, hD, hb⟩ := C.sch_O_ball_bound hO hR
    exact ⟨D, hD, fun p hp c xs hxs F hF => hb p hp (xs 0) c (hxs 0) F hF⟩
  | succ j ih =>
    obtain ⟨D1, hD1, hb1⟩ := C.sch_O_ball_bound hO hR
    obtain ⟨D2, hD2, hb2⟩ := ih (Or.inl rfl)
    refine ⟨D1 * D2, ENNReal.mul_ne_top hD1 hD2, fun p hp c xs hxs F hF => ?_⟩
    have hm := C.sch_measurable_chain_y (Or.inl rfl) j (Fin.init xs) hF
    rw [sch_chain_succ]
    calc ∫⁻ y in C.schBall c R,
          O (xs (Fin.last (j + 1))) (C.schChain C.schP j (Fin.init xs) F) y ^ p ∂C.vol
        ≤ D1 ^ p * ∫⁻ z in C.schBall c R, C.schChain C.schP j (Fin.init xs) F z ^ p ∂C.vol :=
          hb1 p hp _ c (hxs _) _ hm
      _ ≤ D1 ^ p * (D2 ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol) :=
          mul_le_mul_right (hb2 p hp c (Fin.init xs) (fun i => hxs _) F hF) _
      _ = (D1 * D2) ^ p * ∫⁻ z in C.schBall c R, F z ^ p ∂C.vol := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_assoc]

theorem sch_pi_S (j : ℕ) (y : V) (ρ : ℝ) :
    (Measure.pi fun _ : Fin (j + 1) => C.vol) (C.schS j y ρ) =
      C.vol (Metric.closedBall (0 : V) ρ) ^ (j + 1) := by
  have : C.schS j y ρ = Set.pi univ fun _ => C.schBall y ρ := by
    ext xs
    simp only [schS, schBall, Set.mem_pi, mem_univ, true_implies, Set.mem_ofPred_eq]
    exact forall_congr' fun i => by rw [C.dist_comm]
  rw [this, Measure.pi_pi]
  simp [C.sch_vol_ball]

theorem sch_measurableSet_Sprod (j : ℕ) (r : ℝ) :
    MeasurableSet {q : (Fin (j + 1) → V) × V | q.1 ∈ C.schS j q.2 r} := by
  have : {q : (Fin (j + 1) → V) × V | q.1 ∈ C.schS j q.2 r} =
      ⋂ i, {q : (Fin (j + 1) → V) × V | C.dist (q.1 i) q.2 ≤ r} := by
    ext q
    simp [schS]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have hc : Continuous fun q : (Fin (j + 1) → V) × V => C.dist (q.1 i) q.2 :=
    C.sch_continuous_dist_comp ((continuous_apply i).comp continuous_fst) continuous_snd
  exact (isClosed_le hc continuous_const).measurableSet

theorem sch_measurable_indicator_S (j : ℕ) (r : ℝ) {f : (Fin (j + 1) → V) × V → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable fun q : (Fin (j + 1) → V) × V =>
      (C.schS j q.2 r).indicator (fun xs => f (xs, q.2)) q.1 := by
  have : (fun q : (Fin (j + 1) → V) × V =>
      (C.schS j q.2 r).indicator (fun xs => f (xs, q.2)) q.1) =
      {q : (Fin (j + 1) → V) × V | q.1 ∈ C.schS j q.2 r}.indicator f := by
    funext q
    by_cases h : q.1 ∈ C.schS j q.2 r
    · rw [indicator_of_mem h, indicator_of_mem (show q ∈ {q : (Fin (j + 1) → V) × V |
        q.1 ∈ C.schS j q.2 r} from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show q ∉ {q : (Fin (j + 1) → V) × V |
        q.1 ∈ C.schS j q.2 r} from h)]
  rw [this]
  exact hf.indicator (C.sch_measurableSet_Sprod j r)

theorem sch_T_bound {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ) :
    ∃ E : ℝ≥0∞, E ≠ ∞ ∧ ∀ p : ℝ, 1 ≤ p → ∀ F : V → ℝ≥0∞, Measurable F →
      ∫⁻ y, C.schT O j F y ^ p ∂C.vol ≤ E ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  obtain ⟨D, hD, hb⟩ := C.sch_chain_bound hO j (ρ := 2 * Real.sqrt 2) (R := 3 * Real.sqrt 2)
    (by linarith)
  obtain ⟨a, hadef⟩ : ∃ a : ℝ≥0∞, a = C.vol (Metric.closedBall (0 : V) (Real.sqrt 2)) ^ (j + 1) :=
    ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ≥0∞,
      b = C.vol (Metric.closedBall (0 : V) (5 * Real.sqrt 2)) ^ (j + 1) := ⟨_, rfl⟩
  have ha : a ≠ ∞ := hadef ▸ ENNReal.pow_ne_top (C.sch_vol_closedBall_ne_top _)
  have hb' : b ≠ ∞ := hbdef ▸ ENNReal.pow_ne_top (C.sch_vol_closedBall_ne_top _)
  refine ⟨max a 1 * max b 1 * D,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (sch_max_ne_top ha) (sch_max_ne_top hb')) hD, ?_⟩
  intro p hp F hF
  have hp0 : 0 ≤ p := by linarith
  have hmc := C.sch_measurable_chain hO j hF
  have hpt : ∀ y, C.schT O j F y ^ p ≤ a ^ (p - 1) *
      ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F y ^ p) xs
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
    intro y
    have hS := C.sch_measurableSet_S j y (Real.sqrt 2)
    have hmy : Measurable fun xs => C.schChain O j xs F y := by
      have h1 : Measurable fun xs : Fin (j + 1) → V => (xs, y) :=
        measurable_id.prodMk measurable_const
      simpa only [Function.comp_def] using hmc.comp h1
    have e1 : C.schT O j F y = ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs *
        C.schChain O j xs F y ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
      unfold schT
      refine lintegral_congr fun xs => ?_
      by_cases h : xs ∈ C.schS j y (Real.sqrt 2)
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have e2 : ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChain O j xs F y ^ p) xs ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) =
        ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs * C.schChain O j xs F y ^ p
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
      refine lintegral_congr fun xs => ?_
      by_cases h : xs ∈ C.schS j y (Real.sqrt 2)
      · rw [indicator_of_mem h, indicator_of_mem h, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    have e3 : ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator 1 xs
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = a := by
      rw [lintegral_indicator_one hS, C.sch_pi_S, hadef]
    rw [e1, e2, ← e3]
    exact sch_lintegral_holder _ ((measurable_one.indicator hS).aemeasurable) hmy.aemeasurable hp
  have hxs : ∀ xs : Fin (j + 1) → V,
      ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F y ^ p) xs
          ∂C.vol ≤
        D ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p ∂C.vol := by
    intro xs
    by_cases hne : ∃ y0, xs ∈ C.schS j y0 (Real.sqrt 2)
    · obtain ⟨y0, hy0⟩ := hne
      have hy0' : ∀ i, C.dist (xs i) y0 ≤ Real.sqrt 2 := hy0
      have hcl : ∀ i, C.dist (xs i) (xs 0) ≤ 2 * Real.sqrt 2 := by
        intro i
        have h1 := hy0' i
        have h2 := hy0' 0
        have h3 := C.dist_triangle (xs i) y0 (xs 0)
        rw [C.dist_comm y0 (xs 0)] at h3
        linarith
      have hmy := C.sch_measurable_chain_y hO j xs hF
      calc ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F y ^ p) xs
            ∂C.vol
          ≤ ∫⁻ y, (C.schBall (xs 0) (3 * Real.sqrt 2)).indicator
              (fun y => C.schChain O j xs F y ^ p) y ∂C.vol := by
            refine lintegral_mono fun y => ?_
            by_cases hy : xs ∈ C.schS j y (Real.sqrt 2)
            · have h0 : C.dist (xs 0) y ≤ Real.sqrt 2 :=
                (show ∀ i, C.dist (xs i) y ≤ Real.sqrt 2 from hy) 0
              have hyB : y ∈ C.schBall (xs 0) (3 * Real.sqrt 2) := by
                show C.dist (xs 0) y ≤ 3 * Real.sqrt 2
                linarith
              rw [indicator_of_mem hy, indicator_of_mem hyB]
            · rw [indicator_of_notMem hy]
              exact zero_le
        _ = ∫⁻ y in C.schBall (xs 0) (3 * Real.sqrt 2), C.schChain O j xs F y ^ p ∂C.vol :=
            lintegral_indicator (C.sch_measurableSet_ball _ _) _
        _ ≤ D ^ p * ∫⁻ z in C.schBall (xs 0) (3 * Real.sqrt 2), F z ^ p ∂C.vol :=
            hb p hp (xs 0) xs hcl F hF
        _ ≤ D ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p ∂C.vol := by
            refine mul_le_mul_right ?_ _
            rw [← lintegral_indicator (C.sch_measurableSet_ball _ _)]
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ C.schBall (xs 0) (3 * Real.sqrt 2)
            · have hzS : xs ∈ C.schS j z (5 * Real.sqrt 2) := by
                show ∀ i, C.dist (xs i) z ≤ 5 * Real.sqrt 2
                intro i
                have h1 := hcl i
                have h2 : C.dist (xs 0) z ≤ 3 * Real.sqrt 2 := hz
                have h3 := C.dist_triangle (xs i) (xs 0) z
                linarith
              rw [indicator_of_mem hz, indicator_of_mem hzS, Pi.one_apply, one_mul]
            · rw [indicator_of_notMem hz]
              exact zero_le
    · push Not at hne
      have h0 : ∀ y, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChain O j xs F y ^ p) xs = 0 :=
        fun y => indicator_of_notMem (hne y) _
      simp only [h0, lintegral_zero]
      exact zero_le
  have hjoint : Measurable fun q : V × (Fin (j + 1) → V) =>
      (C.schS j q.1 (Real.sqrt 2)).indicator (fun xs => C.schChain O j xs F q.1 ^ p) q.2 :=
    (C.sch_measurable_indicator_S j (Real.sqrt 2)
      (f := fun q => C.schChain O j q.1 F q.2 ^ p) (hmc.pow_const p)).comp measurable_swap
  have hK : Measurable fun q : (Fin (j + 1) → V) × V =>
      (C.schS j q.2 (5 * Real.sqrt 2)).indicator 1 q.1 * F q.2 ^ p :=
    (C.sch_measurable_indicator_S j (5 * Real.sqrt 2) (f := fun _ => (1 : ℝ≥0∞))
      measurable_const).mul ((hF.comp measurable_snd).pow_const p)
  have hbz : ∀ z, ∫⁻ xs, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs
      ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) = b := by
    intro z
    rw [lintegral_indicator_one (C.sch_measurableSet_S j z _), C.sch_pi_S, hbdef]
  calc ∫⁻ y, C.schT O j F y ^ p ∂C.vol
      ≤ ∫⁻ y, a ^ (p - 1) * ∫⁻ xs, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChain O j xs F y ^ p) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ∂C.vol := lintegral_mono hpt
    _ = a ^ (p - 1) * ∫⁻ xs, ∫⁻ y, (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChain O j xs F y ^ p) xs ∂C.vol
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) ha)]
        congr 1
        exact lintegral_lintegral_swap (f := fun y xs => (C.schS j y (Real.sqrt 2)).indicator
          (fun xs => C.schChain O j xs F y ^ p) xs) hjoint.aemeasurable
    _ ≤ a ^ (p - 1) * ∫⁻ xs, D ^ p * ∫⁻ z, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs *
          F z ^ p ∂C.vol ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) :=
        mul_le_mul_right (lintegral_mono hxs) _
    _ = a ^ (p - 1) * (D ^ p * ∫⁻ z, (∫⁻ xs, (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)) * F z ^ p ∂C.vol) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0 hD)]
        congr 2
        rw [lintegral_lintegral_swap (f := fun xs z =>
          (C.schS j z (5 * Real.sqrt 2)).indicator 1 xs * F z ^ p) hK.aemeasurable]
        refine lintegral_congr fun z => ?_
        exact lintegral_mul_const _ (measurable_one.indicator (C.sch_measurableSet_S j z _))
    _ = a ^ (p - 1) * b * D ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
        simp only [hbz]
        rw [lintegral_const_mul' _ _ hb']
        ring
    _ ≤ (max a 1 * max b 1 * D) ^ p * ∫⁻ z, F z ^ p ∂C.vol := by
        refine mul_le_mul_left ?_ _
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0]
        exact mul_le_mul_left (sch_const_rpow_le hp) _

omit [MeasurableSpace V] [BorelSpace V] in
theorem sch_wt_le (s : ℝ) {y z : V} (h : C.dist y z ≤ 3) :
    wt s y ≤ Real.exp (|s| * 3) * wt s z := by
  unfold wt
  rw [← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := C.sch_abs_norm_sub_le y z
  have h2 : |s * (‖y‖ - ‖z‖)| ≤ |s| * 3 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h1.trans h) (abs_nonneg s)
  have h3 := neg_abs_le (s * (‖y‖ - ‖z‖))
  linarith

theorem sch_T_weight {O : V → (V → ℝ≥0∞) → V → ℝ≥0∞} (hO : C.IsSchOp O) (j : ℕ) (s : ℝ)
    (F : V → ℝ≥0∞) (y : V) :
    ENNReal.ofReal (wt s y) * C.schT O j F y ≤
      ENNReal.ofReal (Real.exp (|s| * 3)) *
        C.schT O j (fun z => ENNReal.ofReal (wt s z) * F z) y := by
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hR : Real.sqrt 2 + Real.sqrt 2 ≤ 3 := by linarith
  have hyy : y ∈ C.schBall y 3 := by
    show C.dist y y ≤ 3
    rw [C.dist_self]
    norm_num
  have hG : (C.schBall y 3).indicator (fun z => ENNReal.ofReal (wt s y) * F z) ≤
      fun z => ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z) := by
    intro z
    by_cases hz : z ∈ C.schBall y 3
    · rw [indicator_of_mem hz]
      show ENNReal.ofReal (wt s y) * F z ≤
        ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z)
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (C.sch_wt_le s hz)) _
    · rw [indicator_of_notMem hz]
      exact zero_le
  unfold schT
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun xs => ?_
  by_cases hxs : xs ∈ C.schS j y (Real.sqrt 2)
  · rw [indicator_of_mem hxs, indicator_of_mem hxs]
    have hxs' : ∀ i, C.dist (xs i) y ≤ Real.sqrt 2 := hxs
    calc ENNReal.ofReal (wt s y) * C.schChain O j xs F y
        = C.schChain O j xs (fun z => ENNReal.ofReal (wt s y) * F z) y :=
          (C.sch_chain_const_mul hO j xs ENNReal.ofReal_ne_top F y).symm
      _ = C.schChain O j xs
            ((C.schBall y 3).indicator (fun z => ENNReal.ofReal (wt s y) * F z)) y :=
          C.sch_chain_local hO j xs hxs' hR
            (fun z hz => (indicator_of_mem hz (fun z => ENNReal.ofReal (wt s y) * F z)).symm) hyy
      _ ≤ C.schChain O j xs
            (fun z => ENNReal.ofReal (Real.exp (|s| * 3)) * (ENNReal.ofReal (wt s z) * F z)) y :=
          C.sch_chain_mono hO j xs hG y
      _ = ENNReal.ofReal (Real.exp (|s| * 3)) *
            C.schChain O j xs (fun z => ENNReal.ofReal (wt s z) * F z) y :=
          C.sch_chain_const_mul hO j xs ENNReal.ofReal_ne_top _ y
  · rw [indicator_of_notMem hxs, indicator_of_notMem hxs, mul_zero, mul_zero]

theorem sch_Q_chain_le (j : ℕ) (ρ : ℝ) : ∃ (E : ℝ≥0∞) (R : ℝ), E ≠ ∞ ∧
    ∀ F : V → ℝ≥0∞, Measurable F → ∀ (y : V) (xs : Fin (j + 1) → V), xs ∈ C.schS j y ρ →
      C.schChain C.schQ j xs F y ≤ E * ∫⁻ z in C.schBall y R, F z ∂C.vol := by
  obtain ⟨Ct, -, hCt⟩ := C.sch_tauW_le
  cases j with
  | zero =>
    refine ⟨ENNReal.ofReal Ct, ρ + Real.sqrt 2, ENNReal.ofReal_ne_top, fun F hF y xs hxs => ?_⟩
    have hxs' : ∀ i, C.dist (xs i) y ≤ ρ := hxs
    exact C.sch_schQ_le_ball hCt (hxs' 0) le_rfl F y
  | succ j =>
    obtain ⟨D, hD, hb⟩ := C.sch_chain_bound (Or.inl rfl) j (ρ := ρ) (R := ρ + Real.sqrt 2) le_rfl
    refine ⟨ENNReal.ofReal Ct * D, ρ + Real.sqrt 2, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD,
      fun F hF y xs hxs => ?_⟩
    have hxs' : ∀ i, C.dist (xs i) y ≤ ρ := hxs
    rw [sch_chain_succ]
    calc C.schQ (xs (Fin.last (j + 1))) (C.schChain C.schP j (Fin.init xs) F) y
        ≤ ENNReal.ofReal Ct * ∫⁻ z in C.schBall y (ρ + Real.sqrt 2),
            C.schChain C.schP j (Fin.init xs) F z ∂C.vol :=
          C.sch_schQ_le_ball hCt (hxs' _) le_rfl _ y
      _ ≤ ENNReal.ofReal Ct * (D * ∫⁻ z in C.schBall y (ρ + Real.sqrt 2), F z ∂C.vol) := by
          refine mul_le_mul_right ?_ _
          have := hb 1 le_rfl y (Fin.init xs) (fun i => hxs' _) F hF
          simpa only [ENNReal.rpow_one] using this
      _ = _ := (mul_assoc _ _ _).symm

theorem sch_T_Q_le (j : ℕ) (ρ : ℝ) : ∃ (E : ℝ≥0∞) (R : ℝ), E ≠ ∞ ∧
    ∀ F : V → ℝ≥0∞, Measurable F → ∀ y : V,
      ∫⁻ xs, (C.schS j y ρ).indicator (fun xs => C.schChain C.schQ j xs F y) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) ≤
        E * ∫⁻ z in C.schBall y R, F z ∂C.vol := by
  obtain ⟨E, R, hE, hb⟩ := C.sch_Q_chain_le j ρ
  refine ⟨C.vol (Metric.closedBall (0 : V) ρ) ^ (j + 1) * E, R,
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (C.sch_vol_closedBall_ne_top ρ)) hE,
    fun F hF y => ?_⟩
  calc ∫⁻ xs, (C.schS j y ρ).indicator (fun xs => C.schChain C.schQ j xs F y) xs
        ∂(Measure.pi fun _ : Fin (j + 1) => C.vol)
      ≤ ∫⁻ xs, (C.schS j y ρ).indicator (fun _ => E * ∫⁻ z in C.schBall y R, F z ∂C.vol) xs
          ∂(Measure.pi fun _ : Fin (j + 1) => C.vol) := by
        refine lintegral_mono fun xs => ?_
        by_cases h : xs ∈ C.schS j y ρ
        · rw [indicator_of_mem h, indicator_of_mem h]
          exact hb F hF y xs h
        · rw [indicator_of_notMem h, indicator_of_notMem h]
    _ = _ := by
        rw [lintegral_indicator_const (C.sch_measurableSet_S j y ρ), C.sch_pi_S]
        ring

theorem sch_chain_ae_lt_top {F : V → ℝ≥0∞} (hF : Measurable F)
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, F z ∂C.vol < ∞) (j : ℕ) (xs : Fin (j + 1) → V) :
    ∀ᵐ y ∂C.vol, C.schChain C.schP j xs F y < ∞ := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ∑ i, C.dist (xs i) (xs 0) := ⟨_, rfl⟩
  have hρ : ∀ i, C.dist (xs i) (xs 0) ≤ ρ := fun i => hρdef ▸
    Finset.single_le_sum (fun k _ => C.sch_dist_nonneg (xs k) (xs 0)) (Finset.mem_univ i)
  have hρ0 : 0 ≤ ρ := hρdef ▸ Finset.sum_nonneg fun i _ => C.sch_dist_nonneg _ _
  have hm := C.sch_measurable_chain_y (Or.inl rfl) j xs hF
  have hn : ∀ n : ℕ, ∀ᵐ y ∂C.vol, y ∈ C.schBall (xs 0) (ρ + Real.sqrt 2 + n) →
      C.schChain C.schP j xs F y < ∞ := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨D, hD, hb⟩ := C.sch_chain_bound (Or.inl rfl) j (ρ := ρ)
      (R := ρ + Real.sqrt 2 + n) (by linarith)
    have h1 := hb 1 le_rfl (xs 0) xs hρ F hF
    simp only [ENNReal.rpow_one] at h1
    have hfin : ∫⁻ y in C.schBall (xs 0) (ρ + Real.sqrt 2 + n), C.schChain C.schP j xs F y
        ∂C.vol ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hD (hloc _ _).ne) h1
    exact (ae_restrict_iff' (C.sch_measurableSet_ball _ _)).1 (ae_lt_top hm hfin)
  filter_upwards [ae_all_iff.2 hn] with y hy
  obtain ⟨n, hn'⟩ := exists_nat_ge (C.dist (xs 0) y)
  refine hy n ?_
  show C.dist (xs 0) y ≤ ρ + Real.sqrt 2 + n
  have := Real.sqrt_nonneg 2
  linarith

theorem sch_Q_chain_lt_top {F : V → ℝ≥0∞} (hF : Measurable F)
    (hloc : ∀ c R, ∫⁻ z in C.schBall c R, F z ∂C.vol < ∞) (j : ℕ) (xs : Fin (j + 1) → V)
    (y : V) : C.schChain C.schQ j xs F y < ∞ := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = ∑ i, C.dist (xs i) y := ⟨_, rfl⟩
  have hρ : xs ∈ C.schS j y ρ := fun i => hρdef ▸
    Finset.single_le_sum (fun k _ => C.sch_dist_nonneg (xs k) y) (Finset.mem_univ i)
  obtain ⟨E, R, hE, hb⟩ := C.sch_Q_chain_le j ρ
  exact lt_of_le_of_lt (hb F hF y xs hρ) (ENNReal.mul_lt_top hE.lt_top (hloc y R))

end Chart

end Bost.Lafforgue
