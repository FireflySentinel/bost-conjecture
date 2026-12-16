import Bost.An.Pf.Expand

/-!
# Products of curvature two-forms: the statements for `L²` kernels

* `abs_prod_twoForm_le_layers`: (8.1) for finitely many layers `L²(μ_a)` with kernels `K_{s,a}`;
* `abs_prod_raw_le`: (8.2);
* `abs_prod_curv_le_layers`: both together, in the form of `ConnEst.curv`;
* `abs_prod_twoForm_add_le`, `abs_mul_le_wgt`: expansions by types and subsets.
-/

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace Bost.An

variable {Λ : Type*} [Fintype Λ] {α : Λ → Type*} [∀ a, MeasurableSpace (α a)]
  {μ : ∀ a, Measure (α a)} [∀ a, SFinite (μ a)]

/-- The square-integrable kernel `K_{s,a}`, replaced by zero for the irrelevant `s`. -/
theorem exists_kernels {σ : Type*} (ss : List σ) (K : σ → ∀ a, α a × α a → ℝ)
    (hK : ∀ s ∈ ss, ∀ a, MemLp (K s a) 2 ((μ a).prod (μ a))) :
    ∃ B : σ → (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] (PiLp 2 fun a => Lp ℝ 2 (μ a)) →ₗ[ℝ] ℝ,
      ∀ s ∈ ss, HSq (B s) (∑ a, ∫ z, K s a z ^ 2 ∂(μ a).prod (μ a)) ∧
        ∀ (X Y : ∀ a, α a → ℝ) (hX : ∀ a, MemLp (X a) 2 (μ a)) (hY : ∀ a, MemLp (Y a) 2 (μ a)),
          B s (layerVec X hX) (layerVec Y hY) =
            ∑ a, ∫ z, K s a z * (X a z.1 * Y a z.2) ∂(μ a).prod (μ a) := by
  classical
  refine ⟨fun s => if h : s ∈ ss then layerForm (K s) (hK s h) else 0, fun s hs => ?_⟩
  simp only [hs, dite_true]
  exact ⟨hsq_layerForm (K s) (hK s hs), fun X Y hX hY => layerForm_layerVec (K s) (hK s hs) X Y hX hY⟩

/-- (8.1) for kernels: `M_s(i,j) = ∑_a ∫∫ K_{s,a}(x,y) (X_{a,i}(x) X_{a,j}(y) - X_{a,j}(x) X_{a,i}(y))`
with `∑_a ‖X_{a,i}‖² ≤ D_i²` and `∑_a ‖K_{s,a}‖² ≤ κ_s²`. -/
theorem abs_prod_twoForm_le_layers {σ : Type*} (ss : List σ) (I : Finset ℤ)
    (hI : I.card = 2 * ss.length) (X : ∀ a, ℤ → α a → ℝ) (hX : ∀ a i, MemLp (X a i) 2 (μ a))
    (K : σ → ∀ a, α a × α a → ℝ) (hK : ∀ s ∈ ss, ∀ a, MemLp (K s a) 2 ((μ a).prod (μ a)))
    (D : ℤ → ℝ) (hD0 : ∀ i ∈ I, 0 ≤ D i) (hD : ∀ i ∈ I, ∑ a, ∫ z, X a i z ^ 2 ∂μ a ≤ D i ^ 2)
    (κ : σ → ℝ) (hκ0 : ∀ s ∈ ss, 0 ≤ κ s)
    (hκ : ∀ s ∈ ss, ∑ a, ∫ z, K s a z ^ 2 ∂(μ a).prod (μ a) ≤ κ s ^ 2) (M : σ → ℤ → ℤ → ℝ)
    (hM : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, i < j → M s i j =
      ∑ a, ∫ z, K s a z * (X a i z.1 * X a j z.2) ∂(μ a).prod (μ a) -
        ∑ a, ∫ z, K s a z * (X a j z.1 * X a i z.2) ∂(μ a).prod (μ a)) :
    |(ss.map fun s => Gr.twoForm (M s)).prod I| ≤
      (∏ i ∈ I, D i) * (ss.map fun s => √I.card * κ s).prod := by
  obtain ⟨B, hB⟩ := exists_kernels ss K hK
  have h := abs_prod_twoForm_le ss I hI (fun i => layerVec (fun a => X a i) fun a => hX a i) B
    (fun s => κ s ^ 2) (fun s _ => sq_nonneg _) (fun s hs => (hB s hs).1.mono (hκ s hs)) M
    (fun s hs i hi j hj hij => by rw [(hB s hs).2, (hB s hs).2, hM s hs i hi j hj hij])
  have e1 : (ss.map fun s => √I.card * √(κ s ^ 2)) = ss.map fun s => √I.card * κ s :=
    List.map_congr_left fun s hs => by rw [Real.sqrt_sq (hκ0 s hs)]
  rw [e1] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (List.prod_nonneg fun x hx => ?_))
  · refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ?_
    refine abs_le_of_sq_le_sq' ?_ (hD0 i hi) |>.2
    rw [norm_layerVec_sq]
    exact hD i hi
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact mul_nonneg (Real.sqrt_nonneg _) (hκ0 s hs)

variable {H : Type} [Group H]

/-- `ConnEst.curv` from kernels: `M_s` is the antisymmetrised pairing of the columns `X_{a,i}` with the
kernels `K_{s,a}`, plus a banded matrix `N_s`. -/
theorem abs_prod_curv_le_layers (L : WordLen H) {n R : ℝ} (hn : 0 < n) (hR : 1 ≤ R) (v : ℤ → ℝ)
    (b : ℤ → H) {σ : Type*} (ss : List σ) (I : Finset ℤ) (hI : I.card = 2 * ss.length)
    (X : ∀ a, ℤ → α a → ℝ) (hX : ∀ a i, MemLp (X a i) 2 (μ a))
    (K : σ → ∀ a, α a × α a → ℝ) (hK : ∀ s ∈ ss, ∀ a, MemLp (K s a) 2 ((μ a).prod (μ a)))
    {ε : ℝ} (hε : 0 ≤ ε) (hD : ∀ i ∈ I, ∑ a, ∫ z, X a i z ^ 2 ∂μ a ≤
      (ε * n ^ (3 / 4 : ℝ) * ell L b i) ^ 2)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : ∀ s ∈ ss, ∑ a, ∫ z, K s a z ^ 2 ∂(μ a).prod (μ a) ≤ κ ^ 2)
    (N : σ → ℤ → ℤ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hN : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j = -N s j i)
    (hc : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, |N s i j| ≤ C * n / R * ell L b i)
    (hm : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, N s i j ≠ 0 → n * |v i - v j| / R ≤ 2)
    (M : σ → ℤ → ℤ → ℝ) (hM : ∀ s ∈ ss, ∀ i ∈ I, ∀ j ∈ I, i < j → M s i j =
      ∑ a, ∫ z, K s a z * (X a i z.1 * X a j z.2) ∂(μ a).prod (μ a) -
        ∑ a, ∫ z, K s a z * (X a j z.1 * X a i z.2) ∂(μ a).prod (μ a) + N s i j) :
    |((ss.map fun s => Gr.twoForm (M s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      ((κ + 1) * (ε + √C * R ^ (-(1 / 4) : ℝ)) * Lk n I.card) ^ I.card * Wt L n R v b I := by
  obtain ⟨B, hB⟩ := exists_kernels ss K hK
  refine abs_prod_curv_le L hn hR v b ss I hI
    (fun i => layerVec (fun a => X a i) fun a => hX a i) hε (fun i hi => ?_) B hκ0
    (fun s hs => (hB s hs).1.mono (hκ s hs)) N hC hN hc hm M
    (fun s hs i hi j hj hij => by rw [(hB s hs).2, (hB s hs).2, hM s hs i hi j hj hij])
  have := one_le_ell L b i
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_layerVec_sq]
  exact hD i hi

end Bost.An
