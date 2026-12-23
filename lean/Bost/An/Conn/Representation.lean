module

public import Bost.An.Conn.KernelNorm

@[expose] public section

open MeasureTheory Set
noncomputable section
namespace Bost.An.Cn
universe uSheet
structure Rep (W : Set ℝ) (D : ℤ → ℝ) (B : ℝ) (M : ℝ → ℤ → ℤ → ℝ) where
  α : Type uSheet
  [meas : MeasurableSpace α]
  μ : Measure α
  [sf : SFinite μ]
  X : ℤ → α → ℝ
  K : ℝ → α × α → ℝ
  col : ∀ i, MemLp (X i) 2 μ ∧ ∫ z, X i z ^ 2 ∂μ ≤ D i
  ker : ∀ s ∈ W, MemLp (K s) 2 (μ.prod μ) ∧ ∫ z, K s z ^ 2 ∂μ.prod μ ≤ B
  eq : ∀ s ∈ W, ∀ i j, M s i j =
    (∫ z, K s z * (X i z.1 * X j z.2) ∂μ.prod μ) -
      ∫ z, K s z * (X j z.1 * X i z.2) ∂μ.prod μ

namespace Fisher
variable {H : Type*} [Group H] {L : WordLen H} {r r' ε a B : ℝ}
  (A : SpatialChannel L r r' ε a B) (T : Finset A.Lab) {b : ℤ → H} {v : ℤ → ℝ}
  {E : ℝ → ℝ} {d : ℝ}

theorem cancel {u : ℝ} (hp : IsProb (avg E v b u)) (i : ℤ) (o : T) (c : ℝ) :
    √(A.Y (avg E v b u) o) * col A T E b v c i (o,u) =
      c * dY A.toSmoothField E v b i u o := by
  by_cases h : A.Y (avg E v b u) o = 0
  · simp [h,dY,jmp,A.deriv_zero _ hp (b i) (b (i+1)) o h]
  · exact mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (A.nonneg _ hp o) (Ne.symm h)))

variable [MeasurableSpace A.Lab] [MeasurableSingletonClass A.Lab]

theorem pairing (hp : ∀ u, IsProb (avg E v b u))
    (ht : ∀ o ∉ T, ∀ i u, dY A.toSmoothField E v b i u o = 0) (c w s : ℝ)
    (hx : ∀ i, MemLp (col A T E b v c i) 2 (Sheet.vol T))
    (hk : MemLp (ker A T E b v d w s) 2 ((Sheet.vol T).prod (Sheet.vol T))) (i j : ℤ) :
    (∫ z, ker A T E b v d w s z *
      (col A T E b v c i z.1 * col A T E b v c j z.2) ∂(Sheet.vol T).prod (Sheet.vol T)) =
      w * c^2 * layM A.toSmoothField A.K E d v b s i j := by
  have hi : Integrable (fun z => ker A T E b v d w s z * (col A T E b v c i z.1 * col A T E b v c j z.2)) ((Sheet.vol T).prod (Sheet.vol T)) := hk.integrable_mul (memLp_tensor (hx i) (hx j))
  rw [Sheet.vol_prod] at hi ⊢
  rw [Sheet.integral Sheet.em hi,← integral_add_left_eq_self _ (s,s),layM,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Fintype.sum_prod_type,pair_fin A.K _ _ T (fun o ho => ht o ho i _) (fun o ho => ht o ho j _)]
  simp only [← Finset.sum_attach T,Finset.attach_eq_univ,Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun q _ => ?_
  let y := (s,s) + x
  change ker A T E b v d w s ((o,y.1),(q,y.2)) *
    (col A T E b v c i (o,y.1) * col A T E b v c j (q,y.2)) = _
  unfold ker
  dsimp only
  rw [show (y.1,y.2) - (s,s) = x from add_sub_cancel_left _ _]
  have h₁ := cancel A T (hp y.1) i o c
  have h₂ := cancel A T (hp y.2) j q c
  change _ = w*c^2 * (kernel d x * (A.K o q * dY A.toSmoothField E v b i y.1 o *
    dY A.toSmoothField E v b j y.2 q))
  linear_combination
    w * kernel d x * A.K o q * √(A.Y (avg E v b y.2) q) * col A T E b v c j (q,y.2) * h₁ +
    w * kernel d x * A.K o q * c * dY A.toSmoothField E v b i y.1 o * h₂

end Fisher
end Bost.An.Cn
