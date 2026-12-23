module

public import Bost.Index.Operators
public import Bost.Index.RemaindersSimplex
public import Bost.LocallyCompact.VectorKernelScalarDensity

@[expose] public section

noncomputable section
open Set Filter MeasureTheory MeasureTheory.VectorMeasure Function
open scoped NNReal ENNReal Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.LocallyCompact.VectorKernelSampling Word

theorem simplexRaw_eq_zero {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (B : ℝ) :
    ∀ (m : ℕ) (F : (ℤ → ℝ) → Gr A), (∀ w K, Finset.Icc (1 : ℤ) m ⊆ K → F w K = 0) →
      ∀ v, simplexRaw B m F v = 0
  | 0, F, hF, v => by
    ext K
    exact hF v K (by simp)
  | m + 1, F, hF, v => by
    rw [simplexRaw]
    refine simplexRaw_eq_zero B m _ (fun w K hK => ?_) v
    have hsub : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) ⊆ insert ((m + 1 : ℕ) : ℤ) K := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rcases eq_or_lt_of_le hi.2 with h | h
      · rw [h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hK (Finset.mem_Icc.mpr ⟨hi.1, by push_cast at h; omega⟩))
    have hz : ∀ t, F (update w ((m + 1 : ℕ) : ℤ) t) (insert ((m + 1 : ℕ) : ℤ) K) = 0 :=
      fun t => hF _ _ hsub
    simp only [hz, intervalIntegral.integral_zero]

theorem simplexRaw_translate {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {B c : ℝ}
    {v v' : ℤ → ℝ} (hv : v 0 ≤ B) (hc : v' 0 = v 0 + c) (J : Finset ℤ) :
    ∀ (m : ℕ) (F F' : (ℤ → ℝ) → Gr A),
      (∀ w w', Chain m v w → Chain m v' w' → w m ≤ B →
        (∀ i : ℤ, 0 ≤ i → i ≤ m → w' i = w i + c) →
          F w (J ∪ Finset.Icc 1 (m : ℤ)) = F' w' (J ∪ Finset.Icc 1 (m : ℤ))) →
      simplexRaw B m F v J = simplexRaw (B + c) m F' v' J
  | 0, F, F', h => by
    have h0 := h v v' ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
      ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩ (by simpa using hv)
      fun i h1 h2 => by
        obtain rfl : i = 0 := by omega
        exact hc
    have he : J ∪ Finset.Icc 1 ((0 : ℕ) : ℤ) = J := Finset.union_eq_left.2 fun k hk => by
      rw [Finset.mem_Icc] at hk
      exfalso
      omega
    rw [he] at h0
    exact h0
  | m + 1, F, F', h => by
    rw [simplexRaw, simplexRaw]
    refine simplexRaw_translate hv hc J m _ _ fun w w' hw hw' hwB hww' => ?_
    have hm : w' m = w m + c := hww' m (by positivity) le_rfl
    have hins : insert ((m + 1 : ℕ) : ℤ) (J ∪ Finset.Icc 1 (m : ℤ)) =
        J ∪ Finset.Icc 1 ((m + 1 : ℕ) : ℤ) := by
      ext k
      by_cases hk : k ∈ J <;> simp [hk]
      omega
    show (∫ t in w m..B, F (update w ((m + 1 : ℕ) : ℤ) t)
        (insert ((m + 1 : ℕ) : ℤ) (J ∪ Finset.Icc 1 (m : ℤ)))) =
      ∫ t in w' m..B + c, F' (update w' ((m + 1 : ℕ) : ℤ) t)
        (insert ((m + 1 : ℕ) : ℤ) (J ∪ Finset.Icc 1 (m : ℤ)))
    rw [hm, ← intervalIntegral.integral_comp_add_right, hins]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => ?_)
    rw [uIoc_of_le hwB] at ht
    refine h _ _ (hw.update ht.1.le) (hw'.update (by rw [hm]; linarith [ht.1]))
      (by rw [update_self]; exact ht.2) fun i h1 h2 => ?_
    by_cases hi : i = ((m + 1 : ℕ) : ℤ)
    · subst hi
      rw [update_self, update_self]
    · rw [update_of_ne hi, update_of_ne hi]
      exact hww' i h1 (by push_cast at h2 hi; omega)

theorem cutoff_cut : Cutoff Kernel.cut where
  smooth := by
    unfold Kernel.cut
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  one := fun _ ht => Kernel.cut_one ht
  zero := fun _ ht => Kernel.cut_zero ht
  nonneg := fun _ => Real.smoothTransition.nonneg _
  le_one := fun _ => Real.smoothTransition.le_one _

namespace Setting

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (S : Setting G X Gh 𝒟)

def Flat : Prop := ∀ v b s i, S.C.a v b s i = 0

theorem transport_zero (b : ℤ → X) (v : ℤ → ℝ) : S.transport b 0 v = 1 := by
  simp [transport, Conn.z, Conn.logZ]

theorem coeffW_zero : S.coeffW 0 = 0 := by
  rw [coeffW, show Ser.w 0 = 0 from rfl, S.ev_zero]

theorem coeffC_zero (χ : ℝ → ℝ) : S.coeffC χ 0 = 0 := by
  funext L w
  simp [coeffC, S.coeffW_zero]

theorem T_eq_zero (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X 𝒟)
    (h : ∀ b g w K, Finset.Icc (1 : ℤ) m ⊆ K → S.integrand m a f b g w K = 0) :
    S.T m B a f = 0 := by
  funext b v
  have hs : ∀ g, simplex (v 0 + B) m (S.integrand m a f b g) v = 0 := fun g => by
    ext I
    simp [simplex, simplexRaw_eq_zero _ m _ (h b g) v]
  simp only [T, hs]
  ext I
  simp [Increments.vint]

theorem T_zero_coeff (m : ℕ) (B : ℝ) (f : Form X 𝒟) : S.T m B 0 f = 0 :=
  S.T_eq_zero m B 0 f fun b g w K _ => by simp [integrand]

structure Window (f : Form X 𝒟) : Prop where
  shift : ∀ (m : ℕ) (b b' : ℤ → X) (g : Fin (m + 1) → Gh) (v v' w w' : ℤ → ℝ) (c : ℝ),
    Chain m v w → Chain m v' w' → 2 ≤ w m - w 0 → (∀ i : ℤ, 0 ≤ i → i ≤ m → w' i = w i + c) →
      pull (Reidx.shift m) (f (S.col b g)) w = pull (Reidx.shift m) (f (S.col b' g)) w'
  support : ∀ (m : ℕ) (b : ℤ → X) (g : Fin (m + 1) → Gh) (v w : ℤ → ℝ) (K : Finset ℤ),
    Chain m v w → 2 ≤ w m - w 0 → (¬K ⊆ Finset.Icc 1 (m : ℤ) ∨ K = Finset.Icc 1 (m : ℤ)) →
      pull (Reidx.shift m) (f (S.col b g)) w K = 0

namespace Flat

variable {S}

theorem theta (hS : S.Flat) (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) : S.C.theta v b s = 0 := by
  simp [Conn.theta, hS v b s]

theorem endpoint (hS : S.Flat) (b : ℤ → G) (v : ℤ → ℝ) (l i : ℤ) : S.C.endpoint b v l i = 0 := by
  simp [Conn.endpoint, hS v b, hS.theta]

theorem form (hS : S.Flat) (b : ℤ → G) (l : ℤ) (v : ℤ → ℝ) : S.C.form b l v = 0 := by
  have h : S.C.endpoint b v l = fun _ => 0 := funext fun i => hS.endpoint b v l i
  rw [Conn.form, h, oneForm_zero]

theorem omega (hS : S.Flat) (b : ℤ → G) (l : ℤ) (v : ℤ → ℝ) : S.C.omega b l v = 0 := by
  have h : S.C.form b l = fun _ => 0 := funext fun v => hS.form b l v
  rw [Conn.omega, h, d_const]

theorem beta (hS : S.Flat) (v : ℤ → ℝ) (b : ℤ → G) (s : ℝ) (j : ℤ) : S.C.beta v b s j = 0 := by
  simp [Conn.beta, Conn.M, Conn.pd, hS _ b s]

theorem y (hS : S.Flat) (b : ℤ → G) (l r : ℤ) (v : ℤ → ℝ) : S.C.y b l r v = 0 := by
  simp [Conn.y, hS.beta]

theorem z (hS : S.Flat) (b : ℤ → G) (l r : ℤ) (v : ℤ → ℝ) : S.C.z b l r v = 1 := by
  simp [Conn.z, Conn.logZ, hS.theta]

theorem transport (hS : S.Flat) (b : ℤ → X) (m : ℕ) (v : ℤ → ℝ) : S.transport b m v = 1 :=
  hS.z _ _ _ _

theorem liftForm (hS : S.Flat) (b : ℤ → G) (l : ℤ) (v : ℤ → ℝ) : S.C.liftForm 𝒟 b l v = 0 := by
  rw [Conn.liftForm, hS.form, _root_.map_zero]

end Flat

end Setting

end Bost.Index
