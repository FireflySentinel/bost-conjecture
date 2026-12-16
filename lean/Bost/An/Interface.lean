import Bost.An.Grass
import Bost.An.Channel

/-!
# Connections on the space of step paths

A path is a pair `v : ℤ → ℝ` (positions of the cuts), `b : ℤ → H` (letters); the letter `b i` occupies
`[v (i-1), v i]`.  A connection assigns to a time `s` the coefficient `a v b s i` of `dv_i`.
-/

open scoped BigOperators ContDiff
open MeasureTheory

noncomputable section

namespace Bost.An

variable {H : Type} [Group H]

/-- Finitely many jumps. -/
def Tame (b : ℤ → H) : Prop := {i | b i ≠ b (i + 1)}.Finite

/-- Insertion of the letter `c` with zero length at the index `k`. -/
def insB (k : ℤ) (c : H) (b : ℤ → H) : ℤ → H := fun j => if j < k then b j else if j = k then c else b (j - 1)
/-- The corresponding positions of the cuts. -/
def insV (k : ℤ) (v : ℤ → ℝ) : ℤ → ℝ := fun j => if j < k then v j else v (j - 1)

/-- A smooth connection supported on the jumps in a sliding window. -/
structure Conn (H : Type) [Group H] where
  a : (ℤ → ℝ) → (ℤ → H) → ℝ → ℤ → ℝ
  jump : ∀ v b s i, b i = b (i + 1) → a v b s i = 0
  /-- only the positions of the cuts at which the letter changes matter -/
  irrel : ∀ v v' b s i, (∀ j, b j ≠ b (j + 1) → v j = v' j) → a v b s i = a v' b s i
  smooth : ∀ b, Tame b → ∀ (S : Finset ℤ) v i,
    ContDiff ℝ ∞ fun x : (S → ℝ) × ℝ => a (Function.updateFinset v S x.1) b x.2 i
  time : ∀ v b s i c, Tame b → a (fun j => v j + c) b (s + c) i = a v b s i
  left : ∀ v b s i g, a v (fun j => g * b j) s i = a v b s i
  shift : ∀ v b s i (m : ℤ), a (fun j => v (j + m)) (fun j => b (j + m)) s i = a v b s (i + m)
  face_lt : ∀ v b s k c i, Tame b → i < k - 1 → a (insV k v) (insB k c b) s i = a v b s i
  face_eq : ∀ v b s k c, Tame b →
    a (insV k v) (insB k c b) s (k - 1) + a (insV k v) (insB k c b) s k = a v b s (k - 1)
  face_gt : ∀ v b s k c i, Tame b → k < i → a (insV k v) (insB k c b) s i = a v b s (i - 1)
  window : ∀ v b s i, Tame b → Monotone v → v i ∉ Set.Ioo (s - 7 / 8) (s - 1 / 8) → a v b s i = 0
  loc : ∀ v v' b b' s (j₀ j₁ : ℤ), Tame b → Tame b' → Monotone v → Monotone v' →
    v j₀ ≤ s - 7 / 8 → v' j₀ ≤ s - 7 / 8 → s - 1 / 8 ≤ v j₁ → s - 1 / 8 ≤ v' j₁ →
    (∀ i, j₀ < i → i < j₁ → v i = v' i) → (∀ i, j₀ < i → i ≤ j₁ → b i = b' i) →
    ∀ i, j₀ < i → i < j₁ → a v b s i = a v' b' s i

namespace Conn

/-- On a fixed finite set of potential jumps, the coefficient functions form a finite family. -/
def FinitePatterns (C : Conn H) : Prop :=
  ∀ {α : Type} (b : α → ℤ → H) (s : Finset ℤ), (∀ x i, b x i ≠ b x (i+1) → i ∈ s) →
    ∀ i, Pattern fun x (z : (ℤ → ℝ) × ℝ) => C.a z.1 (b x) z.2 i

variable (A : Conn H)

/-- The partial derivative in `v_i`. -/
def pd (f : (ℤ → ℝ) → ℝ) (i : ℤ) (v : ℤ → ℝ) : ℝ :=
  deriv (fun t => f (Function.update v i t)) (v i)

/-- `M_{ij} = ∂_i a_j - ∂_j a_i` at fixed `s`. -/
def M (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i j : ℤ) : ℝ :=
  pd (fun v => A.a v b s j) i v - pd (fun v => A.a v b s i) j v

/-- `β_j = - ∑_i M_{ij}`. -/
def beta (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (j : ℤ) : ℝ := -∑ᶠ i, A.M v b s i j

/-- `θ = - ∑_i a_i`, the value of the connection on the velocity of the window. -/
def theta (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) : ℝ := -∑ᶠ i, A.a v b s i

end Conn

/-- The length factor `1 + d(b_i, b_{i+1})`. -/
def ell (L : WordLen H) (b : ℤ → H) (i : ℤ) : ℝ := 1 + L.len ((b i)⁻¹ * b (i + 1))

/-- The cut-off `ϑ`: one on `[0,2]`, zero on `[4,∞)`. -/
def vth (x : ℝ) : ℝ := max 0 (min 1 (2 - x / 2))

/-- `N_i(I) = ∑_{j∈I} ϑ(n|v_i - v_j|/R)`. -/
def nbr (n R : ℝ) (v : ℤ → ℝ) (I : Finset ℤ) (i : ℤ) : ℝ := ∑ j ∈ I, vth (n * |v i - v j| / R)

/-- `W(I) = ∏_{i∈I} ℓ_i (1 + N_i(I)/R)^{1/4}`. -/
def Wt (L : WordLen H) (n R : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (I : Finset ℤ) : ℝ :=
  ∏ i ∈ I, (ell L b i * (1 + nbr n R v I i / R) ^ (1 / 4 : ℝ))

/-- `L_k = n^{3/4} k^{1/4} (1 + k/n)^{1/4}`. -/
def Lk (n : ℝ) (k : ℕ) : ℝ := n ^ (3 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) * (1 + k / n) ^ (1 / 4 : ℝ)

/-- The connection at scale `n`, together with its terminal centre field and all the estimates
that are used: `γ` is the loss exponent, `ζ` the (arbitrarily small) curvature constant, `R` the initial
radius, `N` the bound on the number of centres, `C`, `e` constants independent of `n`. -/
structure ConnEst (L : WordLen H) (γ ζ R : ℝ) (N : ℕ) (C : ℝ) (e n : ℕ) extends Conn H where
  patterns : toConn.FinitePatterns
  /-- the concentration `q` of the terminal average at the centre of the window ending at `s` -/
  q : (ℤ → ℝ) → (ℤ → H) → ℝ → ℝ
  /-- the terminal centre vector -/
  Yc : (ℤ → ℝ) → (ℤ → H) → ℝ → H → ℝ
  Yc_nonneg : ∀ v b s h, Tame b → Monotone v → 0 ≤ Yc v b s h
  Yc_card : ∀ v b s, Tame b → Monotone v → (Function.support (Yc v b s)).Finite ∧
    (Function.support (Yc v b s)).ncard ≤ N
  Yc_prob : ∀ v b s, Tame b → Monotone v → 0.70 < q v b s → ∑ᶠ h, Yc v b s h = 1
  q_time : ∀ v b s c, Tame b → q (fun j => v j + c) b (s + c) = q v b s
  Yc_time : ∀ v b s c, Tame b → Yc (fun j => v j + c) b (s + c) = Yc v b s
  q_left : ∀ v b s g, q v (fun j => g * b j) s = q v b s
  Yc_left : ∀ v b s g h, Yc v (fun j => g * b j) s (g * h) = Yc v b s h
  q_shift : ∀ v b s (m : ℤ), q (fun j => v (j + m)) (fun j => b (j + m)) s = q v b s
  Yc_shift : ∀ v b s (m : ℤ), Yc (fun j => v (j + m)) (fun j => b (j + m)) s = Yc v b s
  q_cont : ∀ b, Tame b → ∀ (S : Finset ℤ) v s, Continuous fun x : S → ℝ => q (Function.updateFinset v S x) b s
  Yc_cont : ∀ b, Tame b → ∀ (S : Finset ℤ) v s h,
    Continuous fun x : S → ℝ => Yc (Function.updateFinset v S x) b s h
  q_loc : ∀ v v' b b' s (j₀ j₁ : ℤ), Tame b → Tame b' → Monotone v → Monotone v' →
    v j₀ ≤ s - 7 / 8 → v' j₀ ≤ s - 7 / 8 → s - 1 / 8 ≤ v j₁ → s - 1 / 8 ≤ v' j₁ →
    (∀ i, j₀ < i → i < j₁ → v i = v' i) → (∀ i, j₀ < i → i ≤ j₁ → b i = b' i) →
    q v b s = q v' b' s ∧ Yc v b s = Yc v' b' s
  /-- Upper bound for the logarithm of parallel transport -/
  transport : ∀ v b s₀ s₁, Tame b → Monotone v → s₀ ≤ s₁ → s₁ ≤ s₀ + 9 →
    ∫ s in s₀..s₁, toConn.theta v b s ≤ γ * n / 10
  /-- Loss when one end is not concentrated -/
  transport_bad : ∀ v b s₀ s₁, Tame b → Monotone v → s₀ + 2 ≤ s₁ → s₁ ≤ s₀ + 9 →
    min (q v b s₀) (q v b s₁) ≤ 0.72 → ∫ s in s₀..s₁, toConn.theta v b s ≤ -(999 * γ * n)
  /-- Loss when the centres move -/
  transport_move : ∀ v b s₀ s₁, Tame b → Monotone v → s₀ + 2 ≤ s₁ → s₁ ≤ s₀ + 9 →
    ∫ s in s₀..s₁, toConn.theta v b s ≤
      γ * n / 10 - 1 / 9 * (n : ℝ) ^ (9 / 8 : ℝ) * ∑ᶠ h, (Yc v b s₀ h - Yc v b s₁ h) ^ 2
  /-- Bound on the contraction of the curvature -/
  beta_le : ∀ v b s i, Tame b → Monotone v → |toConn.beta v b s i| ≤ C * (n : ℝ) ^ (9 / 8 : ℝ)
  /-- crude bounds for the coefficients and their first derivatives -/
  a_le : ∀ v b s i, Tame b → Monotone v → |a v b s i| ≤ C * (n : ℝ) ^ e
  pd_M_le : ∀ v b s i j k, Tame b → Monotone v →
    |Conn.pd (fun v => toConn.M v b s i j) k v| ≤ C * (n : ℝ) ^ e
  pd_beta_le : ∀ v b s i k, Tame b → Monotone v →
    |Conn.pd (fun v => toConn.beta v b s i) k v| ≤ C * (n : ℝ) ^ e
  ds_M_le : ∀ v b s i j, Tame b → Monotone v →
    |deriv (fun s => toConn.M v b s i j) s| ≤ C * (n : ℝ) ^ e
  ds_beta_le : ∀ v b s i, Tame b → Monotone v →
    |deriv (fun s => toConn.beta v b s i) s| ≤ C * (n : ℝ) ^ e
  /-- Products of curvatures at different times -/
  curv : ∀ v b (s₀ : ℝ) (ss : List ℝ) (I : Finset ℤ), Tame b → Monotone v →
    (∀ s ∈ ss, s ∈ Set.Icc s₀ (s₀ + 9)) → I.card = 2 * ss.length →
    |((ss.map fun s => Gr.twoForm (toConn.M v b s)).foldr (· * ·) 1 : Gr ℝ) I| ≤
      (ζ * Lk n I.card) ^ I.card * Wt L n R v b I

/-- Existence of the connection: `γ` is absolute; `ζ` is arbitrary; the remaining constants depend on
`ζ`; `n` is any sufficiently large integer. -/
def ConnExists (L : WordLen H) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ ζ : ℝ, 0 < ζ → ∃ (R : ℝ) (N : ℕ) (C : ℝ) (e : ℕ), 1 ≤ R ∧
    ∀ᶠ n : ℕ in Filter.atTop, Nonempty (ConnEst L γ ζ R N C e n)

end Bost.An
