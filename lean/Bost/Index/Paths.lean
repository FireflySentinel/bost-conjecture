module

public import Bost.An.Ops.Absolute
public import Bost.Index.Kernel

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.VectorMeasure Function
open scoped NNReal ENNReal

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.LocallyCompact.VectorKernelSampling

def mergeAt {Gh : Type*} [Mul Gh] {n : ℕ} (i : Fin (n + 1)) (g : Fin (n + 2) → Gh) :
    Fin (n + 1) → Gh :=
  fun j => if (j : ℕ) < i then g j.castSucc
    else if (j : ℕ) = i then g j.castSucc * g j.succ else g j.succ

def joint {Gh : Type*} {n n' : ℕ} (E : Set (Fin n → Gh)) (E' : Set (Fin n' → Gh)) :
    Set (Fin (n + n') → Gh) :=
  {g | (fun i => g (Fin.castAdd n' i)) ∈ E ∧ (fun j => g (Fin.natAdd n j)) ∈ E'}

structure Increments (G Gh 𝒟 : Type*) [Group G] [Monoid Gh] [MeasurableSpace Gh]
    [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] where
  bar : Gh →* G
  P : (n : ℕ) → VectorMeasure (Fin n → Gh) 𝒟
  finite : ∀ n, IsFiniteMeasure (P n).variation
  prod : ∀ n n' (E : Set (Fin n → Gh)) (E' : Set (Fin n' → Gh)), MeasurableSet E →
    MeasurableSet E' → P (n + n') (joint E E') = P n E * P n' E'
  merge : ∀ n (i : Fin (n + 1)) (E : Set (Fin (n + 1) → Gh)), MeasurableSet E →
    P (n + 2) (mergeAt i ⁻¹' E) = P (n + 1) E

namespace Increments

variable {G Gh 𝒟 : Type*} [Group G] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] (W : Increments G Gh 𝒟)

instance (n : ℕ) : IsFiniteMeasure (W.P n).variation := W.finite n

def pre {n : ℕ} (g : Fin n → Gh) (i : ℕ) : G := ((List.ofFn fun j => W.bar (g j)).take i).prod

def total {n : ℕ} (g : Fin n → Gh) : G := W.pre g n

def vint {n : ℕ} (F : (Fin n → Gh) → Gr 𝒟) : Gr 𝒟 := ⟨fun I => ∫ᵛ g, F g I ∂[rowMul; W.P n]⟩

end Increments

section Paths

variable {G X : Type*} [Group G] [MulAction G X]

def extLabels (b : ℤ → X) (m : ℕ) (β : ℤ → X) : ℤ → X :=
  fun i => if i ≤ 0 then b i else β (min i m)

def simplexRaw {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (B : ℝ) :
    ℕ → ((ℤ → ℝ) → Gr A) → (ℤ → ℝ) → Gr A
  | 0, F => F
  | m + 1, F => simplexRaw B m fun w =>
      ⟨fun J => ∫ t in w m..B, F (update w (m + 1 : ℕ) t) (insert ((m + 1 : ℕ) : ℤ) J)⟩

def simplex {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (B : ℝ) (m : ℕ)
    (F : (ℤ → ℝ) → Gr A) (v : ℤ → ℝ) : Gr A :=
  ⟨fun I => (-1 : ℤ) ^ (m * I.card) • simplexRaw B m F v I⟩

end Paths

section Operators

variable {G : Type*} [Group G] {X Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]

structure Setting (G : Type*) [Group G] (X Gh 𝒟 : Type*) [MulAction G X] [Monoid Gh]
    [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟] where
  W : Increments G Gh 𝒟
  C : Conn G
  o : X
  σ : X → G
  hσ : ∀ x, σ x • o = x

namespace Setting

variable (S : Setting G X Gh 𝒟)

abbrev Form (X A : Type*) := (ℤ → X) → (ℤ → ℝ) → Gr A

def appended {m : ℕ} (g : Fin (m + 1) → Gh) (i : ℤ) : X := S.W.pre g i.toNat • S.o

def ext (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) : ℤ → X := extLabels b m (S.appended g)

def col (b : ℤ → X) {m : ℕ} (g : Fin (m + 1) → Gh) : ℤ → X :=
  fun i => (S.W.total g)⁻¹ • S.ext b g (i + m)

def lift (b : ℤ → X) : ℤ → G := S.σ ∘ b

def transport (b : ℤ → X) (m : ℕ) (v : ℤ → ℝ) : ℝ := S.C.z (S.lift b) 0 m v

def integrand (m : ℕ) (a : Form X ℝ) (f : Form X 𝒟) (b : ℤ → X) (g : Fin (m + 1) → Gh)
    (w : ℤ → ℝ) : Gr 𝒟 :=
  mapHom (algebraMap ℝ 𝒟) (S.transport (S.ext b g) m w • a (S.ext b g) w) *
    pull (Reidx.shift m) (f (S.col b g)) w

def T (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X 𝒟) : Form X 𝒟 :=
  fun b v => S.W.vint fun g => simplex (v 0 + B) m (S.integrand m a f b g) v

def P (f : Form X 𝒟) : Form X 𝒟 := S.T 0 0 1 f

def D (f : Form X 𝒟) : Form X 𝒟 :=
  S.P fun b => Ops.cov (S.C.liftForm 𝒟 (S.lift (fun i => b (min i 0))) 0) (f b)

end Setting

end Operators

end Bost.Index
