module

public import Bost.An.Ops.Paths

@[expose] public section

noncomputable section
open scoped ContDiff
open MeasureTheory

namespace Bost.LocallyCompact

variable {X : Type*}

def FiniteJumps (b : ℤ → X) : Prop := {i | b i ≠ b (i+1)}.Finite

theorem FiniteJumps.comp {b : ℤ → X} (hb : FiniteJumps b) {Y : Type*} (f : X → Y) :
    FiniteJumps (f ∘ b) :=
  hb.subset fun _ h hb => h (congrArg f hb)

def insertLabel (k : ℤ) (c : X) (b : ℤ → X) : ℤ → X :=
  fun j => if j < k then b j else if j = k then c else b (j-1)

theorem map_insertLabel {Y : Type*} (f : X → Y) (k : ℤ) (c : X) (b : ℤ → X) :
    f ∘ insertLabel k c b = insertLabel k (f c) (f ∘ b) := by
  funext i
  simp only [Function.comp_apply,insertLabel]
  split_ifs <;> rfl

structure PathConnection (G X : Type*) [Group G] [MulAction G X] where
  a : (ℤ → ℝ) → (ℤ → X) → ℝ → ℤ → ℝ
  jump : ∀ v b s i, b i = b (i+1) → a v b s i = 0
  irrel : ∀ v v' b s i, (∀ j, b j ≠ b (j+1) → v j = v' j) → a v b s i = a v' b s i
  smooth : ∀ b, FiniteJumps b → ∀ (S : Finset ℤ) v i,
    ContDiff ℝ ∞ fun x : (S → ℝ) × ℝ => a (Function.updateFinset v S x.1) b x.2 i
  time : ∀ v b s i c, FiniteJumps b → a (fun j => v j+c) b (s+c) i = a v b s i
  left : ∀ v b s i (g : G), a v (fun j => g • b j) s i = a v b s i
  shift : ∀ v b s i (m : ℤ), a (fun j => v (j+m)) (fun j => b (j+m)) s i = a v b s (i+m)
  face_lt : ∀ v b s k c i, FiniteJumps b → i < k-1 →
    a (Bost.An.insV k v) (insertLabel k c b) s i = a v b s i
  face_eq : ∀ v b s k c, FiniteJumps b →
    a (Bost.An.insV k v) (insertLabel k c b) s (k-1) +
      a (Bost.An.insV k v) (insertLabel k c b) s k = a v b s (k-1)
  face_gt : ∀ v b s k c i, FiniteJumps b → k < i →
    a (Bost.An.insV k v) (insertLabel k c b) s i = a v b s (i-1)
  window : ∀ v b s i, FiniteJumps b → Monotone v →
    v i ∉ Set.Ioo (s-7/8) (s-1/8) → a v b s i = 0
  loc : ∀ v v' b b' s (j₀ j₁ : ℤ), FiniteJumps b → FiniteJumps b' → Monotone v → Monotone v' →
    v j₀ ≤ s-7/8 → v' j₀ ≤ s-7/8 → s-1/8 ≤ v j₁ → s-1/8 ≤ v' j₁ →
    (∀ i, j₀ < i → i < j₁ → v i = v' i) → (∀ i, j₀ < i → i ≤ j₁ → b i = b' i) →
    ∀ i, j₀ < i → i < j₁ → a v b s i = a v' b' s i

namespace PathConnection

variable {G : Type*} [Group G] [MulAction G X]

def orbit (C : PathConnection G X) (o : X) : Bost.An.Conn G where
  a v b s i := C.a v (fun j => b j • o) s i
  jump v b s i h := C.jump v _ s i (congrArg (· • o) h)
  irrel v v' b s i h := C.irrel v v' _ s i (fun j hj => h j (fun he => hj (congrArg (· • o) he)))
  smooth b hb S v i := C.smooth _ (FiniteJumps.comp (show FiniteJumps b from hb) (· • o)) S v i
  time v b s i c hb := C.time v _ s i c (FiniteJumps.comp (show FiniteJumps b from hb) (· • o))
  left v b s i g := by simpa only [mul_smul] using C.left v (fun j => b j • o) s i g
  shift v b s i m := C.shift v (fun j => b j • o) s i m
  face_lt v b s k c i hb hi := by
    change C.a _ ((· • o) ∘ insertLabel k c b) s i = _
    rw [map_insertLabel]
    exact C.face_lt v _ s k (c • o) i (FiniteJumps.comp (show FiniteJumps b from hb) (· • o)) hi
  face_eq v b s k c hb := by
    change C.a _ ((· • o) ∘ insertLabel k c b) s (k-1) + C.a _ ((· • o) ∘ insertLabel k c b) s k = _
    rw [map_insertLabel]
    exact C.face_eq v _ s k (c • o) (FiniteJumps.comp (show FiniteJumps b from hb) (· • o))
  face_gt v b s k c i hb hi := by
    change C.a _ ((· • o) ∘ insertLabel k c b) s i = _
    rw [map_insertLabel]
    exact C.face_gt v _ s k (c • o) i (FiniteJumps.comp (show FiniteJumps b from hb) (· • o)) hi
  window v b s i hb hv hi := C.window v _ s i (FiniteJumps.comp (show FiniteJumps b from hb) (· • o)) hv hi
  loc v v' b b' s j₀ j₁ hb hb' hv hv' h₀ h₀' h₁ h₁' ht hl :=
    C.loc v v' _ _ s j₀ j₁ (FiniteJumps.comp (show FiniteJumps b from hb) (· • o))
      (FiniteJumps.comp (show FiniteJumps b' from hb') (· • o)) hv hv' h₀ h₀' h₁ h₁' ht
      (fun j h₀ h₁ => congrArg (· • o) (hl j h₀ h₁))

theorem integral_segment_stokes {G₀ A : Type*} [MeasurableSpace G₀]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (C : PathConnection G X) (o : X) (μ : Measure G₀)
    (p : G₀ → Bost.An.Ops.Step G A)
    (hde : Integrable (fun g => (p g).de (C.orbit o)) μ)
    (hed : Integrable (fun g => (p g).ed (C.orbit o)) μ)
    (hy : Integrable (fun g => (p g).y (C.orbit o)) μ)
    (hf : Integrable (fun g => (p g).face) μ) :
    (∫ g, (p g).de (C.orbit o) ∂μ) + (∫ g, (p g).ed (C.orbit o) ∂μ) =
      (∫ g, (p g).y (C.orbit o) ∂μ) - (∫ g, (p g).face ∂μ) := by
  rw [← integral_add hde hed, ← integral_sub hy hf]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => (p g).stokes (C.orbit o))

end PathConnection
end Bost.LocallyCompact
