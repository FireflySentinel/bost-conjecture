module

public import Bost.Graph.Reduction
public import Bost.IdemFix

@[expose] public section

noncomputable section
open scoped Classical unitInterval Matrix.Norms.Operator
open Matrix

namespace Bost.Graph.Bott

open Bost.TopK Bost.Spec

abbrev cdim : ℕ := BottData.c ℂ

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R] {ι : Type*} [Fintype ι] [DecidableEq ι]

def blockEquiv (ι : Type*) : Fin 2 × (ι × Fin cdim) ≃ ι × BI ℂ where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun y := (y.2.1, (y.1, y.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def flat : Matrix (Fin 2) (Fin 2) (Matrix (ι × Fin cdim) (ι × Fin cdim) R) ≃+*
    Matrix (ι × BI ℂ) (ι × BI ℂ) R :=
  (compRingEquiv (Fin 2) (ι × Fin cdim) R).trans (reindexRingEquiv R (blockEquiv ι))

def diagR (D : ι → ℝ) : Matrix ι ι R := diagonal fun i => algebraMap ℂ R (D i)

def bottU (v : Matrix ι ι R) (D : ι → ℝ) (y : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Matrix (ι × Fin cdim) (ι × Fin cdim) R :=
  1 + skron (diagR D * v) (y - 1)

def clutchE (v : Matrix ι ι R) (D : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Matrix (ι × BI ℂ) (ι × BI ℂ) R :=
  flat (clutch (bottU v D Y) (bottU v D Y'))

def baseE : Matrix (ι × BI ℂ) (ι × BI ℂ) R := skron 1 (bottE0 ℂ)

def step (v : Matrix ι ι R) (D H : ι → ℝ) (Y Y' : Matrix (Fin cdim) (Fin cdim) ℂ) :
    Matrix (ι × BI ℂ) (ι × BI ℂ) R :=
  baseE + diagR (fun κ : ι × BI ℂ => H κ.1) * (clutchE v D Y Y' - baseE) *
    diagR (fun κ : ι × BI ℂ => H κ.1)

def IsScalarMatrix {κ : Type*} (M : Matrix κ κ R) : Prop :=
  ∀ i j, ∃ c : ℂ, M i j = algebraMap ℂ R c

def IsoScalar {κ : Type*} (o : κ → ι) (i : ι) (M : Matrix κ κ R) : Prop :=
  ∀ κ₁ κ₂, (o κ₁ = i ∨ o κ₂ = i) → ∃ c : ℂ, M κ₁ κ₂ = algebraMap ℂ R c ∧ (o κ₁ ≠ o κ₂ → c = 0)

end Generic

@[reducible] def Idx (ι : Type) : ℕ → Type
  | 0 => ι
  | k + 1 => Idx ι k × BI ℂ

instance instFintypeIdx {ι : Type} [Fintype ι] : (k : ℕ) → Fintype (Idx ι k)
  | 0 => ‹Fintype ι›
  | k + 1 => @instFintypeProd _ _ (instFintypeIdx k) _

instance instDecidableEqIdx {ι : Type} [DecidableEq ι] : (k : ℕ) → DecidableEq (Idx ι k)
  | 0 => ‹DecidableEq ι›
  | k + 1 => @instDecidableEqProd _ _ (instDecidableEqIdx k) _

def orig {ι : Type} : (k : ℕ) → Idx ι k → ι
  | 0, i => i
  | k + 1, κ => orig k κ.1

def Psi (s : ℝ) : ℝ := ramp (5 / 2 - 2 * |s|)

def bottParam (ρ : ℝ) {k : ℕ} (x : axis ℂ 0 (k + 1) → I) : BR ℂ := coord ℂ (pairRight ρ x)

def tCoord : (k : ℕ) → Fin k → axis ℂ 0 k
  | 0, i => i.elim0
  | k + 1, i => Fin.lastCases (Sum.inr (Sum.inr ()) : axis ℂ 0 k ⊕ B ℂ)
      (fun j => (Sum.inl (tCoord k j) : axis ℂ 0 k ⊕ B ℂ)) i

def tParam (ρ : ℝ) (k : ℕ) (x : axis ℂ 0 k → I) (j : Fin k) : ℝ :=
  2 * ((2 * (x (tCoord k j) : ℝ) - 1) * ρ)

section Tower

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {ι : Type} [Fintype ι] [DecidableEq ι]

def tower (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ) :
    (k : ℕ) → (axis ℂ 0 k → I) → Matrix (Idx ι k) (Idx ι k) R
  | 0, _ => a
  | k + 1, x => step (tower ρ a sh k (pairLeft x))
      (fun κ => ramp (sh k (orig k κ) - (bottParam ρ x).2))
      (fun κ => Psi ((bottParam ρ x).2 - sh k (orig k κ)))
      (BottData.Y (bottParam ρ x).1) (BottData.Y' (bottParam ρ x).1)

def TowerLocal (ρ : ℝ) (a : Matrix ι ι R) (sh : ℕ → ι → ℝ) :
    (k : ℕ) → (axis ℂ 0 k → I) → Prop
  | 0, _ => True
  | k + 1, x => TowerLocal ρ a sh k (pairLeft x) ∧
      ∀ κ μ, tower ρ a sh k (pairLeft x) κ μ ≠ 0 → |sh k (orig k κ) - sh k (orig k μ)| < 1 / 2

def iterC (ρ : ℝ) (e : Idempotent R ι) : (k : ℕ) → C(axis ℂ 0 k → I, Idempotent R (Idx ι k))
  | 0 => ContinuousMap.const _ e
  | k + 1 => ⟨fun x => pairProduct (pairRight ρ x) (iterC ρ e k (pairLeft x)),
      continuous_pairProduct (continuous_pairRight ρ)
        ((iterC ρ e k).continuous.comp continuous_pairLeft)⟩

end Tower

end Bost.Graph.Bott
