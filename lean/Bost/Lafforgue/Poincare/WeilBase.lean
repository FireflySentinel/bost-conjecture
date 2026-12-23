module

public import Bost.Lafforgue.Poincare.Cartan

@[expose] public section

open Set Filter Topology MeasureTheory

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def TForm.JSmooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (Ω : P → TForm V) : Prop :=
  ∀ k, ContDiff ℝ (⊤ : ℕ∞) fun q : P × V => Ω q.1 k q.2

noncomputable def TForm.wedgeList : (m : ℕ) → (Fin m → V → V →L[ℝ] ℝ) → TForm V → TForm V
  | 0, _ => id
  | m + 1, αs => TForm.wedge (αs 0) ∘ TForm.wedgeList m (Fin.tail αs)

theorem TForm.wedgeList_succ' (m : ℕ) (αs : Fin (m + 1) → V → V →L[ℝ] ℝ) :
    TForm.wedgeList (m + 1) αs =
      TForm.wedgeList m (Fin.init αs) ∘ TForm.wedge (αs (Fin.last m)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show TForm.wedge (αs 0) ∘ TForm.wedgeList (m + 1) (Fin.tail αs) = _
    rw [ih]
    rfl

variable [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def chain' : (m : ℕ) → (Fin m → V) → TForm V → TForm V
  | 0, _ => id
  | m + 1, xs => C.avgHom (xs (Fin.last m)) ∘ chain' m (Fin.init xs)

theorem chain_eq (j : ℕ) (xs : Fin (j + 1) → V) : C.chain j xs = C.chain' (j + 1) xs := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show C.avgHom (xs (Fin.last (j + 1))) ∘ C.chain j (Fin.init xs) = _
    rw [ih]
    rfl

theorem wedges_eq (j : ℕ) (xs : Fin (j + 1) → V) :
    C.wedges j xs = TForm.wedgeList j (fun i => C.dtau (xs i.succ)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show C.wedges j (Fin.init xs) ∘ TForm.wedge (C.dtau (xs (Fin.last (j + 1)))) = _
    rw [ih, TForm.wedgeList_succ']
    rfl

end Chart

end Bost.Lafforgue
