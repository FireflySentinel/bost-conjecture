import Bost.An.Rows.Operator

/-! # Independence of the initial letter of a chart -/
noncomputable section
open scoped unitInterval
namespace Bost.An.Rows
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {m : ℕ} {g h : Fin (m+1) → H}

theorem normalized_walk (e : ∀ i : Fin m, g i.succ = h i.succ)
    {k : ℕ} (hk : 1 ≤ k) :
    (endPt g)⁻¹ * walk g k = (endPt h)⁻¹ * walk h k := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have he : (fun i : Fin m => g i.succ) = (fun i : Fin m => h i.succ) := funext e
  simp [walk,endPt,List.ofFn_succ,he,mul_assoc]

theorem target_b (e : ∀ i : Fin m, g i.succ = h i.succ) (J : ↥(choices m)) :
    (target g J).b = (target h J).b :=
  funext fun _ => normalized_walk e (le_max_left _ _)

theorem target_path (e : ∀ i : Fin m, g i.succ = h i.succ) (J : ↥(choices m))
    {n : ℕ} (w : Fin (n+1) → H) :
    (target g J).path w = (target h J).path w := by
  funext i
  rw [Chart.path,Chart.path,target_b e J]

def HeadInvariant (F : Sections H A) :=
  ∀ {m : ℕ} (g h : Fin (m+1) → H), (∀ i : Fin m, g i.succ = h i.succ) →
    ∀ (J : ↥(choices m)) (t : Fin m → ℝ), ev (target g J) t F = ev (target h J) t F

namespace Scale
variable {L : WordLen H} {a M ε : ℝ} {N : ℕ} {d : Scale L a M N ε}
  {τ : I} {p : H → A} {P : Piece} {T : ℕ → Sections H A →L[ℝ] Sections H A}

theorem Represents.head (hT : d.Represents τ p P T) (n : ℕ) (F : Sections H A) :
    HeadInvariant (T n F) := by
  intro m g h e J t
  by_cases ht : t ∈ simplex m
  swap
  · unfold ev
    split
    · rename_i hv; exact (ht hv).elim
    split
    · rename_i hv; exact (ht hv).elim
    rfl
  rw [hT.formula n (target g J) t ht,hT.formula n (target h J) t ht]
  apply tsum_congr
  intro w
  simp only [kernel,Chart.entry,target_path e J w]
  rfl

end Scale
end Bost.An.Rows
