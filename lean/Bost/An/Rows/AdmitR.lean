module

public import Bost.An.Rows.LocalR

@[expose] public section

noncomputable section
open MeasureTheory Function
open scoped ENNReal
namespace Bost.An.Rows.Scale
open Ops Kernel
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  [CompleteSpace A] {L : WordLen H} {a M ε : ℝ} {N : ℕ}
  (d : Scale L a M N ε) (τ : unitInterval) {p : H → A} (F : Sections H A)
  (hp : Moment L a M (fun g => ‖p g‖ₑ)) (hi : Projector p)
  {x y : History H} {l : ℤ} {I : Finset ℤ}
include hp

theorem blockR_face (m : ℕ) (hx : Inserted x y l) (ho : ∀ i ∈ I, i ≤ 0)
    (v : ℤ → ℝ) (k : H) :
    (∑ K ∈ (collapse l).lifts I, d.blockR τ p F m y k (v ∘ collapse l) K) =
      d.blockR τ p F m x k v I := by
  unfold blockR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [← (hasSum_sum (s:=(collapse l).lifts I)
    (fun K _ => (d.integralR_sum τ F hp y k K J (v ∘ collapse l)).hasSum)).tsum_eq]
  refine tsum_congr fun q => ?_
  unfold integralR
  rw [← integral_finsetSum _ (fun K _ => d.integrableR τ p F y k K J (v ∘ collapse l) q)]
  apply integral_congr_ae
  filter_upwards with u
  rw [← Finset.sum_smul,atomR_face _ hx ho J.property]

include hi

theorem stateR_faces (m : ℕ) : Faces (d.stateR τ p F m) := by
  intro x y l hx c v hv I ho
  have hs (K : Finset ℤ) (hk : K ∈ (collapse l).lifts I) :
      HasSum (fun k => p (c⁻¹*k) * d.blockR τ p F m y k (v ∘ collapse l) K)
        (d.stateR τ p F m y c (v ∘ collapse l) K) := by
    obtain ⟨D,hD⟩ := d.blockR_bound τ F hp y m (v ∘ collapse l) K
    simp only [stateR,Gr.mk_apply,ite_eq_left (collapse_old hx.old ho hk)]
    exact (hi.bounded hD c).hasSum
  rw [Gr.pull,Gr.push_apply,← (hasSum_sum hs).tsum_eq]
  simp only [stateR,Gr.mk_apply,ite_eq_left ho,← Finset.mul_sum,d.blockR_face τ F hp m hx ho v]

theorem stateR_admissible (m : ℕ) : Admissible p (d.stateR τ p F m) :=
  ⟨d.stateR_smooth τ F hp hi m,d.stateR_support τ p F m,d.stateR_corner τ F hp hi m,
    d.stateR_local τ p F m,d.stateR_faces τ F hp hi m⟩

end Bost.An.Rows.Scale
