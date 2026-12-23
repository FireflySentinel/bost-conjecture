module

public import Bost.Finite.Sample
public import Bost.Finite.Near
public import Bost.LocallyCompact.CompactSampling
public import Bost.LocallyCompact.HaarPositionDistance

@[expose] public section

noncomputable section
open Set Function MeasureTheory MeasureTheory.VectorMeasure
open scoped ENNReal NNReal

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling

theorem sqrt_squaredDistance_le_dist {X : Type*} (p q : ProbabilityPosition X) :
    √(ProbabilityPosition.squaredDistance p q) ≤ dist p q := by
  classical
  let U := p.finite_support.toFinset ∪ q.finite_support.toFinset
  have hp : Function.support p ⊆ U := fun x hx => by simp [U, hx]
  have hq : Function.support q ⊆ U := fun x hx => by simp [U, hx]
  have hd : dist p q = ∑ x ∈ U, |p x-q x| := ProbabilityPosition.distance_eq_sum p q U hp hq
  rw [squaredDistance_eq_sum p q U hp hq, hd]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  have h : ∑ x ∈ U, abs (p x-q x)*abs (p x-q x) ≤
      ∑ x ∈ U, abs (p x-q x)*∑ y ∈ U, abs (p y-q y) :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun y => abs (p y-q y)) (fun _ _ => abs_nonneg _) hx)
      (abs_nonneg _)
  rw [← Finset.sum_mul] at h
  simpa only [sq, abs_mul_abs_self] using h

def CellPartition.reindex {Ω : Type*} [MeasurableSpace Ω] {E : Set Ω} {ι ι' : Type*}
    (P : CellPartition Ω E ι) (e : ι ≃ ι') : CellPartition Ω E ι' where
  C j := P.C (e.symm j)
  x j := P.x (e.symm j)
  meas _ := P.meas _
  disj _ _ hij := P.disj (e.symm.injective.ne hij)
  cover := (e.symm.iSup_comp (g := P.C)).trans P.cover
  mem _ := P.mem _

theorem dist_fst_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (a b : α × β) :
    dist a.1 b.1 ≤ dist a b := by
  rw [Prod.dist_eq]; exact le_max_left _ _

theorem dist_snd_le' {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β] (a b : α × β) :
    dist a.2 b.2 ≤ dist a b := by
  rw [Prod.dist_eq]; exact le_max_right _ _

end Bost.Finite
