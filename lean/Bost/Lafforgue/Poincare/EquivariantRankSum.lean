module

public import Bost.Lafforgue.Poincare.EquivariantCompactDual
public import Bost.Lafforgue.Poincare.EquivariantSmoothPartition

@[expose] public section

open Set Filter Topology ContinuousLinearMap

namespace Bost.Lafforgue

variable {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

def IsRankSum (T : X →L[ℂ] Y) : Prop :=
  ∃ (N : ℕ) (a : Fin N → Y) (b : Fin N → X →L[ℂ] ℂ),
    ∀ x, T x = ∑ i,b i x • a i

theorem IsRankSum.comp {T : X →L[ℂ] Y} (hT : IsRankSum T) (A : Y →L[ℂ] Z) (B : W →L[ℂ] X) :
    IsRankSum (A.comp (T.comp B)) := by
  obtain ⟨N,a,b,h⟩ := hT
  refine ⟨N,fun i => A (a i),fun i => (b i).comp B,fun x => ?_⟩
  simp only [comp_apply,h,map_sum,map_smul]

theorem IsRankSum.of_finiteDimensional [FiniteDimensional ℂ Y] (T : X →L[ℂ] Y) : IsRankSum T := by
  let a := Module.finBasis ℂ Y
  refine ⟨Module.finrank ℂ Y,a,fun i => ((a.coord i).toContinuousLinearMap).comp T,fun x => ?_⟩
  exact (a.sum_repr (T x)).symm

theorem IsRankSum.add {T S : X →L[ℂ] Y} (hT : IsRankSum T) (hS : IsRankSum S) : IsRankSum (T+S) := by
  obtain ⟨m,a,b,ha⟩ := hT
  obtain ⟨n,c,d,hc⟩ := hS
  refine ⟨m+n,Fin.addCases a c,Fin.addCases b d,fun x => ?_⟩
  rw [add_apply,ha,hc,Fin.sum_univ_add]
  simp only [Fin.addCases_left,Fin.addCases_right]

theorem IsRankSum.sum {ι : Type*} (t : Finset ι) (f : ι → X →L[ℂ] Y) (h : ∀ i ∈ t, IsRankSum (f i)) :
    IsRankSum (∑ i ∈ t,f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0,Fin.elim0,Fin.elim0,fun x => by simp⟩
  | insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem compact_rankSum_approx {ι : Type*} {l : Filter ι} [l.NeBot] (S : X →L[ℂ] X)
    (hS : IsCompactOperator S) (P : ι → X →L[ℂ] X) {M : ℝ} (hM : ∀ᶠ i in l, ‖P i‖ ≤ M)
    (hP : ∀ x, Tendsto (fun i => P i x) l (𝓝 x))
    (hR : ∀ i ε, 0 < ε → ∃ R : X →L[ℂ] X, IsRankSum R ∧ ‖P i-R‖ < ε) :
    ∀ ε, 0 < ε → ∃ R : X →L[ℂ] X, IsRankSum R ∧ ‖S-R‖ < ε := by
  intro ε hε
  let I := ContinuousLinearMap.id ℂ X
  have hT := compact_strong_left S hS (fun i => P i-I)
    (hM.mono fun i hi => (norm_sub_le _ _).trans (add_le_add hi le_rfl))
    (fun x => by simpa only [sub_apply,I,id_apply,sub_self] using (hP x).sub_const x)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.1 hT (ε/2) (half_pos hε)).exists
  rw [dist_zero_right] at hi
  let δ := ε/(2*(‖S‖+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨R,hR',hRnorm⟩ := hR i δ hδ
  refine ⟨R.comp S,by simpa only [I,id_comp] using hR'.comp I S,?_⟩
  have he : S-R.comp S = -((P i-I).comp S)+(P i-R).comp S := by
    ext x
    simp only [neg_apply,add_apply,sub_apply,comp_apply,I,id_apply]
    abel
  rw [he]
  have hRerr : ‖(P i-R).comp S‖ ≤ ε/2 := by
    calc _ ≤ ‖P i-R‖*‖S‖ := opNorm_comp_le _ _
      _ ≤ δ*(‖S‖+1) := mul_le_mul hRnorm.le (by linarith) (norm_nonneg _) hδ.le
      _ = ε/2 := by dsimp [δ]; field_simp
  exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)

end Bost.Lafforgue
