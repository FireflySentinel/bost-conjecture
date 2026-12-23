module

public import Bost.Regular

@[expose] public section

noncomputable section
open Filter Topology
open scoped Classical Matrix.Norms.Operator unitInterval ENNReal
namespace Bost

variable {H S : Type*} [Group H] [Fintype S] {L : WordLen H} {a M : ℝ}
  {A : H → ℝ≥0∞}

theorem Moment.le_const (h : Moment L a M A) (ha : 0 ≤ a) (i : H) :
    A i ≤ ENNReal.ofReal M := by
  refine le_trans ?_ ((ENNReal.le_tsum i).trans h)
  exact le_mul_of_one_le_right zero_le (ENNReal.one_le_ofReal.mpr ((L.isWeight ha).one_le i))

namespace WordKer
variable (w : S → List H) (c : S → S → ℝ)

def column : WordKer H S :=
  fun l => Matrix.of fun i j => if l = w j then c i j else 0

omit [Fintype S] in
theorem column_eval {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (p : H → R) (i j : S) :
    (column w c).eval p i j = c i j • wordVal p (w j) := by
  simp [eval_apply,column,ite_smul]

omit [Group H] in
theorem column_sum (A : H → ℝ≥0∞) (i : S) :
    (column w c).rowSum A i = ∑ j, ‖c i j‖ₑ * ((w j).map A).prod := by
  rw [rowSum_eq_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [column,apply_ite enorm,ite_mul]

omit [Group H] [Fintype S] in
theorem column_sub (b : S → S → ℝ) :
    column w c - column w b = column w (fun i j => c i j - b i j) := by
  funext l; ext i j
  by_cases h : l = w j <;> simp [column,h]

theorem column_reg {f : I → S → S → ℝ} (ha : 0 ≤ a)
    (hc : ∀ i j, Continuous fun t => f t i j) :
    Regular L a M (fun t => column w (f t)) := by
  choose b hb using fun i j => isCompact_univ.exists_bound_of_continuousOn (hc i j).continuousOn
  let B := fun _ : H => ENNReal.ofReal M
  let D := fun i => ∑ j, ENNReal.ofReal (b i j) * ((w j).map B).prod
  have he (l : List H) : (l.map B).prod ≠ ⊤ := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ih
  constructor
  · refine ⟨∑ i, D i, ENNReal.sum_ne_top.mpr (fun i _ => ENNReal.sum_ne_top.mpr
      (fun j _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (he _))),?_⟩
    intro A hA t i
    rw [column_sum]
    refine le_trans ?_ (Finset.single_le_sum (f:=D) (fun _ _ => zero_le) (Finset.mem_univ i))
    refine Finset.sum_le_sum fun j _ => mul_le_mul' ?_ (list_prod_mono (hA.le_const ha) _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb i j t (Set.mem_univ _))
  · intro A hA t i
    simp_rw [column_sub,column_sum]
    have htime (j : S) : Tendsto (fun s => ‖f s i j - f t i j‖ₑ * ((w j).map A).prod)
        (𝓝 t) (𝓝 0) := by
      have ht : Tendsto (fun s => ‖f s i j - f t i j‖ₑ) (𝓝 t) (𝓝 0) := by
        rw [← tendsto_zero_iff_enorm_tendsto_zero]
        simpa using ((hc i j).tendsto t).sub (tendsto_const_nhds (x:=f t i j))
      have hn : ((w j).map A).prod ≠ ⊤ :=
        ne_top_of_le_ne_top (he _) (list_prod_mono (hA.le_const ha) _)
      simpa using ENNReal.Tendsto.mul_const ht (Or.inr hn)
    simpa using tendsto_finsetSum Finset.univ (fun j _ => htime j)

end WordKer
end Bost
