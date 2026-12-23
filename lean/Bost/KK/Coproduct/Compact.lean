module

public import Bost.KK.Coproduct.Grading

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "AA" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

theorem finite_induction {Q : AA → Prop} (hc : IsClosed {x | Q x})
    (hf : ∀ a s, (∀ i, i ∉ (s : Finset ι) → (πHom X i).toHom a = 0) → Q a) (a : AA) :
    Q a := by
  have hd : Dense (⋃ s : Finset ι, {x : AA | ∀ i, i ∉ s → (πHom X i).toHom x = 0}) :=
    dense_iUnion_c0CoefficientStage (𝕜 := 𝕜) (A := fun i => (X i).alg.carrier)
  refine closure_minimal ?_ hc (hd a)
  intro x hx
  obtain ⟨s, hs⟩ := Set.mem_iUnion.mp hx
  exact hf x s fun i hi => hs i hi

theorem compact_of_components
    (T : AA → (H).V →L[𝕜] (H).V) (ht : Continuous T)
    (L : ∀ i, (X i).alg.carrier → ((M) i).V →L[𝕜] ((M) i).V)
    (hL : ∀ i, L i 0 = 0) (hl : ∀ i a, L i a ∈ ((M) i).compactOperators)
    (h : ∀ a i x, T a (inj M i x) = inj M i (L i ((πHom X i).toHom a) x)) (a : AA) :
    T a ∈ (H).compactOperators := by
  refine finite_induction (X := X) (Q := fun u => T u ∈ (H).compactOperators)
    ((H).isClosed_compactOperators.preimage ht) ?_ a
  intro u s hs
  apply finite_compact M (T u) (fun i => L i ((πHom X i).toHom u)) (h u) s
  · intro i hi
    rw [hs i hi, hL]
  · exact fun i => hl i _

theorem continuous_rep : Continuous (representation c) := by
  suffices LipschitzWith 1 (representation c) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact representation_bound c _

variable {K : ℝ} (hK : 0 ≤ K) (hF : ∀ i, ‖(c i).operator‖ ≤ K)

local notation "F" => op c hK hF

theorem compact_commutator (a : AA) :
    ((F).val * representation c a - representation c a * (F).val) ∈ (H).compactOperators := by
  refine compact_of_components c (fun b => (F).val * representation c b - representation c b * (F).val)
    ((continuous_const.mul (continuous_rep c)).sub ((continuous_rep c).mul continuous_const))
    (fun i b => (c i).operator.val * (c i).representation b - (c i).representation b * (c i).operator.val)
    (fun i => by simp) (fun i => (c i).compact_commutator) ?_ a
  intro b i x
  simp only [sub_apply, mul_apply_eq_comp, representation_inj,
    op_inj, map_sub]

theorem compact_square (a : AA) :
    (((F).val * (F).val - 1) * representation c a) ∈ (H).compactOperators := by
  refine compact_of_components c (fun b => ((F).val * (F).val - 1) * representation c b)
    (continuous_const.mul (continuous_rep c))
    (fun i b => ((c i).operator.val * (c i).operator.val - 1) * (c i).representation b)
    (fun i => by simp) (fun i => (c i).compact_square) ?_ a
  intro b i x
  simp only [sub_apply, mul_apply_eq_comp, representation_inj,
    op_inj, map_sub, one_apply_eq_self]

theorem compact_adjoint (a : AA) :
    (((F).val - (star F).val) * representation c a) ∈ (H).compactOperators := by
  refine compact_of_components c (fun b => ((F).val - (star F).val) * representation c b)
    (continuous_const.mul (continuous_rep c))
    (fun i b => ((c i).operator.val - (star (c i).operator).val) * (c i).representation b)
    (fun i => by simp) (fun i => (c i).compact_adjoint) ?_ a
  intro b i x
  simp only [sub_apply, mul_apply_eq_comp, representation_inj,
    op_inj, star_op_inj, map_sub]

def defect (g : G) (a : AA) : (H).V →L[𝕜] (H).V :=
  ((W).translateMap g (F).val - (F).val) * representation c a

def componentDefect (g : G) (i : ι) (b : (X i).alg.carrier) : ((M) i).V →L[𝕜] ((M) i).V :=
  ((c i).E.translateMap g (c i).operator.val - (c i).operator.val) * (c i).representation b

theorem defect_inj (g : G) (a : AA) (i : ι) (x : ((M) i).V) :
    defect c hK hF g a (inj M i x) =
      inj M i (componentDefect c g i ((πHom X i).toHom a) x) := by
  rw [defect, mul_apply_eq_comp, representation_inj, sub_apply,
    translate_inj, op_inj, ← map_sub]
  rfl

theorem compact_equivariance (g : G) (a : AA) : defect c hK hF g a ∈ (H).compactOperators :=
  compact_of_components c (defect c hK hF g) (continuous_const.mul (continuous_rep c))
    (componentDefect c g) (fun i => by simp [componentDefect])
    (fun i => (c i).compact_equivariance g) (defect_inj c hK hF g) a

end Bost.KK.Coproduct
