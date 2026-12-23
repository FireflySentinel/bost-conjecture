module

public import Bost.KK.Coproduct.Cycle
public import Bost.KK.Descent.SourceClass
public import Bost.Criterion.Haar.Pullback

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "AA" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

variable (kc : ∀ i, ‖(c i).operator‖ ≤ 1) (i : ι)

theorem eval_insert (a : (X i).alg.carrier) :
    (πHom X i).toHom ((ιHom X i).toHom a) = a :=
  lp.single_apply_self (E := fun j => (X j).alg.carrier) ⊤ i a

theorem eval_insert_ne {j : ι} (h : j ≠ i) (a : (X i).alg.carrier) :
    (πHom X j).toHom ((ιHom X i).toHom a) = 0 :=
  lp.single_apply_ne (E := fun j => (X j).alg.carrier) ⊤ i a h

omit [Countable ι] in
theorem project_inj_inner (x : (H).V) (y : ((M) i).V) :
    ((M) i).inner (proj M i x) y = (H).inner x (inj M i y) := by
  rw [← HilbertModule.inner_star, ← HilbertModule.inner_star (H), inner_inj]

omit [Countable ι] in
theorem proj_of_diagonal (S : (H).V →L[𝕜] (H).V)
    (T : ∀ j, ((M) j).V →L[𝕜] ((M) j).V)
    (h : ∀ j x, S (inj M j x) = inj M j (T j x)) (x : (H).V) :
    proj M i (S x) = T i (proj M i x) := by
  have he : (proj M i).comp S = (T i).comp (proj M i) := by
    apply ext M
    intro j y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h]
    by_cases e : i = j
    · subst j
      rw [proj_inj, proj_inj]
    · rw [proj_inj_ne M e, proj_inj_ne M e, map_zero]
  exact DFunLike.congr_fun he x

omit [Countable ι] in
theorem proj_grade (x : (H).V) : proj M i ((grade c).val x) = (c i).grading.val (proj M i x) :=
  proj_of_diagonal c i (grade c).val (fun j => (c j).grading.val) (grade_inj c) x

omit [Countable ι] in
theorem proj_operator (x : (H).V) :
    proj M i ((op c zero_le_one kc).val x) = (c i).operator.val (proj M i x) :=
  proj_of_diagonal c i (op c zero_le_one kc).val (fun j => (c j).operator.val)
    (op_inj c _ kc) x

omit [Countable ι] in
theorem proj_act (g : G) (x : (H).V) :
    proj M i ((W).act g x) = (c i).E.act g (proj M i x) :=
  proj_of_diagonal c i (actionMap (modules c) g) (actionComponents (modules c) g)
    (actionMap_inj (modules c) g) x

theorem rep_insert (a : (X i).alg.carrier) (x : (H).V) :
    representation c ((ιHom X i).toHom a) x =
      inj M i ((c i).representation a (proj M i x)) := by
  have he : representation c ((ιHom X i).toHom a) = block M i ((c i).representation a) := by
    apply ext M
    intro j y
    rw [representation_inj, block_apply]
    by_cases h : j = i
    · subst j
      rw [proj_inj, eval_insert]
    · rw [eval_insert_ne i h, proj_inj_ne M (Ne.symm h), map_zero, map_zero,
        zero_apply, map_zero, map_zero]
  rw [he, block_apply]

abbrev restrict : (X i).Cycle Y :=
  (cycle c zero_le_one kc).homPullback (ιHom X i).toHom (ιHom X i).norm_le (ιHom X i).equivariant

end Bost.KK.Coproduct
