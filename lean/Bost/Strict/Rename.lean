module

public import Bost.Strict.Suspension

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc
variable [BottData 𝕜]

open ContinuousMap
open scoped Topology.Homotopy
variable {N : Type} [Fintype N] {j : ℤ} {a : ℕ}

omit [BottData 𝕜] in
theorem descend₀ (f : Coend 𝕜 G (EFin G) ι → Coend 𝕜 G (EFin G) κ)
    (h : ∀ (T : Orbit G), Nonempty (Weight T (EFin G)) →
      ∃ u : Idems 𝕜 G T.T ι → Idems 𝕜 G T.T κ,
        Continuous u ∧ (∀ p q, Equal p q → Equal (u p) (u q)) ∧
        (∀ v p, f (fromOrbit v p) = fromOrbit v (u p))) :
    Continuous f := by
  have hc : Continuous fun z : Unit × Coend 𝕜 G (EFin G) ι => f z.2 := by
    refine descend (fun _ => f) ?_
    intro T w
    obtain ⟨u,hc,he,hf⟩ := h T w
    exact ⟨fun _ => u,hc.comp continuous_snd,fun _ => he,fun _ => hf⟩
  exact hc.comp ((continuous_const (y := ())).prodMk continuous_id)

structure Rename (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (ι κ : Type)
    [DecidableEq ι] [DecidableEq κ] where
  e : Slots ι ≃ Slots κ
  base_eq : ∀ i j, base ι (Ell1 G 𝕜) i j = base κ _ (e i) (e j)

namespace Rename
variable (r : Rename 𝕜 G ι κ)

def apply (p : Idems 𝕜 G X κ) : Idems 𝕜 G X ι :=
  ⟨(p.val.1 ∘ r.e,p.val.2.submatrix r.e r.e),by
    rw [submatrix_mul_equiv,p.property.1],fun _ _ _ h => p.property.2 _ _ _ h⟩

omit [BottData 𝕜] in
theorem cont_apply : Continuous (r.apply (X := X)) :=
  by
    have h : Continuous fun p : Idems 𝕜 G X κ => p.val := continuous_subtype_val
    exact ((continuous_pi fun i => (continuous_apply (r.e i)).comp h.fst).prodMk
      (h.snd.matrix_submatrix r.e r.e)).subtype_mk _

omit [TopologicalSpace X] [BottData 𝕜] in
theorem respects {p q : Idems 𝕜 G X κ} (h : Equal p q) : Equal (r.apply p) (r.apply q) := by
  refine ⟨congrArg (fun m => m.submatrix r.e r.e) h.1,?_⟩
  rintro i ⟨j,hj⟩
  rw [r.base_eq,r.base_eq] at hj
  exact h.2 _ ⟨r.e j,hj⟩

def act (x : Coend 𝕜 G (EFin G) κ) :=
  pack ⟨r.apply (rep x).val,iso_single r.e (fun _ _ => rfl) r.base_eq (fun _ => rfl)
    (rep x).property⟩

omit [BottData 𝕜] in
theorem act_from {T : Orbit G} (v : Weight T (EFin G)) (p : Idems 𝕜 G T.T κ) :
    r.act (fromOrbit v p) = fromOrbit v (r.apply p) := by
  apply eval_injective
  rw [act,eval_pack]
  refine (reduce_eq.mpr (r.respects (rep_from v p))).trans ?_
  exact congrArg reduce (show r.apply (push v.val v.property p) = push v.val v.property (r.apply p)
    from Subtype.ext rfl)

omit [BottData 𝕜] in
theorem cont_act : Continuous r.act :=
  descend₀ _ fun _ _ => ⟨r.apply,r.cont_apply,fun _ _ => r.respects,r.act_from⟩

omit [BottData 𝕜] in
theorem act_pack (p : SingleSpace 𝕜 G κ) :
    r.act (pack p) = pack ⟨r.apply p.val,iso_single r.e (fun _ _ => rfl) r.base_eq
      (fun _ => rfl) p.property⟩ := by
  apply eval_injective
  rw [act,eval_pack,eval_pack]
  exact reduce_eq.mpr (r.respects (rep_equal p))

omit [BottData 𝕜] in
theorem act_unit : r.act unitC = unitC := by
  rw [unitC,act_pack]
  exact congrArg pack (Subtype.ext (Subtype.ext (Prod.ext rfl (Matrix.ext fun i j => (r.base_eq i j).symm))))

end Rename
end Bost.Strict
