module

public import Bost.Strict.Point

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

def spin (v : Euclid (B 𝕜)) (p : Idems 𝕜 G X ι) : Idems 𝕜 G X (Next 𝕜 ι) :=
  ⟨(fun i => p.val.1 (rootIdx i),tensor p v),
    conjugate_idem (bottMat_idem p.property.1 _) (bottMat_idem base_mul _) _, by
      have hc := ctrl_conjugate (ctrl_bottMat p.property.2 (coord 𝕜 v))
        (ctrl_bottMat (ctrl_base (G := G) (𝕜 := 𝕜) p.val.1) (coord 𝕜 v)) 1
      rintro (i|i) (j|j) g hn <;> exact hc _ _ g hn⟩

theorem spin_cont : Continuous fun z : Euclid (B 𝕜) × Idems 𝕜 G X ι => spin z.1 z.2 := by
  have h := continuous_subtype_val.comp (continuous_snd (X := Euclid (B 𝕜)) (Y := Idems 𝕜 G X ι))
  exact ((continuous_pi fun i => (continuous_apply (rootIdx i)).comp h.fst).prodMk
    (cont_conjugate (continuous_bottMat h.snd ((coord 𝕜).continuous.comp continuous_fst))
      (continuous_bottMat continuous_const ((coord 𝕜).continuous.comp continuous_fst))
      continuous_const)).subtype_mk _

omit [TopologicalSpace X] in
theorem spin_matrix (v : Euclid (B 𝕜)) {p : Idems 𝕜 G X ι} {q : Y 𝕜 G ι}
    (h : p.val.2 = q.val.2) : (spin v p).val.2 = tensor q v := by
  change tensor p v = _
  unfold tensor
  rw [h]

theorem spin_used {v : Euclid (B 𝕜)} {p : Y 𝕜 G ι} {i : Slots (Next 𝕜 ι)}
    (h : Used (tensor p v) i) : Used p.val.2 (rootIdx i) ∧ ‖v‖ < 1/2 :=
  along_live (show live (along p (fun _ => v) (fun _ _ => rfl)) i from h)

theorem spin_equal (v : Euclid (B 𝕜)) {p q : Y 𝕜 G ι} (h : Equal p q) :
    Equal (structureMap p v) (spin v q) := by
  refine ⟨spin_matrix v (p := q) (q := p) h.1.symm |>.symm,fun i hi => ?_⟩
  have e := spin_used (p := p) (v := v) hi
  change Center.hom (rate v) (p.val.1 (rootIdx i)) = q.val.1 (rootIdx i)
  rw [rate_small e.2.le,Center.start,h.2 _ e.1]

omit [TopologicalSpace X] in
theorem spin_inert (v : Euclid (B 𝕜)) {p q : Idems 𝕜 G X ι} (h : Equal p q)
    (f : X → EFin G) (hf : ∀ (g : G) x, f (g • x) = g • f x) : Equal (spin v p) (spin v q) :=
  ⟨spin_matrix v (p := p) (q := push f hf q) h.1,
    fun _ hi => h.2 _ (spin_used (p := push f hf p) (v := v) hi).1⟩

def shiftC (v : Euclid (B 𝕜)) (x : Coend 𝕜 G (EFin G) ι) :=
  pack ⟨structureMap (rep x).val v,(rep x).property.structure v⟩

theorem shiftC_from {T : Orbit G} (v : Euclid (B 𝕜)) (w : Weight T (EFin G))
    (p : Idems 𝕜 G T.T ι) : shiftC v (fromOrbit w p) = fromOrbit w (spin v p) := by
  apply eval_injective
  rw [shiftC,eval_pack]
  refine (reduce_eq.mpr (spin_equal v (rep_from w p))).trans ?_
  exact congrArg reduce (show spin v (push w.val w.property p) = push w.val w.property (spin v p)
    from Subtype.ext rfl)

theorem shiftC_cont : Continuous fun z : Euclid (B 𝕜) × Coend 𝕜 G (EFin G) ι => shiftC z.1 z.2 := by
  apply descend
  rintro T ⟨w⟩
  exact ⟨spin,spin_cont,fun a p q h => spin_inert a h w.val w.property,shiftC_from⟩

theorem shiftC_pack (v : Euclid (B 𝕜)) (p : SingleSpace 𝕜 G ι) :
    shiftC v (pack p) = pack ⟨structureMap p.val v,p.property.structure v⟩ := by
  apply eval_injective
  rw [shiftC,eval_pack,eval_pack]
  exact (reduce_eq.mpr (spin_equal v (rep_equal p))).trans
    (reduce_eq.mpr (spin_equal v (p := p.val) (q := p.val) ⟨rfl,fun _ _ => rfl⟩)).symm

end Bost.Strict
