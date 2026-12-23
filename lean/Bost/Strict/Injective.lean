module

public import Bost.Strict.Eval

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.Strict
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open EFin

open Spec Matrix Cyc

theorem factor_eq {x y : EFin G} {p : Idems 𝕜 G (Orbit.atPoint x).T ι}
    {q : Idems 𝕜 G (Orbit.atPoint y).T ι} (hxy : x=y)
    (h : eval (fromOrbit (orbitIn x) p) = eval (fromOrbit (orbitIn y) q)) :
    fromOrbit (orbitIn x) p = fromOrbit (orbitIn y) q := by
  subst y
  exact orbit_inj _ _ _ h

theorem eval_injective : Function.Injective (eval (𝕜 := 𝕜) (G := G) (X := EFin G) (ι := ι)) := by
  intro a b h
  obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj a
  obtain ⟨U,w,q,rfl⟩ := fromOrbit_surj b
  have e : Equal (push v.val v.property p) (push w.val w.property q) := reduce_eq.mp h
  by_cases hl : ∃ i, Used p.val.2 i
  · obtain ⟨i,hi⟩ := hl
    have hv := factor v p (p.val.1 i)
    have hw := factor w q (q.val.1 i)
    rw [hv,hw] at h ⊢
    exact factor_eq (e.2 i hi) h
  · have hp : p.val.2 = base ι _ :=
      Matrix.ext fun i j => by_contra fun he => hl ⟨i,j,Or.inl he⟩
    have hq : q.val.2 = base ι _ := e.1.symm.trans hp
    exact Quot.sound (Rel.pt _ _ hp hq)

omit [TopologicalSpace X] [Fintype ι] in
theorem ctrl_change {p : Mat 𝕜 G (Slots ι)} {l l' : Slots ι → X} (h : Ctrl l p)
    (e : ∀ i, Used p i → l i = l' i) : Ctrl l' p := by
  intro i j g hp
  by_cases h' : p i j = base ι _ i j
  · rw [h'] at hp
    exact ctrl_base l' i j g hp
  rw [← e i ⟨j,Or.inl h'⟩,← e j ⟨i,Or.inr h'⟩]
  exact h _ _ _ hp

theorem lift_labels (p : Y 𝕜 G ι) (h : Single p) :
    ∃ (x : EFin G) (u : Slots ι → G), ∀ i, live p i → p.val.1 i = u i • x := by
  classical
  by_cases ha : ∃ i, live p i
  · obtain ⟨k,hk⟩ := ha
    refine ⟨p.val.1 k,fun i => if hi : live p i then (h i k hi hk).choose else 1,fun i hi => ?_⟩
    simp only [dite_eq_left hi]
    exact (h i k hi hk).choose_spec
  · exact ⟨Center.pt,fun _ => 1,fun i hi => (ha ⟨i,hi⟩).elim⟩

theorem exists_rep (p : Y 𝕜 G ι) (h : Single p) :
    ∃ z : Coend 𝕜 G (EFin G) ι, eval z = reduce p := by
  obtain ⟨x,u,e⟩ := lift_labels p h
  let q : Idems 𝕜 G (Orbit.atPoint x).T ι :=
    ⟨(fun i => ⟨u i • x,u i,rfl⟩,p.val.2),p.property.1,
      fun i j g hp => Subtype.ext (ctrl_change p.property.2 (l' := fun i => u i • x) e i j g hp)⟩
  exact ⟨fromOrbit (orbitIn x) q,reduce_eq.mpr ⟨rfl,fun i hi => (e i hi).symm⟩⟩

abbrev SingleSpace (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G]
    (ι : Type) [Fintype ι] [DecidableEq ι] := {y : Y 𝕜 G ι // Single y}

def pack (y : SingleSpace 𝕜 G ι) := (exists_rep y.val y.property).choose

theorem eval_pack (y : SingleSpace 𝕜 G ι) : eval (pack y) = reduce y.val :=
  (exists_rep y.val y.property).choose_spec

theorem pack_surj : Function.Surjective (pack (𝕜 := 𝕜) (G := G) (ι := ι)) := by
  intro z
  obtain ⟨T,v,p,rfl⟩ := fromOrbit_surj z
  have h : Single (push v.val v.property p) := by
    intro i j _ _
    obtain ⟨g,hg⟩ := T.trans (p.val.1 i) (p.val.1 j)
    exact ⟨g,(congrArg v.val hg).trans (v.property g _)⟩
  exact ⟨⟨_,h⟩,eval_injective (eval_pack _)⟩

end Bost.Strict
