module

public import Bost.Strict.Slides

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

namespace Cyl

structure Rule (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) where
  claim : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι],
    Cyl 𝕜 G ι (axis 𝕜 j (a+1)) → Prop
  mono : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : Cyl 𝕜 G ι (axis 𝕜 j (a+1))),
    (∀ t, p.Mono t) → claim a p
  slide : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p q : Cyl 𝕜 G ι (axis 𝕜 j (a+1))),
    Slice p q p.Mono → claim a q → claim a p
  step : ∀ (a : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (p : Cyl 𝕜 G ι (axis 𝕜 j (a+1)))
    (q : Cyl 𝕜 G (Next 𝕜 ι) (axis 𝕜 j (a+2))), Slice p.susp q p.Mono → claim (a+1) q → claim a p

def Region (p : Cyl 𝕜 G ι N) (K : Set (EFin G)) (ps : List (Patch G)) :=
  ∃ f : C(I × (I^N),ℕ → ℝ), ∀ z i, live (p.val z) i →
    (p.val z).val.1 i ∈ K ∧ active ps (f z) ((p.val z).val.1 i)

omit [Fintype N] in
theorem Region.bent {p : Cyl 𝕜 G ι N} {K : Set (EFin G)} {ps : List (Patch G)}
    (h : p.Region K ps) (P : Patch G) : (p.bent P).Region K (P::ps) := by
  obtain ⟨f,hf⟩ := h
  let g : I × (I^(N ⊕ B 𝕜)) → ℕ → ℝ := fun z n => match n with
    | 0 => P.scale 1 * right 𝕜 z (.inr ()) / 4
    | k+1 => f (left 𝕜 z) k
  have hc : Continuous g := by
    apply continuous_pi
    rintro (_|k)
    · exact (continuous_const.mul ((continuous_apply _).comp cont_right)).div_const _
    · exact (continuous_apply k).comp (f.continuous.comp cont_left)
  refine ⟨⟨g,hc⟩,?_⟩
  intro z i hi
  change live (P.bend 1 (right 𝕜 z) (p.val (left 𝕜 z))) i at hi
  obtain ⟨hl,e,hr⟩ := P.bend_live hi
  have h' := hf _ _ hl
  change _ ∈ K ∧ active (P::ps) (g z) _
  unfold Cyl.bent
  simp only [ContinuousMap.coe_mk,e]
  exact ⟨h'.1,P.translate_active _ _ hr,h'.2⟩

theorem Rule.run (R : Rule 𝕜 G j) (p : Cyl 𝕜 G ι (axis 𝕜 j (a+1))) : R.claim a p := by
  let K := ⋃ i : Slots ι, Set.range (fun z => (p.val z).val.1 i)
  have hc : IsCompact K := isCompact_iUnion fun i => isCompact_range
    ((continuous_apply i).comp p.val.continuous.subtype_val.fst)
  obtain ⟨ps,ha⟩ := exists_aligns hc
  have aux : ∀ qs : List (Patch G), ∃ (b : ℕ) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (q : Cyl 𝕜 G κ (axis 𝕜 j (b+1))), q.Region K qs ∧ (R.claim b q → R.claim a p) := by
    intro qs
    induction qs with
    | nil =>
      exact ⟨a,ι,inferInstance,inferInstance,p,⟨0,fun z i _ => ⟨Set.mem_iUnion.mpr ⟨i,z,rfl⟩,trivial⟩⟩,id⟩
    | cons P qs ih =>
      obtain ⟨b,κ,f,d,q,hq,h⟩ := ih
      exact ⟨b+1,Next 𝕜 κ,inferInstance,inferInstance,q.bent P,hq.bent P,
        fun hc => h (R.step b q _ (slice_bent q P) hc)⟩
  obtain ⟨b,κ,f,d,q,⟨g,hg⟩,h⟩ := aux ps
  apply h
  apply R.slide b q _ (slice_changed q)
  apply R.slide b _ _ (slice_painted q ps g)
  exact R.mono b _ (fun t x => paint_one _ _ _ ha (hg (t,x)))

end Cyl
end Bost.Strict
