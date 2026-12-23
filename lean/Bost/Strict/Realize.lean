module

public import Bost.Strict.Surject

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

open scoped Classical
open Filter Spec.Std
abbrev StdAt (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (G : Type*) [Group G] (j : ℤ) (a : ℕ) :=
  Spec.Std 𝕜 G (EFin G) (Euclid (axis 𝕜 j (a+1)))

def Realizes (a : ℕ) (c : StdAt 𝕜 G j a) (x : GroupAt 𝕜 G j) :=
  ∀ᶠ r : ℝ in atTop, ∃ (h : c.Bound r) (p : SLoop 𝕜 G c.idx (axis 𝕜 j (a+1))),
    dropS p = loop h ∧ level a p = x

theorem eventual_bound (c : StdAt 𝕜 G j a) : ∀ᶠ r : ℝ in atTop, c.Bound r := by
  obtain ⟨r,h⟩ := c.hasBound
  exact (eventually_ge_atTop r).mono fun _ e => h.mono e

theorem Realizes.ofLoop (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1))) :
    Realizes a (fromLoop (dropS p)) (level a p) := by
  apply (eventual_bound (a := a) (j := j) (fromLoop (dropS p))).mono
  intro r h
  have hs : ∀ x, Single (loop h x) := by
    intro x
    let v := expand 1 x
    rcases le_total (1/2) ‖v‖ with hv|hv
    · exact single_dead (h.outer hv)
    · have e : loop h x = dropS p (encode ((2*r) • v)) := by
        refine Subtype.ext (Prod.ext (funext fun i => ?_) rfl)
        change Center.hom (rate v) _ = _
        rw [rate_small hv,Center.start]
        rfl
      rw [e]
      exact (p _).property
  refine ⟨h,onlyS _ hs,rfl,reflect_hom ?_⟩
  exact (pi_eq_at h).symm.trans (pi_loop _)

omit [BottData 𝕜] in
theorem iso_single {p : Y 𝕜 G ι} {q : Y 𝕜 G κ} (u : Slots ι ≃ Slots κ)
    (hp : ∀ i j, p.val.2 i j = q.val.2 (u i) (u j))
    (hb : ∀ i j, base ι (Ell1 G 𝕜) i j = base κ _ (u i) (u j))
    (hl : ∀ i, p.val.1 i = q.val.1 (u i)) (h : Single q) : Single p := by
  have he : ∀ i, live p i → live q (u i) := by
    rintro i ⟨k,hk⟩
    rw [hp,hp,hb,hb] at hk
    exact ⟨u k,hk⟩
  intro i k hi hk
  rw [hl,hl]
  exact h _ _ (he i hi) (he k hk)

variable {c d : StdAt 𝕜 G j a} {x : GroupAt 𝕜 G j}
theorem Realizes.iso (hd : Realizes a d x) (e : c.Iso d) : Realizes a c x := by
  apply ((eventual_bound c).and hd).mono
  rintro r ⟨h,k,p,hp,rfl⟩
  have hiso : Stage.Iso (loop h) (dropS p) := by
    rw [hp]
    obtain ⟨u,hp,hq,hl⟩ := e
    refine ⟨u,fun z => hp ((2*r) • expand 1 z),?_,?_⟩
    · intro i j
      simpa only [c.fixed,d.fixed] using hq 0 i j
    · intro z i
      exact congrArg (Center.hom (rate (expand 1 z))) (hl ((2*r) • expand 1 z) i)
  have hs : ∀ z, Single (loop h z) := by
    obtain ⟨u,h1,h2,h3⟩ := hiso
    exact fun z => iso_single (q := (p z).val) u (h1 z) h2 (h3 z) (p z).property
  exact ⟨h,onlyS _ hs,rfl,level_iso _ _ _ hiso⟩

theorem Realizes.pad (hc : Realizes a c x) (e : d.f.p = d.f.q) :
    Realizes a (c.block d) x := by
  apply (hc.and (eventual_bound d)).mono
  rintro r ⟨⟨h,p,hp,rfl⟩,k⟩
  have ab : (c.block d).Bound r := by
    refine ⟨h.1,fun z hz => ?_⟩
    simp only [Spec.Std.block,Fam.add,Fam.reindex,h.2 z hz,k.2 z hz]
  have hd : ∀ z, (loop k z).val.2 = base d.idx _ :=
    fun z => (congrFun e ((2*r) • expand 1 z)).trans (d.fixed _)
  refine ⟨ab,padR p (loop k) hd,?_,level_padR _ _ _ _⟩
  change join (dropS p) (loop k) = _
  rw [hp]
  symm
  apply Stage.IsSum.eq
  refine ⟨fun _ _ _ => rfl,?_⟩
  rintro z ((i|i)|(i|i)) <;> rfl

end Bost.Strict
