module

public import Bost.Strict.Realize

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

omit [BottData 𝕜] in
theorem normalize_add_iso (c : Fam 𝕜 G (EFin G) V ι) (d : Fam 𝕜 G (EFin G) V κ) :
    (normalize (c.add d)).Iso ((normalize c).block (normalize d)) := by
  refine ⟨Equiv.refl _,?_,?_,?_⟩
  · intro z i j
    change (normPair (c.add d)).p z i j =
      fromBlocks ((normPair c).p z) 0 0 ((normPair d).p z)
        ((Equiv.sumSumSumComm ι κ ι κ) i) ((Equiv.sumSumSumComm ι κ ι κ) j)
    rw [normPair_p,normPair_p,normPair_p]
    exact congrFun (congrFun (double_blocks (c.p z) (c.q z) (d.p z) (d.q z)) i) j
  · intro z i j
    rw [Spec.Std.fixed,Spec.Std.fixed]
    rfl
  · rintro z ((i|i)|(i|i)) <;> rfl

omit [BottData 𝕜] in
theorem normalize_dead {c : Fam 𝕜 G (EFin G) V ι} (h : c.p = c.q) :
    (normalize c).f.p = (normalize c).f.q := by
  funext z
  change conjugate (𝕜 := 𝕜) 1 (c.p z) (c.q z) = conjugate 1 (c.q z) (c.q z)
  rw [h]

theorem realizes_zero {c : StdAt 𝕜 G j a} (e : c.f.p = c.f.q) : Realizes a c 0 := by
  apply (eventual_bound c).mono
  intro r h
  have hd : ∀ z, (loop h z).val.2 = base c.idx _ :=
    fun z => (congrFun e ((2*r) • expand 1 z)).trans (c.fixed _)
  let p := onlyS (loop h) (fun z => single_dead (hd z))
  refine ⟨h,p,rfl,Eq.trans ?_ (level_const (ι := c.idx) (a := a) (j := j))⟩
  apply reflect_hom
  have he : loop h = Spec.trivial (loop h) :=
    GenLoop.ext _ _ fun z => Subtype.ext (Prod.ext rfl (hd z))
  exact (congrArg mark he).trans (trivial_null _)

theorem realizes_htpy {H : Spec.Std 𝕜 G (EFin G) (Euclid (axis 𝕜 j (a+1)) × I)}
    {x y : GroupAt 𝕜 G j} (h : Realizes a (H.at' 0) x) (k : Realizes a (H.at' 1) y) : x = y := by
  obtain ⟨r,⟨bh,p,hp,rfl⟩,bk,q,hq,rfl⟩ := (h.and k).exists
  apply reflect_hom
  exact (congrArg mark hp).trans ((pi_eq_at bh).symm.trans
    ((pi_htpy H).trans ((pi_eq_at bk).trans (congrArg mark hq.symm))))

theorem stage_zero (p : SLoop 𝕜 G ι (axis 𝕜 j (a+1)))
    (h : (Stage.ofLoop (dropS p)).cls = 0) : level a p = 0 := by
  let c := fromLoop (dropS p)
  have hc : c.f.cls = 0 := by
    rw [show c.f.cls = _ from (Stage.comparison_loop (dropS p)).symm,h,map_zero]
  obtain ⟨n,d,H,hd,h0,h1⟩ := c.f.exists_htpy_of_cls_eq_zero hc
  have e : Realizes a (normalize c.f) (level a p) :=
    ((Realizes.ofLoop p).pad (d := c.extra) rfl).iso c.stabilize
  have f : Realizes a (normalize (H.at' 0)) (level a p) := by
    rw [h0]
    exact (e.pad (d := normalize d) (normalize_dead hd)).iso (normalize_add_iso c.f d)
  have g : Realizes a (normalize (H.at' 1)) 0 := realizes_zero (normalize_dead h1)
  have iso (t : I) : ((normalize H).at' t).Iso (normalize (H.at' t)) := by
    refine ⟨Equiv.refl _,fun _ _ _ => rfl,fun _ _ _ => rfl,?_⟩
    rintro z (i|i) <;> rfl
  exact realizes_htpy (H := normalize H) (f.iso (iso 0)) (g.iso (iso 1))

end Bost.Strict
