module

public import Bost.DL.BarGroup

@[expose] public section

open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]

namespace BarCycle
variable [BottData 𝕜] {j : ℤ}
  {V : Type} [TopologicalSpace V] (r : Resolutions 𝕜 G X)

@[simp] theorem cls_lift_proj (a : ℕ) (c : BarCycle 𝕜 G X (LV 𝕜 j a)) :
    cls a (lift r c.proj) = cls a c := by
  simpa using (cls_htpy a (leftHtpy r c)).symm

theorem lift_htpy (a : ℕ) (H : Cyc 𝕜 G X (LV 𝕜 j a × I)) :
    cls a (lift r (H.at' 0)) = cls a (lift r (H.at' 1)) :=
  cls_htpy a (lift r H)

theorem lift_add (a : ℕ) (c d : Cyc 𝕜 G X (LV 𝕜 j a)) :
    cls a (lift r (c.add d)) = cls a (lift r c) + cls a (lift r d) := by
  have h := lift_htpy r a ((rightHtpy r c).add (rightHtpy r d))
  change cls a (lift r (((rightHtpy r c).at' 0).add ((rightHtpy r d).at' 0))) =
    cls a (lift r (((rightHtpy r c).at' 1).add ((rightHtpy r d).at' 1))) at h
  rw [right_zero,right_zero,right_one,right_one] at h
  exact h.trans ((cls_lift_proj r a ((lift r c).add (lift r d))).trans (cls_add a _ _))

def renameCyc (c : Cyc 𝕜 G X V) {n : ℕ} (e : Fin n ≃ Fin c.n) : Cyc 𝕜 G X V :=
  (c.fam.reindex e).toCyc (Equiv.refl _)

omit [BottData 𝕜] in
theorem rename_eq (c d : Cyc 𝕜 G X V) (e : Fin d.n ≃ Fin c.n)
    (hp : ∀ z i j, d.p z i j = c.p z (e i) (e j))
    (hq : ∀ z i j, d.q z i j = c.q z (e i) (e j))
    (hl : ∀ z i, d.lab i z = c.lab (e i) z) : renameCyc c e = d := by
  refine coord_ext (f := coord (renameCyc c e)) (g := coord d)
    (hf := (renameCyc c e).agree) (hg := d.agree) ?_
  intro z
  exact Subtype.ext (Prod.ext (funext fun i => (hl z i).symm)
    (Subtype.ext (Prod.ext (Matrix.ext fun i j => (hp z i j).symm)
      (Matrix.ext fun i j => (hq z i j).symm))))

theorem lift_iso (a : ℕ) (c d : Cyc 𝕜 G X (LV 𝕜 j a)) (h : d.Iso c) :
    cls a (lift r d) = cls a (lift r c) := by
  obtain ⟨e,hp,hq,hl⟩ := h
  let H := rightHtpy r c
  have he := lift_htpy r a (renameCyc H e)
  have h0 : (renameCyc H e).at' 0 = d := by
    have hcoord : ∀ z, coord (H.at' 0) z = coord c z :=
      fun z => (r c.n).right.some.apply_zero (coord c z)
    apply rename_eq (H.at' 0) d e
    · intro z i j
      exact (hp z i j).trans (congrArg (fun x => x.1.2.1.1 (e i) (e j)) (hcoord z).symm)
    · intro z i j
      exact (hq z i j).trans (congrArg (fun x => x.1.2.1.2 (e i) (e j)) (hcoord z).symm)
    · intro z i
      exact (hl z i).trans (congrArg (fun x => x.1.1 (e i)) (hcoord z).symm)
  have h1 : ((renameCyc H e).at' 1).Iso (lift r c).proj := by
    rw [← right_one r c]
    exact ⟨e,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨b,hb⟩ := reindex h1 _ rfl
  rw [h0,← hb,cls_lift_proj] at he
  exact he.trans (cls_iso a _ _ (by rw [hb]; exact h1))

theorem lift_degen (a : ℕ) (c : Cyc 𝕜 G X (LV 𝕜 j a)) (h : c.p = c.q) :
    cls a (lift r c) = 0 := by
  apply rel_zero
  apply Rel.degen
  funext z
  have he := (r c.n).right.some.prop' 1 (coord c z) (congrFun h z)
  change diag ((r c.n).right.some (1,coord c z)) at he
  rw [ContinuousMap.HomotopyWith.apply_one] at he
  exact he

end BarCycle
end Bost.DL
