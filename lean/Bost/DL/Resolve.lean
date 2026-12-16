import Bost.DL.Slide

/-! # The projection from the flag resolution is a homotopy equivalence of pairs -/
open scoped unitInterval Topology
noncomputable section
namespace Bost.DL
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι : Type} [Fintype ι]


open ContinuousMap

def diag (x : Point 𝕜 G X ι) := x.1.2.1.1 = x.1.2.1.2

def forget : C(Bar 𝕜 G X ι,Point 𝕜 G X ι) :=
  ⟨_,continuous_subtype_val.fst⟩

theorem sameProj {f g : C(Bar 𝕜 G X ι,Bar 𝕜 G X ι)}
    (h : ∀ x, forget (f x) = forget (g x)) (hd : ∀ x, diag (forget x) → diag (forget (f x))) :
    f.HomotopicWith g (fun F => ∀ x, diag (forget x) → diag (forget (F x))) := by
  let meet : C(Bar 𝕜 G X ι, Bar 𝕜 G X ι) :=
    ⟨fun x => ⟨((f x).1.1, fun a => min ((f x).1.2 a) ((g x).1.2 a)), by
      have hg : Admits (f x).1.1 (g x).1.2 := by change Admits (forget (f x)) _; rw [h]; exact (g x).2
      have he : (fun a => min ((f x).1.2 a) (max ((0 : I) : ℝ) ((g x).1.2 a))) =
          fun a => min ((f x).1.2 a) ((g x).1.2 a) := funext fun a => by
        simp [max_eq_right (hg.1.nonneg a)]
      rw [← he]
      exact (f x).2.cut hg 0⟩, by
      apply Continuous.subtype_mk
      have hf := continuous_subtype_val.comp f.continuous
      have hg := continuous_subtype_val.comp g.continuous
      exact hf.fst.prodMk (continuous_pi fun a =>
        ((continuous_apply a).comp hf.snd).min ((continuous_apply a).comp hg.snd))⟩
  have hc (u v : C(Bar 𝕜 G X ι,Bar 𝕜 G X ι))
      (hu : ∀ x, forget (f x) = forget (u x)) (hv : ∀ x, forget (u x) = forget (v x))
      (hm : ∀ x a, (meet x).1.2 a = min ((u x).1.2 a) ((v x).1.2 a)) :
      meet.HomotopicWith u (fun F => ∀ x, diag (forget x) → diag (forget (F x))) := by
    have had (x) : Admits (u x).1.1 (v x).1.2 := by
      change Admits (forget (u x)) _
      rw [hv]
      exact (v x).2
    refine ⟨{
      toFun := fun z => ⟨((u z.2).1.1,_),(u z.2).2.cut (had z.2) z.1⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        have cu := continuous_subtype_val.comp (u.continuous.comp (continuous_snd (X := I)))
        have cv := continuous_subtype_val.comp (v.continuous.comp (continuous_snd (X := I)))
        exact cu.fst.prodMk (continuous_pi fun a => ((continuous_apply a).comp cu.snd).min
          ((continuous_subtype_val.comp continuous_fst).max ((continuous_apply a).comp cv.snd)))
      map_zero_left := fun x => Subtype.ext (Prod.ext (hu x).symm (funext fun a => by
        simpa [max_eq_right ((had x).1.nonneg a)] using (hm x a).symm))
      map_one_left := fun x => Subtype.ext (Prod.ext rfl (funext fun a => by
        simp [max_eq_left ((had x).1.le_one a),min_eq_left ((u x).2.1.le_one a)]))
      prop' := fun _ x hx => by change diag (forget (u x)); rw [← hu]; exact hd _ hx
    }⟩
  exact (hc f g (fun _ => rfl) h (fun _ _ => rfl)).symm.trans
    (hc g f h (fun x => (h x).symm) (fun _ _ => min_comm _ _))

structure Resolution (𝕜 : Type) [RCLike 𝕜] (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    [MulAction G X] (ι : Type) [Fintype ι] where
  lift : C(Point 𝕜 G X ι,Bar 𝕜 G X ι)
  left : (ContinuousMap.id _).HomotopicWith (lift.comp forget)
    (fun F => ∀ x, diag (forget x) → diag (forget (F x)))
  right : (ContinuousMap.id _).HomotopicWith (forget.comp lift)
    (fun F => ∀ x, diag x → diag (F x))

def Resolution.equiv (r : Resolution 𝕜 G X ι) : Bar 𝕜 G X ι ≃ₕ Point 𝕜 G X ι where
  toFun := forget
  invFun := r.lift
  left_inv := ⟨r.left.some.symm.toHomotopy⟩
  right_inv := ⟨r.right.some.symm.toHomotopy⟩

end Bost.DL
