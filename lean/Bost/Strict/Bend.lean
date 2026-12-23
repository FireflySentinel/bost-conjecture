module

public import Bost.Strict.Paint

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

namespace Patch
variable (P : Patch G)

def bend (s : I) (v : Euclid (B 𝕜)) (y : Y 𝕜 G ι) : Y 𝕜 G (Next 𝕜 ι) :=
  let l := fun i => y.val.1 (rootIdx (𝕜 := 𝕜) i)
  ⟨(fun i => Center.hom (rate (P.translate s v (l i))) (l i),(P.shift s v y).val.2),
    (P.shift s v y).property.1,ctrl_change (P.shift s v y).property.2 (by
      intro i hi
      have h : live (P.shift s v y) i := hi
      have he : rate (P.translate s v (l i)) = 0 := rate_small (along_live h).2.le
      change l i = Center.hom (rate (P.translate s v (l i))) (l i)
      rw [he,Center.start])⟩

theorem bend_live {s : I} {v : Euclid (B 𝕜)} {y : Y 𝕜 G ι} {i : Slots (Next 𝕜 ι)}
    (h : live (P.bend s v y) i) :
    live y (rootIdx i) ∧ (P.bend s v y).val.1 i = y.val.1 (rootIdx i) ∧
      ‖P.translate s v (y.val.1 (rootIdx i))‖ < 1/2 := by
  obtain ⟨hl,hr⟩ := along_live (show live (P.shift s v y) i from h)
  refine ⟨hl,?_,hr⟩
  change Center.hom (rate (P.translate s v (y.val.1 (rootIdx i)))) _ = _
  rw [rate_small hr.le,Center.start]

theorem bend_single (s : I) (v : Euclid (B 𝕜)) {y : Y 𝕜 G ι} (h : Single y) :
    Single (P.bend s v y) := by
  intro i j hi hj
  rw [(P.bend_live hi).2.1,(P.bend_live hj).2.1]
  exact h _ _ (P.bend_live hi).1 (P.bend_live hj).1

theorem bend_origin (s : I) (v : Euclid (B 𝕜)) :
    P.bend s v (origin 𝕜 G (EFin G) ι) = origin _ _ _ _ :=
  Subtype.ext (Prod.ext (funext fun _ => Center.fix _) (along_dead (hf := P.translate_smul s v) rfl))

theorem bend_outer (s : I) (v : Euclid (B 𝕜)) (y : Y 𝕜 G ι) (h : 1 ≤ ‖v‖) :
    P.bend s v y = origin _ _ _ _ := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (eq_of_dead (y := P.bend s v y) ?_))
  · change Center.hom (rate (P.translate s v (y.val.1 (rootIdx i)))) _ = _
    rw [rate_big (P.translate_outer _ _ _ h),Center.finish]
    rfl
  · intro i hi
    linarith [(P.bend_live hi).2.2,P.translate_outer s v (y.val.1 (rootIdx i)) h]

theorem bend_zero (v : Euclid (B 𝕜)) (y : Y 𝕜 G ι) :
    P.bend 0 v y = structureMap y v := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (Matrix.ext fun i j => ?_))
  · change Center.hom (rate (P.translate 0 v (y.val.1 (rootIdx i)))) _ = _
    rw [translate_zero]; rfl
  · change tensor y (P.translate 0 v (y.val.1 (rootIdx i))) i j = _
    rw [translate_zero]; rfl

theorem cont_bend {Z : Type*} [TopologicalSpace Z] {s : Z → I} {v : Z → Euclid (B 𝕜)}
    {y : Z → Y 𝕜 G ι} (hs : Continuous s) (hv : Continuous v) (hy : Continuous y) :
    Continuous fun z => P.bend (s z) (v z) (y z) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk (continuous_pi fun i => ?_) (P.cont_shift hs hv hy).subtype_val.snd
  have hl := (continuous_apply (rootIdx i)).comp hy.subtype_val.fst
  refine Center.cont.comp ((cont_rate.comp ?_).prodMk hl)
  have hc := P.continuous_coord.comp hl
  unfold translate scale
  fun_prop

end Patch
end Bost.Strict
