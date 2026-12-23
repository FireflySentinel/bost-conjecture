module

public import Bost.Criterion.Haar.Top
public import Bost.MeyerNest.Detection

@[expose] public noncomputable section

namespace Bost.Criterion.Haar.Top

open CategoryTheory KK Statement Analytic LocallyCompact MeyerNest

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {A B : Obj.{u} 𝕜 G}
    (S : Type u) [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S]

attribute [local instance] group

theorem map_bijective_of_stages (f : A ⟶ B)
    (h : ∀ Y : CocompactSubspace G S, Function.Bijective
      (fun a : spaceObj 𝕜 Y ⟶ A => a ≫ f)) : Function.Bijective (map S f) := by
  let d := fun (Y : CocompactSubspace G S) => AddMonoidHom.mk'
    (fun a : spaceObj 𝕜 Y ⟶ A => a ≫ f) (fun a b => by rw [Preadditive.add_comp])
  let e := fun Y => AddEquiv.ofBijective (d Y) (h Y)
  let p := fun Y => (stage Y A).comp (e Y).symm.toAddMonoidHom
  have hp : ∀ {Y W : CocompactSubspace G S} (hle : Y ≤ W) (x : spaceObj 𝕜 Y ⟶ B),
      p W (ofHom (restrict hle) ≫ x) = p Y x := by
    intro Y W hle x
    change stage W A ((e W).symm _) = stage Y A ((e Y).symm _)
    rw [step hle]
    apply congrArg
    apply (e W).injective
    rw [AddEquiv.apply_symm_apply]
    change _ = (ofHom (restrict hle) ≫ (e Y).symm x) ≫ f
    rw [Category.assoc]
    exact congrArg (fun y => ofHom (restrict hle) ≫ y) ((e Y).apply_symm_apply x).symm
  let g := fromStages p hp
  have hg : Function.LeftInverse g (map S f) := by
    apply induction
    intro Y a
    change stage Y A ((e Y).symm (e Y a)) = _
    rw [AddEquiv.symm_apply_apply]
  have hh : Function.RightInverse g (map S f) := by
    apply induction
    intro Y b
    change stage Y B (e Y ((e Y).symm b)) = _
    rw [AddEquiv.apply_symm_apply]
  exact ⟨hg.injective,hh.surjective⟩

theorem map_bijective_of_weak {f : A ⟶ B} (hf : WeakMap f)
    (hs : ∀ Y : CocompactSubspace G S, Orthogonal (spaceObj 𝕜 Y))
    (ht : ∀ Y : CocompactSubspace G S, Orthogonal (spaceObj 𝕜 Y).susp) :
    Function.Bijective (map S f) :=
  map_bijective_of_stages S f fun Y => Orthogonal.bijective (hs Y) (ht Y) hf

end Bost.Criterion.Haar.Top
