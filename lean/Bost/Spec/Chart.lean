import Bost.Spec.Compatible
open scoped unitInterval Topology
noncomputable section
namespace Bost.Spec
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G]
    {X : Type*} [TopologicalSpace X] [MulAction G X] {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {V W : Type} [TopologicalSpace V] [TopologicalSpace W]

open Matrix
open scoped Topology.Homotopy
variable {N : Type} [Fintype N]

open Cyc
variable [Center X] [BottData 𝕜]

def pullEquiv (f : V ≃ₜ W) : KC 𝕜 G X W ≃+ KC 𝕜 G X V where
  __ := KC.comap f f.isProperMap
  invFun := KC.comap f.symm f.symm.isProperMap
  left_inv := by
    have e : (KC.comap f.symm f.symm.isProperMap).comp (KC.comap f f.isProperMap) =
        AddMonoidHom.id (KC 𝕜 G X W) := by
      apply KC.hom_ext
      intro c
      rw [AddMonoidHom.comp_apply,KC.comap_mk,KC.comap_mk,AddMonoidHom.id_apply]
      congr 1
      cases c
      simp [Cyc.comap]
    exact fun x => DFunLike.congr_fun e x
  right_inv := by
    have e : (KC.comap f f.isProperMap).comp (KC.comap f.symm f.symm.isProperMap) =
        AddMonoidHom.id (KC 𝕜 G X V) := by
      apply KC.hom_ext
      intro c
      rw [AddMonoidHom.comp_apply,KC.comap_mk,KC.comap_mk,AddMonoidHom.id_apply]
      congr 1
      cases c
      simp [Cyc.comap]
    exact fun x => DFunLike.congr_fun e x

/-- The coordinates of the cube at level `a`. Their number is `j + b|j| + ab`, where `b` is the
period. -/
def axis (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) : ℕ → Type
  | 0 => Fin (j + (bdim 𝕜 : ℤ) * |j|).toNat
  | a+1 => axis 𝕜 j a ⊕ B 𝕜

instance axisFinite (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) (a : ℕ) :
    Fintype (axis 𝕜 j a) := by
  induction a with
  | zero => unfold axis; infer_instance
  | succ a ih =>
    letI : Fintype (axis 𝕜 j a) := ih
    change Fintype (axis 𝕜 j a ⊕ B 𝕜)
    infer_instance

def chart (𝕜 : Type) [RCLike 𝕜] [BottData 𝕜] (j : ℤ) :
    ∀ a : ℕ, LV 𝕜 j a ≃ₜ Euclid (axis 𝕜 j a)
  | 0 => {
      toFun := fun x => x.1
      invFun := fun x => (x,0)
      left_inv := fun _ => Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  | a+1 => ((snocHomeo _ (BR 𝕜) a).trans
      ((chart 𝕜 j a).prodCongr (Homeomorph.refl _))).trans (split 𝕜 (axis 𝕜 j a)).symm

end Bost.Spec
