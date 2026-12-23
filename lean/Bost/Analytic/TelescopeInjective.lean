module

public import Bost.Analytic.FiberTelescope
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped DirectSum Classical

namespace Bost.Analytic.Approximation

universe u v w


variable {X : ℕ → AddCommGrpCat.{w}} {B : AddCommGrpCat.{w}}
    (j : ∀ n, X n ⟶ B) (hB : IsColimit (Cofan.mk B j))

private abbrev additiveSum (X : ℕ → AddCommGrpCat.{w}) :=
  AddCommGrpCat.of (⨁ n, ↑(X n))

private def insertAt (n : ℕ) : X n ⟶ additiveSum X :=
  AddCommGrpCat.ofHom (DirectSum.of (fun n => ↑(X n)) n)

private def components : B ⟶ additiveSum X :=
  hB.desc (Cofan.mk _ insertAt)

private theorem components_inj (n : ℕ) : j n ≫ components j hB = insertAt n :=
  hB.fac (Cofan.mk _ insertAt) ⟨n⟩

private def recombine : additiveSum X ⟶ B :=
  AddCommGrpCat.ofHom (DirectSum.toAddMonoid (fun n => (j n).hom))

private theorem recombine_components (x : B) : recombine j (components j hB x) = x := by
  have e : components j hB ≫ recombine j = 𝟙 _ := by
    apply hB.hom_ext
    rintro ⟨n⟩
    change j n ≫ components j hB ≫ recombine j = j n ≫ 𝟙 _
    rw [← Category.assoc,components_inj,Category.comp_id]
    apply ConcreteCategory.hom_ext
    intro x
    exact DirectSum.toAddMonoid_of (β := fun k => ↑(X k)) (fun k => (j k).hom) n x
  exact ConcreteCategory.congr_hom e x

private theorem components_injective : Function.Injective (components j hB) :=
  Function.LeftInverse.injective (g := recombine j) (recombine_components j hB)

private def component (k : ℕ) : B ⟶ X k :=
  components j hB ≫ AddCommGrpCat.ofHom (DFinsupp.evalAddMonoidHom k)

private theorem component_self (n : ℕ) : j n ≫ component j hB n = 𝟙 _ := by
  unfold component
  rw [← Category.assoc,components_inj]
  apply ConcreteCategory.hom_ext
  intro x
  exact DirectSum.of_eq_same (β := fun k => ↑(X k)) n x

private theorem component_other {i k : ℕ} (h : i ≠ k) : j i ≫ component j hB k = 0 := by
  unfold component
  rw [← Category.assoc,components_inj]
  apply ConcreteCategory.hom_ext
  intro x
  exact DirectSum.of_eq_of_ne (β := fun k => ↑(X k)) i k x h.symm

variable (r : ∀ n, X n ⟶ X (n+1)) (s : B ⟶ B)
  (hs : ∀ n, j n ≫ s = r n ≫ j (n+1))

include hs in
private theorem shift_zero : s ≫ component j hB 0 = 0 := by
  apply hB.hom_ext
  rintro ⟨n⟩
  change j n ≫ s ≫ component j hB 0 = j n ≫ 0
  rw [← Category.assoc,hs,Category.assoc,component_other _ _ (Nat.succ_ne_zero n),
    comp_zero,comp_zero]

include hs in
private theorem shift_succ (k : ℕ) : s ≫ component j hB (k+1) = component j hB k ≫ r k := by
  apply hB.hom_ext
  rintro ⟨n⟩
  change j n ≫ s ≫ component j hB (k+1) = j n ≫ component j hB k ≫ r k
  rw [← Category.assoc,hs,Category.assoc,← Category.assoc (j n)]
  by_cases h : n = k
  · subst n
    rw [component_self,component_self,Category.id_comp,Category.comp_id]
  rw [component_other _ _ (by omega : n+1 ≠ k+1), component_other _ _ h,
    comp_zero,zero_comp]

include hB hs in
theorem sub_shift_injective : Function.Injective (𝟙 B - s : B ⟶ B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : x = s x := sub_eq_zero.mp hx
  apply components_injective j hB
  rw [map_zero]
  apply DirectSum.ext
  intro k
  change component j hB k x = 0
  induction k with
  | zero =>
    exact (congrArg (component j hB 0) he).trans
      (ConcreteCategory.congr_hom (shift_zero j hB r s hs) x)
  | succ n ih =>
    rw [he]
    change (s ≫ component j hB (n+1)) x = 0
    rw [shift_succ j hB r s hs, ConcreteCategory.comp_apply,ih,map_zero]


variable {D : Type*} [AddCommGroup D]

private def descend (l : ∀ i, X i →+ D) : B →+ D :=
  (DirectSum.toAddMonoid l).comp (components j hB).hom

private theorem descend_inj (l : ∀ i, X i →+ D) (n : ℕ) (x : X n) :
    descend j hB l (j n x) = l n x := by
  have h : components j hB (j n x) = insertAt n x :=
    ConcreteCategory.congr_hom (components_inj j hB n) x
  change DirectSum.toAddMonoid l (components j hB (j n x)) = _
  rw [h]
  exact DirectSum.toAddMonoid_of l n x

include hB in
theorem exists_descend (l : ∀ i, X i →+ D) :
    ∃ a : B →+ D, ∀ n (x : X n), a (j n x) = l n x :=
  ⟨descend j hB l,descend_inj j hB l⟩

include hB in
theorem hom_ext_additive {a b : B →+ D} (h : ∀ n (x : X n), a (j n x) = b (j n x)) :
    a = b := by
  have e : a.comp (recombine j).hom = b.comp (recombine j).hom := by
    apply DirectSum.addHom_ext
    intro n x
    have h' : recombine j (DirectSum.of (fun k => ↑(X k)) n x) = j n x :=
      DirectSum.toAddMonoid_of (β := fun k => ↑(X k)) (fun k => (j k).hom) n x
    rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply]
    exact (congrArg a h').trans ((h n x).trans (congrArg b h').symm)
  ext x
  have he : a (recombine j (components j hB x)) = b (recombine j (components j hB x)) :=
    DFunLike.congr_fun e _
  rw [recombine_components] at he
  exact he

section Functor

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableCoproducts C]
    (F : C ⥤ AddCommGrpCat.{w}) [F.Additive] (Y : ℕ → C)
    [PreservesColimit (Discrete.functor Y) F]

def preservedSum : IsColimit (Cofan.mk (F.obj (∐ Y)) (fun n => F.map (Sigma.ι Y n))) :=
  (Cofan.isColimitMapCoconeEquiv F Y _).toFun
    (isColimitOfPreserves F (coproductIsCoproduct Y))

theorem telescope_injective (t : ∀ n, Y n ⟶ Y (n+1)) :
    Function.Injective (F.map (telescopeMap Y t)) := by
  rw [telescopeMap,F.map_sub,F.map_id]
  apply sub_shift_injective (fun n => F.map (Sigma.ι Y n)) (preservedSum F Y)
    (fun n => F.map (t n))
  intro n
  rw [← F.map_comp,← F.map_comp,telescopeShift,Sigma.ι_comp_desc]

end Functor

end Bost.Analytic.Approximation
