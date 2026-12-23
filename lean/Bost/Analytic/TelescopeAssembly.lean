module

public import Bost.Analytic.TelescopeInjective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped DirectSum Classical

namespace Bost.Analytic.Approximation

universe u v w


universe w'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableCoproducts C]
    {A : C} (T : Sequence A)
    (F : C ⥤ AddCommGrpCat.{w}) [F.Additive] [PreservesColimit (Discrete.functor T.X) F]
    (V : C ⥤ AddCommGrpCat.{w'})
    (η : ∀ B, V.obj B →+ F.obj B)
    (hn : ∀ {B D : C} (g : B ⟶ D) (a : V.obj B), η D (V.map g a) = F.map g (η B a))
    (hi : ∀ n, Function.Bijective (η (T.X n)))

include hi in
omit [Preadditive C] [F.Additive] in
theorem inverse_on_sum :
    ∃ b : F.obj (∐ T.X) →+ V.obj A,
      ∀ n (x : V.obj (T.X n)), b (F.map (Sigma.ι T.X n) (η (T.X n) x)) = V.map (T.e n) x := by
  let E := fun n => AddEquiv.ofBijective (η (T.X n)) (hi n)
  let l := fun n => (V.map (T.e n)).hom.comp (E n).symm.toAddMonoidHom
  obtain ⟨b,hb⟩ := exists_descend _ (preservedSum F T.X) l
  refine ⟨b,?_⟩
  intro n x
  rw [hb]
  exact congrArg (V.map (T.e n)) ((E n).symm_apply_apply x)

variable (b : F.obj (∐ T.X) →+ V.obj A)
    (hb : ∀ n (x : V.obj (T.X n)),
      b (F.map (Sigma.ι T.X n) (η (T.X n) x)) = V.map (T.e n) x)

include hn hi hb in
theorem inverse_shift (x : F.obj (∐ T.X)) :
    b (F.map (telescopeMap T.X T.r) x) = 0 := by
  have hd : b.comp (F.map (telescopeMap T.X T.r)).hom = 0 := by
    apply hom_ext_additive _ (preservedSum F T.X)
    intro n y
    obtain ⟨z,rfl⟩ := (hi n).2 y
    change b ((F.map (Sigma.ι T.X n) ≫ F.map (telescopeMap T.X T.r)) (η (T.X n) z)) = 0
    rw [← F.map_comp,telescopeMap,comp_sub,Category.comp_id,telescopeShift,
      Sigma.ι_comp_desc,F.map_sub,F.map_comp]
    change b (F.map (Sigma.ι T.X n) (η (T.X n) z) -
      F.map (Sigma.ι T.X (n+1)) (F.map (T.r n) (η (T.X n) z))) = 0
    rw [map_sub,hb,← hn,hb,sub_eq_zero,← ConcreteCategory.comp_apply,
      ← V.map_comp,T.comm]
  exact DFunLike.congr_fun hd x

include hn hi hb in
omit [Preadditive C] [F.Additive] in
theorem inverse_evaluate (x : F.obj (∐ T.X)) :
    η A (b x) = F.map T.evaluate x := by
  have he : (η A).comp b = (F.map T.evaluate).hom := by
    apply hom_ext_additive _ (preservedSum F T.X)
    intro n y
    obtain ⟨z,rfl⟩ := (hi n).2 y
    change η A (b (F.map (Sigma.ι T.X n) (η _ z))) =
      (F.map (Sigma.ι T.X n) ≫ F.map T.evaluate) (η _ z)
    rw [hb,hn,← F.map_comp,Sequence.evaluate,Sigma.ι_comp_desc]
  exact DFunLike.congr_fun he x

include hn hi in
theorem bijective_of_telescope
    (hv : ∀ a : V.obj A, ∃ (n : ℕ) (y : V.obj (T.X n)), V.map (T.e n) y = a)
    (hs : Function.Surjective (F.map T.evaluate))
    (hk : ∀ z : F.obj (∐ T.X), F.map T.evaluate z = 0 →
      ∃ t, F.map (telescopeMap T.X T.r) t = z) : Function.Bijective (η A) := by
  obtain ⟨b,hb⟩ := inverse_on_sum T F V η hi
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨n,y,rfl⟩ := hv a
    let z := F.map (Sigma.ι T.X n) (η _ y)
    have hz : F.map T.evaluate z = 0 := by
      rw [← inverse_evaluate T F V η hn hi b hb]
      unfold z
      rw [hb,ha]
    obtain ⟨t,ht⟩ := hk z hz
    rw [← hb,show F.map (Sigma.ι T.X n) (η _ y) = _ from ht.symm]
    exact inverse_shift T F V η hn hi b hb t
  · intro u
    obtain ⟨x,rfl⟩ := hs u
    exact ⟨b x,inverse_evaluate T F V η hn hi b hb x⟩

end Bost.Analytic.Approximation
