module

public import Bost.MeyerNest.Functor

@[expose] public section

namespace Bost.MeyerNest

open CategoryTheory Category Limits Pretriangulated ZeroObject

universe w v u v' u' v'' u''

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCountableCoproducts C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasCountableCoproducts D]

def zeroUnder {κ : Type w} {T : κ → Type u''} [∀ K, Category.{v''} (T K)]
    (res : ∀ K, C ⥤ T K) : ObjectProperty C :=
  fun X => ∀ K, IsZero ((res K).obj X)

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    [HasCountableCoproducts C] [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
    [Pretriangulated D] [HasCountableCoproducts D] in
omit [HasShift C ℤ] [Preadditive C] [HasShift D ℤ] [Preadditive D] in
theorem zeroUnder_map {κ : Type w} {T T' : κ → Type u''} [∀ K, Category.{v''} (T K)]
    [∀ K, Category.{v''} (T' K)] [∀ K, HasZeroMorphisms (T K)] [∀ K, HasZeroMorphisms (T' K)]
    (res : ∀ K, C ⥤ T K) (res' : ∀ K, D ⥤ T' K) (c : C ⥤ D) (cK : ∀ K, T K ⥤ T' K)
    [∀ K, (cK K).PreservesZeroMorphisms]
    (comm : ∀ K X, Nonempty ((res' K).obj (c.obj X) ≅ (cK K).obj ((res K).obj X)))
    {N : C} (hN : zeroUnder res N) : zeroUnder res' (c.obj N) := fun K => by
  obtain ⟨e⟩ := comm K N
  exact ((cK K).map_isZero (hN K)).of_iso e

theorem map_localizingClosure_of_comm (c : C ⥤ D) [c.CommShift ℤ] [c.IsTriangulated]
    (hc : PreservesCountableCoproducts c) {CI : ObjectProperty C} {CI' : ObjectProperty D}
    (hCI : ∀ X, CI X → CI' (c.obj X)) {X : C} (hX : localizingClosure CI X) :
    localizingClosure CI' (c.obj X) :=
  map_localizingClosure c hc (fun Y hY => le_localizingClosure CI' _ (hCI Y hY)) hX

theorem map_dirac_triangle (c : C ⥤ D) [c.CommShift ℤ] [c.IsTriangulated]
    (hc : PreservesCountableCoproducts c) {CI WC : ObjectProperty C}
    {CI' WC' : ObjectProperty D} (hCI : ∀ X, CI X → CI' (c.obj X))
    (hWC : ∀ X, WC X → WC' (c.obj X)) {P A N : C} (D₀ : P ⟶ A) (u : A ⟶ N)
    (w : N ⟶ P⟦(1 : ℤ)⟧) (hT : Triangle.mk D₀ u w ∈ distTriang C)
    (hP : localizingClosure CI P) (hN : WC N) :
    c.mapTriangle.obj (Triangle.mk D₀ u w) ∈ distTriang D ∧
      localizingClosure CI' (c.obj P) ∧ WC' (c.obj N) :=
  ⟨c.map_distinguished _ hT, map_localizingClosure_of_comm c hc hCI hP, hWC N hN⟩

end Bost.MeyerNest
