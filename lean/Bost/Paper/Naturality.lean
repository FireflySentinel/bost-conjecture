module

public import Bost.Criterion.Naturality
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.Paper

open KK Analytic Statement

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

structure AdditiveKKFunctor (𝕜 : Type) [RCLike 𝕜] (G : Type v) [Group G] [TopologicalSpace G] where
  obj : Obj.{u} 𝕜 G → AddCommGrpCat.{w}
  map : ∀ {X Y : Obj.{u} 𝕜 G}, X.Classes Y → (obj X ⟶ obj Y)
  map_id : ∀ {X : Obj.{u} 𝕜 G} (c : X.Cycle X),
    KasparovCycle.IsHomomorphismCycle (EquivHom.id X).toHom c.toKasparovCycle →
    map (X:=X) (Y:=X) (Quotient.mk _ c) = 𝟙 (obj X)
  map_comp : ∀ {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : Y.Cycle Z) (e : X.Cycle Z),
    KasparovCycle.IsKasparovProduct c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle →
    map (X:=X) (Y:=Z) (Quotient.mk _ e) =
      map (X:=X) (Y:=Y) (Quotient.mk _ c) ≫ map (X:=Y) (Y:=Z) (Quotient.mk _ d)
  map_add : ∀ {X Y : Obj.{u} 𝕜 G} (c d : X.Cycle Y),
    letI : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
    map (X:=X) (Y:=Y) (Quotient.mk _ (KK.Group.sumCycleC c d)) =
      map (X:=X) (Y:=Y) (Quotient.mk _ c) + map (X:=X) (Y:=Y) (Quotient.mk _ d)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def AdditiveKKFunctor.toFunctor (F : AdditiveKKFunctor.{u,v,w} 𝕜 G) :
    Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w} where
  obj := F.obj
  map {X Y} x := F.map (X:=X) (Y:=Y) x
  map_id X := F.map_id _ (Classical.choose_spec (exists_isHomomorphismCycle (EquivHom.id X)))
  map_comp {X Y Z} x y := by
    have e := Classical.choose_spec (exists_isKasparovProduct x y)
    have h := F.map_comp (X:=X) (Y:=Y) (Z:=Z) _ _ _ e.2.2
    rw [e.1, e.2.1] at h
    exact h

theorem naturality (U V : AdditiveKKFunctor.{u,v,w} 𝕜 G) (t : ∀ X, U.obj X ⟶ V.obj X)
    (h : ∀ {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) (c : X.Cycle Y),
      KasparovCycle.IsHomomorphismCycle f.toHom c.toKasparovCycle →
      U.map (X:=X) (Y:=Y) (Quotient.mk _ c) ≫ t Y = t X ≫ V.map (X:=X) (Y:=Y) (Quotient.mk _ c))
    {X Y : Obj.{u} 𝕜 G} (x : X.Classes Y) :
    U.map (X:=X) (Y:=Y) x ≫ t Y = t X ≫ V.map (X:=X) (Y:=Y) x := by
  apply Criterion.naturality (U:=U.toFunctor) (V:=V.toFunctor) t _ (A:=X) (B:=Y) x
  intro A B f
  exact h f _ (Classical.choose_spec (exists_isHomomorphismCycle f))

end Bost.Paper
