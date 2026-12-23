module

public import Bost.Criterion.Haar.CofiberExact
public import Bost.Criterion.Haar.SuspensionIso

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KKCone

variable {Z : Obj.{u} 𝕜 G}
    {F L : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}} [F.Additive]
    (hF : ConeExact F)
    (i : ∀ A, F.obj (S.obj A) ⟶ L.obj A)
    (hi : ∀ A, Function.Bijective (i A))
    (hn : ∀ {A B : Obj.{u} 𝕜 G} (a : A ⟶ B), F.map (S.map a) ≫ i B = i A ≫ L.map a)
    {d : X ⟶ Y} (r : SkandalisFactorization d)
    (e : S.obj Z ≅ obj r.η) (g : Y ⟶ Z)
    (hg : S.map g = ofHom (incl r.η) ≫ e.inv)

include hF hi hn hg in
theorem shifted_surjective (hd : Function.Injective (F.map d)) :
    Function.Surjective (L.map g) := by
  intro z
  obtain ⟨y,rfl⟩ := (hi Z).2 z
  obtain ⟨x,rfl⟩ := cofiber_surjective F hF r e g hg hd y
  exact ⟨i Y x,(ConcreteCategory.congr_hom (hn g) x).symm⟩

include hF hi hn hg in
theorem shifted_exact : Exact (L.map d) (L.map g) := by
  intro u
  obtain ⟨y,rfl⟩ := (hi Y).2 u
  have h := cofiber_exact F hF r e g hg y
  have hy : i Z (F.map (S.map g) y) = L.map g (i Y y) :=
    ConcreteCategory.congr_hom (hn g) y
  rw [← hy, map_eq_zero_iff _ (hi Z).1,h]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨i X x,(ConcreteCategory.congr_hom (hn d) x).symm.trans (congrArg (i Y) hx)⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := (hi X).2 z
    exact ⟨x,(hi Y).1 ((ConcreteCategory.congr_hom (hn d) x).trans hz)⟩


end Bost.Criterion.Haar
