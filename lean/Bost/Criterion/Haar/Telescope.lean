module

public import Bost.Analytic.TelescopeAssembly
public import Bost.Criterion.Haar.ShiftCofiber
public import Bost.KK.Orbit.Telescope

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {X Y : Obj.{u} 𝕜 G}

open KKCone Analytic.Approximation KK.Orbit

variable {F L : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}} [F.Additive]
    (hF : ConeExact F)
    (i : ∀ A, F.obj (S.obj A) ⟶ L.obj A)
    (hi : ∀ A, Function.Bijective (i A))
    (hn : ∀ {A B : Obj.{u} 𝕜 G} (a : A ⟶ B), F.map (S.map a) ≫ i B = i A ≫ L.map a)
    (hw : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B), StageEquivalence f → IsIso (L.map f))
    (T : Sequence X) [PreservesColimit (Discrete.functor T.X) F]
    (hs : ∀ U : CompactOpenStage G, ∃ m, T.SplitAfter (restrictions U) m)

include hF hi hn hw hs in
theorem exact_evaluate :
    Function.Surjective (L.map T.evaluate) ∧
      Exact (L.map (telescopeMap T.X T.r)) (L.map T.evaluate) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization (telescopeMap T.X T.r)
  let B := suspension.objPreimage (KKCone.obj r.η)
  let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
  obtain ⟨g,f,hgf,hf,hg⟩ := telescope_factor T r e hs
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp (hw f hf)
  have ht := telescope_injective F T.X T.r
  rw [← hgf,L.map_comp]
  refine ⟨hb.2.comp (shifted_surjective hF i hi hn r e g hg ht),?_⟩
  intro x
  rw [ConcreteCategory.comp_apply,map_eq_zero_iff _ hb.1]
  exact shifted_exact hF i hi hn r e g hg x


include hF hi hn in
theorem exact_evaluate_compact
    (hwc : ∀ {A B : Obj.{u} 𝕜 G} (f : A ⟶ B), WeakMap f → IsIso (L.map f))
    (hc : ∀ (K : Subgroup G) (hK : IsCompact (K : Set G)),
      letI : LocallyCompactSpace K := hK.isClosed.locallyCompactSpace
      ∃ m, T.SplitAfter (res K) m) :
    Function.Surjective (L.map T.evaluate) ∧
      Exact (L.map (telescopeMap T.X T.r)) (L.map T.evaluate) := by
  obtain ⟨r⟩ := nonempty_skandalisFactorization (telescopeMap T.X T.r)
  let B := suspension.objPreimage (KKCone.obj r.η)
  let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
  obtain ⟨g,f,hgf,hf,hg⟩ := telescope_factor_compact T r e hc
  have hb := (ConcreteCategory.isIso_iff_bijective _).mp (hwc f hf)
  have ht := telescope_injective F T.X T.r
  rw [← hgf,L.map_comp]
  refine ⟨hb.2.comp (shifted_surjective hF i hi hn r e g hg ht),?_⟩
  intro x
  rw [ConcreteCategory.comp_apply,map_eq_zero_iff _ hb.1]
  exact shifted_exact hF i hi hn r e g hg x


end Bost.Criterion.Haar
