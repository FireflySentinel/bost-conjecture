module

public import Bost.Criterion.Haar.LocalizingComparison
public import Bost.Criterion.Haar.FiniteAssembly
public import Bost.MeyerNest.ClosedInductionLocalizing
public import Mathlib.Algebra.Category.Grp.Ulift

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MeasureTheory MeasureTheory.Measure

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement KK MeyerNest

universe u v w w'

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]

local instance localizingBijectivePretriangulated :
    Pretriangulated (Stable.Stab (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G)) :=
  (KKCone.coneClass (𝕜 := ℂ) (G := G)).pretriangulated

private theorem iterate_additive (n : ℕ) :
    (functorIterate (suspension : Obj.{max u v} ℂ G ⥤ _) n).Additive := by
  induction n with
  | zero => rw [functorIterate]; infer_instance
  | succ n ih => rw [functorIterate]; infer_instance

private theorem iterate_preservesColimits (I : Type) (n : ℕ) :
    PreservesColimitsOfShape (Discrete I)
      (functorIterate (suspension : Obj.{max u v} ℂ G ⥤ _) n) := by
  induction n with
  | zero => rw [functorIterate]; infer_instance
  | succ n ih =>
    have : (suspension : Obj.{max u v} ℂ G ⥤ _).IsEquivalence := {}
    rw [functorIterate]
    infer_instance

private theorem coneExact_ulift {F : Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{w}}
    (h : ConeExact F) : ConeExact (F ⋙ AddCommGrpCat.uliftFunctor.{w', w}) := by
  intro A B g x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (h g x.down).mp (congrArg ULift.down hx)
    exact ⟨⟨y⟩, congrArg ULift.up hy⟩
  · rintro ⟨y, rfl⟩
    exact congrArg ULift.up ((h g _).mpr ⟨y.down, rfl⟩)

theorem bijective_of_compactInducedLocalizing
    {V : Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{max w w'}}
    {W : Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{w}} [V.Additive] [W.Additive]
    (η : ∀ A, V.obj A →+ W.obj A)
    (hn : ∀ {A B : Obj.{max u v} ℂ G} (f : A ⟶ B) (x : V.obj A),
      η B (V.map f x) = W.map f (η A x))
    (hV : ConeExact V) (hW : ConeExact W)
    (hsV : ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G),
      PreservesColimit (Discrete.functor X) V)
    (hsW : ∀ (I : Type) [Countable I] (X : I → Obj.{max u v} ℂ G),
      PreservesColimit (Discrete.functor X) W)
    (hCI : ∀ (L : Subgroup G) (hL : IsCompact (L : Set G)) (B : Obj.{max u v} ℂ L),
      letI := hL.isClosed
      Function.Bijective (η (B.ind L)))
    (P : Obj.{max u v} ℂ G)
    (hP : compactInducedComplexLocalizing.{u,v} (Stable.mk KK.suspension P 0)) :
    Function.Bijective (η P) := by
  let I (n : ℕ) := functorIterate (suspension : Obj.{max u v} ℂ G ⥤ _) n
  let F : ℤ → (Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{max w w'}) :=
    fun j => I j.toNat ⋙ V
  let R : ℤ → (Obj.{max u v} ℂ G ⥤ AddCommGrpCat.{max w w'}) :=
    fun j => I j.toNat ⋙ W ⋙ AddCommGrpCat.uliftFunctor.{w', w}
  let a : V ⟶ W ⋙ AddCommGrpCat.uliftFunctor.{w', w} :=
    { app := fun A => AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp (η A))
      naturality := fun A B f => by
        ext x
        exact congrArg ULift.up (hn f x) }
  let θ : ∀ j, F j ⟶ R j := fun j => Functor.whiskerLeft (I j.toNat) a
  have (j : ℤ) : (F j).Additive := by
    have := iterate_additive.{u,v} (G := G) j.toNat
    exact inferInstanceAs (I j.toNat ⋙ V).Additive
  have (j : ℤ) : (R j).Additive := by
    have := iterate_additive.{u,v} (G := G) j.toNat
    exact inferInstanceAs (I j.toNat ⋙ W ⋙ AddCommGrpCat.uliftFunctor.{w', w}).Additive
  have hbij (A : Obj.{max u v} ℂ G) : IsIso (a.app A) ↔ Function.Bijective (η A) := by
    refine (ConcreteCategory.isIso_iff_bijective _).trans ?_
    exact ⟨fun h => (Function.Bijective.of_comp_iff' AddEquiv.ulift.symm.bijective _).mp h,
      fun h => AddEquiv.ulift.symm.bijective.comp h⟩
  have hlocus (A : Obj.{max u v} ℂ G) :
      comparisonLocus θ A ↔ IsAssemblyIso η A := by
    constructor
    · intro h n
      have h' := h (n : ℤ)
      change IsIso (a.app ((I (n : ℤ).toNat).obj A)) at h'
      rw [Int.toNat_natCast] at h'
      exact (hbij _).mp h'
    · intro h j
      exact (hbij _).mpr (h j.toNat)
  have hSusp (A : Obj.{max u v} ℂ G) : comparisonLocus θ A.susp ↔ comparisonLocus θ A := by
    rw [hlocus, hlocus]
    exact ⟨iso_of_suspended η hn, fun h n => h (n+1)⟩
  have hexact (j : ℤ) : ConeExact (F j) := ConeExact.iterate (V := V) @hV j.toNat
  have hu : ConeExact (W ⋙ AddCommGrpCat.uliftFunctor.{w', w}) := by
    intro A B g
    exact coneExact_ulift.{u,v,w,w'} hW g
  have hexact' (j : ℤ) : ConeExact (R j) :=
    ConeExact.iterate (V := W ⋙ AddCommGrpCat.uliftFunctor.{w', w}) @hu j.toNat
  have hsumlocus (J : Type) [Countable J] (A : J → Obj.{max u v} ℂ G)
      (h : ∀ i, comparisonLocus θ (A i)) : comparisonLocus θ (∐ A) := by
    refine comparisonLocus_sum θ A (fun j => ?_) (fun j => ?_) h
    · have := iterate_preservesColimits.{u,v} (G := G) J j.toNat
      have : PreservesColimit (Discrete.functor ((I j.toNat).obj ∘ A)) V := hsV J _
      have : PreservesColimit (Discrete.functor A ⋙ I j.toNat) V :=
        preservesColimit_of_iso_diagram V (Discrete.compNatIsoDiscrete A (I j.toNat)).symm
      exact inferInstanceAs (PreservesColimit (Discrete.functor A) (I j.toNat ⋙ V))
    · have := iterate_preservesColimits.{u,v} (G := G) J j.toNat
      have : PreservesColimit (Discrete.functor ((I j.toNat).obj ∘ A)) W := hsW J _
      have : PreservesColimit (Discrete.functor A ⋙ I j.toNat) W :=
        preservesColimit_of_iso_diagram W (Discrete.compNatIsoDiscrete A (I j.toNat)).symm
      exact inferInstanceAs (PreservesColimit (Discrete.functor A)
        (I j.toNat ⋙ W ⋙ AddCommGrpCat.uliftFunctor.{w', w}))
  have hloc : IsLocalizing (Stable.liftProperty
      (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G) (comparisonLocus θ)) :=
    Stable.isLocalizing_liftProperty _ (comparisonLocus θ) hSusp
      (KKCone.coneClass (𝕜 := ℂ) (G := G)) (comparisonLocus_zero θ (isZero_zero _))
      hsumlocus (comparisonLocus_coneClass θ hSusp hexact hexact')
  have hGen : compactInducedComplex.{u,v} ≤ Stable.liftProperty
      (KK.suspension : Obj.{max u v} ℂ G ⥤ Obj.{max u v} ℂ G) (comparisonLocus θ) := by
    rintro Z ⟨L,hL,B,⟨f⟩⟩
    let : IsClosed (L : Set G) := hL.isClosed
    let : LocallyCompactSpace L := hL.isClosed.locallyCompactSpace
    let : MeasurableSpace L := borel L
    let : BorelSpace L := ⟨rfl⟩
    have hInd (n : ℕ) : ∀ B : Obj.{max u v} ℂ L,
        Function.Bijective (η ((I n).obj (B.ind L))) := by
      induction n with
      | zero => exact fun B => hCI L hL B
      | succ n ih =>
        intro B
        exact bijective_iso η hn
          ((I n).mapIso (ClosedInduction.indSuspIso L (Measure.haar : Measure L) B)) (ih B.susp)
    exact ⟨B.ind L,0,⟨f⟩,(hlocus _).mpr fun n => hInd n B⟩
  have h := localizingClosure_le hloc hGen _ hP
  exact (hlocus P).mp ((Stable.liftProperty_mk _ (comparisonLocus θ) hSusp P 0).mp h) 0

end Bost.Criterion.Haar
