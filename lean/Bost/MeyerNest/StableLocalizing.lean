module

public import Bost.MeyerNest.StableTriangulated
public import Bost.MeyerNest.Localizing
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Equivalence

@[expose] public noncomputable section

namespace Bost.MeyerNest.Stable

open CategoryTheory Limits Pretriangulated ZeroObject

universe u v

variable {K : Type u} [Category.{v} K] [Preadditive K] [HasZeroObject K]
  (S : K ⥤ K) [S.Additive] [S.Full] [S.Faithful] [S.EssSurj]

instance inclZeroEssSurj : (incl S 0).EssSurj where
  mem_essImage X := by
    obtain ⟨⟨A,n⟩⟩ := X
    by_cases h : 0 ≤ n
    · refine ⟨iterObj S n.toNat A,⟨?_⟩⟩
      exact (iterIso S A n.toNat n 0 (by omega)).symm
    · have hex : ∀ k : ℕ, ∀ A : K, ∃ B : K, Nonempty (iterObj S k B ≅ A) := by
        intro k
        induction k with
        | zero => intro A; exact ⟨A,⟨Iso.refl A⟩⟩
        | succ k ih =>
          intro A
          obtain ⟨A',⟨e⟩⟩ := Functor.EssSurj.mem_essImage S A
          obtain ⟨B,⟨e'⟩⟩ := ih A'
          exact ⟨B,⟨S.mapIso e' ≪≫ e⟩⟩
      obtain ⟨B,⟨e⟩⟩ := hex (-n).toNat A
      refine ⟨B,⟨?_⟩⟩
      exact iterIso S B (-n).toNat 0 n (by omega) ≪≫ (incl S n).mapIso e

instance inclZeroEquivalence : (incl S 0).IsEquivalence where

instance [HasCountableCoproducts K] : HasCountableCoproducts (Stab S) where
  out _J _ := Adjunction.hasColimitsOfShape_of_equivalence (incl S 0).asEquivalence.inverse

variable (P : ObjectProperty K) [P.IsClosedUnderIsomorphisms]
  (hSusp : ∀ X, P (S.obj X) ↔ P X)

def liftProperty : ObjectProperty (Stab S) := fun X => ∃ (A : K) (n : ℤ), Nonempty (mk S A n ≅ X) ∧ P A

instance : (liftProperty S P).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨A,n,⟨e'⟩,h⟩ => ⟨A,n,⟨e' ≪≫ e⟩,h⟩

include hSusp in
omit [Preadditive K] [HasZeroObject K] [S.Additive] [S.Full] [S.Faithful] [S.EssSurj] [P.IsClosedUnderIsomorphisms] in
theorem liftProperty_iter (A : K) (k : ℕ) : P (iterObj S k A) ↔ P A := by
  induction k with
  | zero => rfl
  | succ k ih => exact (hSusp (iterObj S k A)).trans ih

include hSusp in
omit [HasZeroObject K] [S.EssSurj] in
theorem liftProperty_mk (A : K) (n : ℤ) : liftProperty S P (mk S A n) ↔ P A := by
  refine ⟨?_, fun h => ⟨A,n,⟨Iso.refl _⟩,h⟩⟩
  rintro ⟨B,m,⟨e⟩,hB⟩
  let k := min m n
  let a := (m-k).toNat
  let b := (n-k).toNat
  let e₁ := iterIso S B a m k (by dsimp [a,k]; omega)
  let e₂ := iterIso S A b n k (by dsimp [b,k]; omega)
  let iso := (incl S k).preimageIso (e₁.symm ≪≫ e ≪≫ e₂)
  exact (liftProperty_iter S P hSusp A b).mp (ObjectProperty.IsClosedUnderIsomorphisms.of_iso iso
    ((liftProperty_iter S P hSusp B a).mpr hB))

omit [HasZeroObject K] [S.Full] [S.Faithful] [S.EssSurj] [P.IsClosedUnderIsomorphisms] in
theorem liftProperty_shift {X : Stab S} (h : liftProperty S P X) (n : ℤ) : liftProperty S P (X⟦n⟧) := by
  obtain ⟨A,m,⟨e⟩,hP⟩ := h
  exact ⟨A,m-n,⟨(shiftFunctor (Stab S) n).mapIso e⟩,hP⟩

variable [HasCountableCoproducts K]

include hSusp in
omit [HasZeroObject K] in
theorem liftProperty_sum (hSum : ∀ (J : Type) [Countable J] (A : J → K), (∀ i, P (A i)) → P (∐ A))
    {J : Type} [Countable J] (X : J → Stab S) (hX : ∀ i, liftProperty S P (X i)) :
    liftProperty S P (∐ X) := by
  let e := (incl S 0).asEquivalence
  let A := fun i => e.inverse.obj (X i)
  let E : ∀ i, (incl S 0).obj (A i) ≅ X i := fun i => e.counitIso.app (X i)
  have hA (i : J) : P (A i) := (liftProperty_mk S P hSusp (A i) 0).mp
    (ObjectProperty.IsClosedUnderIsomorphisms.of_iso (E i).symm (hX i))
  let eSum : (∐ fun i => (incl S 0).obj (A i)) ≅ ∐ X :=
    HasColimit.isoOfNatIso (NatIso.ofComponents (fun i => E i.as) (by
      intro i j f
      have hij : i = j := Discrete.ext (Discrete.eq_of_hom f)
      subst j
      obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
      simp))
  exact ⟨∐ A,0,⟨PreservesCoproduct.iso (incl S 0) A ≪≫ eSum⟩,hSum J A hA⟩

variable (𝒞 : ConeClass S)

include hSusp in
omit [HasCountableCoproducts K] [S.EssSurj] in
theorem liftProperty_cone
    (hcone : ∀ d ∈ 𝒞.mem, P (S.obj d.B) → P d.C → P d.A)
    (T : Triangle (Stab S)) (hT : T ∈ 𝒞.pretriangulated.distinguishedTriangles)
    (h₁ : liftProperty S P T.obj₁) (h₂ : liftProperty S P T.obj₂) : liftProperty S P T.obj₃ := by
  obtain ⟨_,⟨d,hd,n,rfl⟩,⟨e⟩⟩ := hT
  have hB : P (S.obj d.B) := (liftProperty_mk S P hSusp _ _).mp
    (ObjectProperty.IsClosedUnderIsomorphisms.of_iso (Triangle.π₁.mapIso e) h₁)
  have hC : P d.C := (liftProperty_mk S P hSusp _ _).mp
    (ObjectProperty.IsClosedUnderIsomorphisms.of_iso (Triangle.π₂.mapIso e) h₂)
  exact ObjectProperty.IsClosedUnderIsomorphisms.of_iso (Triangle.π₃.mapIso e.symm)
    ((liftProperty_mk S P hSusp _ _).mpr (hcone d hd hB hC))

include hSusp in
theorem isLocalizing_liftProperty (hzero : P (0 : K))
    (hSum : ∀ (J : Type) [Countable J] (A : J → K), (∀ i, P (A i)) → P (∐ A))
    (hcone : ∀ d ∈ 𝒞.mem, P (S.obj d.B) → P d.C → P d.A) :
    letI := 𝒞.pretriangulated
    IsLocalizing (liftProperty S P) := by
  let := 𝒞.pretriangulated
  refine ⟨inferInstance,?_,fun _ _ X hX => liftProperty_sum S P hSusp hSum X hX⟩
  have hShift : (liftProperty S P).IsStableUnderShift ℤ := ⟨fun n => ⟨fun _ hX => liftProperty_shift S P hX n⟩⟩
  have hCone : (liftProperty S P).IsTriangulatedClosed₃ := ObjectProperty.IsTriangulatedClosed₃.mk'
      (fun T hT h₁ h₂ => liftProperty_cone S P hSusp 𝒞 hcone T hT h₁ h₂)
  exact {
    exists_zero := ⟨mk S 0 0, isZero_mk S (isZero_zero K) _, ⟨0, 0, ⟨Iso.refl _⟩, hzero⟩⟩
    toIsStableUnderShift := hShift
    toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.of_isTriangulatedClosed₃ }

end Bost.MeyerNest.Stable
