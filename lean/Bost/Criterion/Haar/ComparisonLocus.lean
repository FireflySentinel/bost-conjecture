module

public import Bost.Criterion.Haar.ConeExact
public import Bost.MeyerNest.StableLocalizing
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace Bost.Criterion.Haar

open KK MeyerNest KKCone

universe u v w

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {F R : ℤ → Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}}
    (η : ∀ j, F j ⟶ R j)

def comparisonLocus : ObjectProperty (Obj.{u} 𝕜 G) := fun A => ∀ j, IsIso ((η j).app A)

theorem comparisonLocus_iso {A B : Obj.{u} 𝕜 G} (e : A ≅ B) (h : comparisonLocus η A) : comparisonLocus η B := by
  intro j
  have := h j
  rw [show (η j).app B = (F j).map e.inv ≫ (η j).app A ≫ (R j).map e.hom from by
    rw [← (η j).naturality, ← (F j).map_comp_assoc, e.inv_hom_id, (F j).map_id, Category.id_comp]]
  infer_instance

instance : (comparisonLocus η).IsClosedUnderIsomorphisms where
  of_iso e h := comparisonLocus_iso η e h

private theorem shortExactOfHaarExact {A B C : AddCommGrpCat.{w}} {f : A ⟶ B} {g : B ⟶ C}
    (h : Exact f g) : (mk₂ f g).Exact := by
  have hz : f ≫ g = 0 := by
    ext x
    exact (h (f x)).2 ⟨x,rfl⟩
  let S := ShortComplex.mk f g hz
  have he : S.Exact := (ShortComplex.ab_exact_iff S).2 (fun x => (h x).1)
  exact he.exact_toComposableArrows

theorem comparisonLocus_sum [HasCountableCoproducts (Obj.{u} 𝕜 G)] {I : Type} [Countable I]
    (X : I → Obj.{u} 𝕜 G) (hF : ∀ j, PreservesColimit (Discrete.functor X) (F j))
    (hR : ∀ j, PreservesColimit (Discrete.functor X) (R j))
    (hX : ∀ i, comparisonLocus η (X i)) : comparisonLocus η (∐ X) := by
  intro j
  let := hF j
  let := hR j
  let u : (∐ fun i => (F j).obj (X i)) ⟶ ∐ fun i => (R j).obj (X i) :=
    Sigma.desc fun i => (η j).app (X i) ≫ Sigma.ι (fun i => (R j).obj (X i)) i
  let v : (∐ fun i => (R j).obj (X i)) ⟶ ∐ fun i => (F j).obj (X i) :=
    Sigma.desc fun i => by
      have := hX i j
      exact inv ((η j).app (X i)) ≫ Sigma.ι (fun i => (F j).obj (X i)) i
  have : IsIso u := by
    refine ⟨⟨v, ?_, ?_⟩⟩ <;> apply Sigma.hom_ext <;> intro i
    · have := hX i j
      simp [u,v]
    · have := hX i j
      simp [u,v]
  have h : sigmaComparison (F j) X ≫ (η j).app (∐ X) = u ≫ sigmaComparison (R j) X := by
    apply Sigma.hom_ext
    intro i
    simpa only [Category.assoc,ι_comp_sigmaComparison_assoc,u,Sigma.ι_comp_desc_assoc,
      ι_comp_sigmaComparison] using (η j).naturality (Sigma.ι X i)
  rw [show (η j).app (∐ X) = inv (sigmaComparison (F j) X) ≫ u ≫ sigmaComparison (R j) X from by
    rw [← h, IsIso.inv_hom_id_assoc]]
  infer_instance

variable [∀ j, (F j).Additive] [∀ j, (R j).Additive]

theorem comparisonLocus_zero {A : Obj.{u} 𝕜 G} (hA : IsZero A) : comparisonLocus η A := by
  intro j
  have hF : IsZero ((F j).obj A) := (F j).map_isZero hA
  have hR : IsZero ((R j).obj A) := (R j).map_isZero hA
  have hh : (η j).app A = (hF.iso hR).hom := hF.eq_of_src _ _
  rw [hh]
  infer_instance

private def coneTerms (U : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) {A B : Obj.{u} 𝕜 G} (f : EquivHom A B) :
    ComposableArrows AddCommGrpCat.{w} 4 :=
  mk₄ (U.map (ofHom f.susp)) (U.map (ofHom (incl f))) (U.map (ofHom (proj f))) (U.map (ofHom f))

private theorem coneTerms_exact (U : Obj.{u} 𝕜 G ⥤ AddCommGrpCat.{w}) [U.Additive]
    (hU : ConeExact U) {A B : Obj.{u} 𝕜 G} (f : EquivHom A B) : (coneTerms U f).Exact :=
  exact_of_δ₀ (shortExactOfHaarExact (susp_exact U hU f))
    (exact_of_δ₀ (shortExactOfHaarExact (fiber_exact U hU f)) (shortExactOfHaarExact (hU f)))

theorem comparisonLocus_cone (hF : ∀ j, ConeExact (F j)) (hR : ∀ j, ConeExact (R j))
    {A B : Obj.{u} 𝕜 G} (f : EquivHom A B) (hA : comparisonLocus η A) (hB : comparisonLocus η B)
    (hSA : comparisonLocus η A.susp) (hSB : comparisonLocus η B.susp) : comparisonLocus η (obj f) := by
  intro j
  let φ : coneTerms (F j) f ⟶ coneTerms (R j) f :=
    homMk₄ ((η j).app A.susp) ((η j).app B.susp) ((η j).app (obj f)) ((η j).app A) ((η j).app B)
      ((η j).naturality _) ((η j).naturality _) ((η j).naturality _) ((η j).naturality _)
  have : Epi (app' φ 0) := by change Epi ((η j).app A.susp); have := hSA j; infer_instance
  have : Mono (app' φ 4) := by change Mono ((η j).app B); have := hB j; infer_instance
  exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono (coneTerms_exact (F j) (hF j) f)
    (coneTerms_exact (R j) (hR j) f) φ inferInstance (hSB j) (hA j) inferInstance

variable (hSusp : ∀ A, comparisonLocus η A.susp ↔ comparisonLocus η A)

include hSusp in
theorem comparisonLocus_coneClass (hF : ∀ j, ConeExact (F j)) (hR : ∀ j, ConeExact (R j))
    (d : Stable.CTri (S : Obj.{u} 𝕜 G ⥤ _)) (hd : d ∈ (coneClass (𝕜 := 𝕜) (G := G)).mem)
    (hB : comparisonLocus η d.B.susp) (hC : comparisonLocus η d.C) : comparisonLocus η d.A := by
  obtain ⟨t,⟨A,B,f,rfl⟩,⟨e⟩⟩ := hd
  have h₁ : comparisonLocus η B.susp := comparisonLocus_iso η (suspension.mapIso e.β) hB
  have h₂ : comparisonLocus η (obj f) := comparisonLocus_iso η e.γ hC
  obtain ⟨r₁⟩ := rot_tri f
  obtain ⟨r₂⟩ := rot_tri (proj f)
  have h₃ : comparisonLocus η (obj (proj f)) := comparisonLocus_iso η r₁.γ h₁
  have h₄ : comparisonLocus η (obj (proj (proj f))) := comparisonLocus_cone η hF hR
    (proj (proj f)) h₃ h₂ ((hSusp _).2 h₃) ((hSusp _).2 h₂)
  have h₅ : comparisonLocus η A.susp := comparisonLocus_iso η r₂.γ.symm h₄
  exact comparisonLocus_iso η e.α.symm ((hSusp A).1 h₅)

end Bost.Criterion.Haar
