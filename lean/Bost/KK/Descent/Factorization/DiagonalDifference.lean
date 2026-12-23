module

public import Bost.KK.Descent.Factorization.CycleFactor
public import Bost.KK.Descent.Factorization.Matrix2Morita

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace Bost.KK.Factorization

open Analytic Statement RealCStar KK.Group Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local instance differenceCoefficientCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

theorem matrixUnit_self (i : Fin 2) (a : X.alg.carrier) :
    matrixUnit (X := X) i i a = (Matrix2.corner X i).toHom a := by
  apply Matrix2.entry_ext
  intro m n
  rw [entry_matrixUnit]
  apply Matrix2.selfLeft_injective X
  rw [Matrix2.selfLeft_entry]
  ext b
  rw [selfLeft_apply, Matrix2.entryOp_apply]
  change _ = Matrix2.vectorOut X m (Matrix2.vectorIn X i
    (a * Matrix2.vectorOut X i (Matrix2.vectorIn X n b)))
  rw [Matrix2.out_in,Matrix2.out_in]
  by_cases hm : m = i
  · subst m
    by_cases hn : n = i
    · subst n
      simp
    · simp [hn,Ne.symm hn]
  · simp [hm]

local instance differenceModuleStrong : c.E.StronglyContinuous := c.continuous_module
local instance differenceModuleSeparable : SeparableSpace c.E.hilbert.V := moduleSeparable c

set_option backward.isDefEq.respectTransparency false

section

variable {D E : Type*} [NonUnitalRing D] [NonUnitalRing E] [StarRing D] [StarRing E]
  [Module 𝕜 D] [Module 𝕜 E] [IsScalarTower 𝕜 D D] [IsScalarTower 𝕜 E E]
  [SMulCommClass 𝕜 D D] [SMulCommClass 𝕜 E E]
  (S : NonUnitalStarSubalgebra 𝕜 (D × E)) (T : NonUnitalStarSubalgebra 𝕜 E)

def graphFirst : S →⋆ₙₐ[𝕜] D where
  toFun a := a.val.1
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def graphSecond (h : ∀ t : T, ((0 : D),t.val) ∈ S) : T →⋆ₙₐ[𝕜] S where
  toFun t := ⟨(0,t.val), h t⟩
  map_zero' := rfl
  map_add' _ _ := Subtype.ext (Prod.ext (zero_add _).symm rfl)
  map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl)
  map_mul' _ _ := Subtype.ext (Prod.ext (zero_mul _).symm rfl)
  map_star' _ := Subtype.ext (Prod.ext (star_zero _).symm rfl)

omit [StarRing D] in
theorem graphSecond_action (φ : D ≃+* D) : (0 : D) = φ 0 :=
  (map_zero φ).symm

end

def cycleProjection : EquivHom (cycleObject c hc) (Matrix2.obj X) where
  toHom := graphFirst (cycleAlgebra c hc)
  equivariant _ _ := rfl

theorem cycleDiag_projection (i : Fin 2) :
    (cycleDiag c hc i).comp (cycleProjection c hc) = Matrix2.corner X i :=
  EquivHom.ext (matrixUnit_self (X := X) i)

theorem cycleCorner_projection :
    (cycleCorner c hc).cornerInclusion.comp (cycleProjection c hc) =
    (cycleCornerQuotient c hc).comp (Matrix2.corner X 0) := by
  refine EquivHom.ext fun z => ?_
  exact (Matrix2.entry_ext X (T := z.val.val.1)
    (U := matrixUnit 0 0 (Matrix2.entry X z.val.val.1 0 0)) fun i j =>
      (cornerEntry_eq c hc z i j).trans (entry_matrixUnit 0 0 i j _).symm).trans
    (matrixUnit_self (X := X) 0 _)

def cycleCompactGraph :
    EquivHom (compactObj s.cornerData.E) (cycleObject c hc) where
  toHom := graphSecond (cycleAlgebra c hc) (compact c.E) (fun T => (compactGraph c hc T).property)
  equivariant g _ := Subtype.ext (Prod.ext (graphSecond_action ((Matrix2.obj X).alg.action g)) rfl)

theorem cycleKernel_graph :
    (cycleKernelCompact c hc s).comp (cycleCompactGraph c hc s) =
    (Kernel.incl (cycleCornerQuotient c hc)).comp (cycleCorner c hc).cornerInclusion := by
  exact EquivHom.ext fun a => Subtype.ext (Prod.ext (cycleKernel_matrix_zero c hc a).symm rfl)

private theorem difference_retract {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    {S T A L J M Q : 𝒞} (D : S ⟶ L) (b : L ⟶ T) (j : A ⟶ L) (p : A ⟶ S)
    (σ : S ⟶ A) (i : J ⟶ A) (r : A ⟶ J) (k : J ⟶ Q) (m : T ⟶ Q)
    (u : Q ⟶ L) (π : L ⟶ M) (q : S ⟶ M) [IsIso j] [IsIso m] [Mono q]
    (hD : D ≫ π = 0) (hp : j ≫ π = p ≫ q) (hr : r ≫ i = 𝟙 A - p ≫ σ)
    (hk : k ≫ u = i ≫ j) (hb : i ≫ j ≫ b = k ≫ inv m) :
    D ≫ b ≫ m ≫ u = D := by
  have hd : (D ≫ inv j) ≫ p = 0 := by
    apply (cancel_mono q).mp
    rw [Category.assoc, ← hp, Category.assoc, IsIso.inv_hom_id_assoc, hD, zero_comp]
  have hw : (D ≫ inv j) ≫ r ≫ i ≫ j = D := by
    rw [← Category.assoc r, hr, ← Category.assoc, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc _ p, hd, zero_comp, sub_zero, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  have hz : i ≫ j ≫ b ≫ m ≫ u = i ≫ j := by
    rw [← Category.assoc j b, ← Category.assoc i (j ≫ b), hb, Category.assoc,
      IsIso.inv_hom_id_assoc, hk]
  calc
    _ = ((D ≫ inv j) ≫ r ≫ i ≫ j) ≫ b ≫ m ≫ u := by rw [hw]
    _ = (D ≫ inv j) ≫ r ≫ i ≫ j := by rw [Category.assoc (D ≫ inv j), Category.assoc r, Category.assoc i, hz]
    _ = D := hw

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local notation "j₀" => CornerMultiplier.cornerInclusion (cycleCorner c hc)
local notation "p₀" => cycleCornerQuotient c hc
local notation "σ₀" => cycleCornerSplit c hc
local notation "ℓ₀" => cls (comparisonCycle c hc)
local notation "m₀" => s.cornerData.corner
local notation "k₀" => cycleKernelCompact c hc s
local notation "D₀" => (ofHom (cycleDiag c hc 0) - ofHom (cycleDiag c hc 1))

theorem diagonal_difference :
    cls c ≫ ofHom m₀ ≫ ofHom (cycleCompactGraph c hc s) = D₀ := by
  have : IsIso (ofHom j₀) := (cycleCorner c hc).cornerInclusion_isIso (cycleCorner_full c hc s)
  have : IsIso (ofHom m₀) := s.cornerData.corner_isIso
  have : IsIso (ofHom (Matrix2.corner X 0)) := Matrix2.corner_isIso X 0
  have hdiff : D₀ ≫ ℓ₀ = cls c := by
    rw [Preadditive.sub_comp, comparisonZero_class c hc, comparisonOne_class c hc, zero_sub, neg_neg]
  rw [← hdiff, Category.assoc]
  refine difference_retract D₀ ℓ₀ (ofHom j₀) (ofHom p₀) (ofHom σ₀) (ofHom (Kernel.incl p₀))
    (Kernel.splitRetract p₀ σ₀ (cycleCornerQuotient_split c hc)) (ofHom k₀) (ofHom m₀)
    (ofHom (cycleCompactGraph c hc s)) (ofHom (cycleProjection c hc)) (ofHom (Matrix2.corner X 0))
    ?_ ?_ (Kernel.splitRetract_incl p₀ σ₀ (cycleCornerQuotient_split c hc)) ?_ ?_
  · rw [Preadditive.sub_comp, ← ofHom_comp, ← ofHom_comp, cycleDiag_projection, cycleDiag_projection,
      Matrix2.corner_eq, sub_self]
  · rw [← ofHom_comp, ← ofHom_comp, cycleCorner_projection]
  · rw [← ofHom_comp, ← ofHom_comp, cycleKernel_graph]
  · have hm : cls (s.cornerData.moritaCycle) = inv (ofHom m₀) :=
      (cancel_epi (ofHom m₀)).mp
        (s.cornerData.morita_left_inverse.trans (IsIso.hom_inv_id _).symm)
    rw [← Category.assoc, ← ofHom_comp, comparisonKernel_class c hc s, hm]

theorem exists_hom_difference (a : X ⟶ Y) :
    ∃ (Z : Obj.{u} 𝕜 G) (f g : EquivHom X Z) (b : Y ⟶ Z) (d : Z ⟶ Y),
      a ≫ b = ofHom f - ofHom g ∧ (ofHom f - ofHom g) ≫ d = a := by
  obtain ⟨z,rfl⟩ := cls_surjective a
  let e := Uniqueness.saCycle z
  have he : cls z = cls e :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨Uniqueness.saOperatorHomotopy z⟩)
  let c' := addEvenStandard e
  have hc' : Uniqueness.IsSA c' := addEvenStandard_SA e (Uniqueness.saCycle_isSA z)
  rw [he, ← addEvenStandard_class e]
  refine ⟨cycleObject c' hc',cycleDiag c' hc' 0,cycleDiag c' hc' 1,_,
    cls (comparisonCycle c' hc'),diagonal_difference c' hc' (addedEvenStandard e),?_⟩
  rw [Preadditive.sub_comp,comparisonZero_class c' hc',comparisonOne_class c' hc',zero_sub,neg_neg]

end Bost.KK.Factorization
