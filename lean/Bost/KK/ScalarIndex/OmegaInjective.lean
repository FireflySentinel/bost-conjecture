module

public import Bost.KK.ScalarIndex.Omega
public import Bost.KK.ScalarIndex.FreeMatrix
public import Bost.KK.ScalarIndex.NormalizedZero
public import Bost.KK.ScalarIndex.ProjectionDifferenceClass
public import Bost.KK.ScalarIndex.IdempotentCancellation
public import Bost.KK.Descent.Factorization.DiagonalDifference

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup

open CategoryTheory TopologicalSpace Bost.TopK WithLp
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement Criterion.Universal Factorization

universe u

private abbrev omegaScalar : Obj.{u} ℂ singletonGroup := scalarObj.{u,0} ℂ singletonGroup

local notation "S" => omegaScalar

private theorem idealCategory_cancel {C : Type*} [Category C] [Preadditive C] {A B D : C} (x y : A ⟶ B)
    (c : B ⟶ D) (m : D ⟶ B) (h : c ≫ m = 𝟙 B) : (x ≫ c - y ≫ c) ≫ m = x - y := by
  rw [Preadditive.sub_comp,Category.assoc,Category.assoc,h,Category.comp_id,Category.comp_id]

section IdealProjections

variable (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B]

local notation "X" => trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) B
local notation "U" => BanachUnitization ℂ B
local notation "ι" => Fin 1
local notation "H" => freeModule (𝕜 := ℂ) B ι
local notation "K" => freeCompactObj (𝕜 := ℂ) (G := singletonGroup) B ι

private def idealMatrix (a : B) : Matrix ι ι (Unitization ℂ B) := matrixInclude B ι (Matrix.single 0 0 a)

omit [CStarRing B] [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B] in
private theorem idealMatrix_idem (a : B) (ha : a*a=a) : idealMatrix B a*idealMatrix B a=idealMatrix B a := by
  change (Matrix.single (0 : ι) (0 : ι) a).map (Unitization.inrNonUnitalStarAlgHom ℂ B) *
    (Matrix.single (0 : ι) (0 : ι) a).map (Unitization.inrNonUnitalStarAlgHom ℂ B) = _
  rw [← Matrix.map_mul,Matrix.single_mul_single_same,ha]
  rfl

omit [CStarRing B] [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B] in
private theorem idealMatrix_star (a : B) (ha : star a=a) : star (idealMatrix B a)=idealMatrix B a := by
  apply Matrix.ext
  intro i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  simp only [idealMatrix,matrixInclude,Matrix.star_apply,Matrix.map_apply,
    Matrix.single_apply_same,← map_star,ha]

private theorem idealMatrix_projection (a : B) (ha : a*a=a) (hs : star a=a) :
    matrixProjection B ι (idealMatrix B a)=(compactOfMatrix (G := singletonGroup) B ι (Matrix.single 0 0 a)).val :=
  matrixProjection_eq_self B ι (idealMatrix B a) (idealMatrix_idem B a ha) (idealMatrix_star B a hs)

private theorem idealMatrix_projection_compact (a : B) (ha : a*a=a) (hs : star a=a) :
    (matrixProjection B ι (idealMatrix B a)).val ∈ (H).compactOperators := by
  rw [idealMatrix_projection B a ha hs]
  exact (compactOfMatrix (G := singletonGroup) B ι (Matrix.single 0 0 a)).property

omit [StarRing B] [CStarRing B] [StarModule ℂ B] [CompleteSpace B] [Fact (IsCStar ℂ B)] [SeparableSpace B] in
private theorem idealMatrix_quotient (p : B) (hp : p*p=p) :
    onMatrix (scalarQuotient ℂ (I := B)) (idealMatrixIdempotent p hp).val = 0 := by
  apply Matrix.ext
  intro i j
  change scalarQuotient ℂ (I := B) (includeIdeal ℂ p) = 0
  exact scalarQuotient_includeIdeal ℂ p

omit [CStarRing B] [StarModule ℂ B] [CompleteSpace B] [Fact (IsCStar ℂ B)] [SeparableSpace B] in
private theorem idealMatrix_raw (p : B) (hp : p*p=p) :
    (idealMatrixIdempotent p hp).val.map (unitizationAlgEquiv ℂ) = idealMatrix B p := by
  apply Matrix.ext
  intro i j
  have hi : i=0 := Subsingleton.elim _ _
  have hj : j=0 := Subsingleton.elim _ _
  subst i
  subst j
  change (unitizationAlgEquiv ℂ) (includeIdeal ℂ p) =
    (Unitization.inrNonUnitalStarAlgHom ℂ B) (Matrix.single (0 : ι) 0 p 0 0)
  rw [Matrix.single_apply_same]
  rfl

private theorem idealMatrix_relative_class (p q : B) (hp : p*p=p) (hq : q*q=q)
    (hps : star p=p) (hqs : star q=q) :
    relativeProjectionKK (G := singletonGroup) B ι (idealMatrix B p) (idealMatrix B q)
      (idealMatrix_idem B p hp) (idealMatrix_idem B q hq) (fun _ _ => rfl) =
      ofHom (scalarProjectionHom X p hp hps) - ofHom (scalarProjectionHom X q hq hqs) := by
  let D := freeCorner (𝕜 := ℂ) (G := singletonGroup) B ι 0
  let P := matrixProjection B ι (idealMatrix B p)
  let Q := matrixProjection B ι (idealMatrix B q)
  have hP := matrixProjection_idem B ι (idealMatrix B p) (idealMatrix_idem B p hp)
  have hQ := matrixProjection_idem B ι (idealMatrix B q) (idealMatrix_idem B q hq)
  have hsP := matrixProjection_star B ι (idealMatrix B p) (idealMatrix_idem B p hp)
  have hsQ := matrixProjection_star B ι (idealMatrix B q) (idealMatrix_idem B q hq)
  have hcP := idealMatrix_projection_compact B p hp hps
  have hcQ := idealMatrix_projection_compact B q hq hqs
  have h := freeProjectionPair_class (𝕜 := ℂ) (G := singletonGroup) B ι P hP hsP hcP Q hQ hsQ hcQ 0
  have he (a : B) (ha : a*a=a) (hs : star a=a) :
      freeProjectionHom (G := singletonGroup) B ι (matrixProjection B ι (idealMatrix B a))
          (matrixProjection_idem B ι _ (idealMatrix_idem B a ha))
          (matrixProjection_star B ι _ (idealMatrix_idem B a ha))
          (idealMatrix_projection_compact B a ha hs) =
        (scalarProjectionHom X a ha hs).comp D.corner := by
    apply EquivHom.ext
    intro z
    have hv : D.corner.toHom a =
        compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) B ι (Matrix.single 0 0 a) := by
      exact (compactOfMatrix_single (𝕜 := ℂ) (G := singletonGroup) B ι 0 a).symm.trans
        (congrArg (compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) B ι) (by congr!))
    apply Subtype.ext
    change scalarDown ℂ singletonGroup z • matrixProjection B ι (idealMatrix B a) =
      (D.corner.toHom (scalarDown ℂ singletonGroup z • a)).val
    exact ((congrArg Subtype.val (map_smul D.corner.toHom (scalarDown ℂ singletonGroup z) a)).trans
      (congrArg (fun y : HilbertModule.adjointable (H) => scalarDown ℂ singletonGroup z • y)
        ((congrArg Subtype.val hv).trans (idealMatrix_projection B a ha hs).symm))).symm
  change cls (freeProjectionPairCycle (G := singletonGroup) B ι P hP hsP hcP Q hQ hsQ hcQ) = _
  have hk (u : EquivHom S X) : ofHom (u.comp D.corner) = ofHom u ≫ ofHom D.corner := ofHom_comp u D.corner
  exact h.trans ((congrArg₂ (fun x y => (x - y) ≫ cls D.moritaCycle)
    ((congrArg ofHom (he p hp hps)).trans (hk _)) ((congrArg ofHom (he q hq hqs)).trans (hk _))).trans
      (idealCategory_cancel _ _ _ _ D.morita_left_inverse))

private theorem idealRelative_congr (a b a' b' : Matrix ι ι (Unitization ℂ B)) (ha : a*a=a) (hb : b*b=b)
    (ha' : a'*a'=a') (hb' : b'*b'=b') (h : ∀ i j,(a i j).fst=(b i j).fst)
    (h' : ∀ i j,(a' i j).fst=(b' i j).fst) (e₁ : a=a') (e₂ : b=b') :
    relativeProjectionKK (G := singletonGroup) B ι a b ha hb h =
      relativeProjectionKK (G := singletonGroup) B ι a' b' ha' hb' h' := by
  subst a'
  subst b'
  rfl

theorem scalarProjectionHom_class_eq (p q : B) (hp : p*p=p) (hq : q*q=q)
    (hps : star p=p) (hqs : star q=q)
    (h : idealIdempotentKZero (𝕜 := ℂ) p hp = idealIdempotentKZero q hq) :
    ofHom (scalarProjectionHom X p hp hps)=ofHom (scalarProjectionHom X q hq hqs) := by
  let P := idealMatrixIdempotent (𝕜 := ℂ) p hp
  let Q := idealMatrixIdempotent (𝕜 := ℂ) q hq
  have hPQ : onMatrix (scalarQuotient ℂ (I := B)) P.val=onMatrix (scalarQuotient ℂ (I := B)) Q.val :=
    (idealMatrix_quotient B p hp).trans (idealMatrix_quotient B q hq).symm
  have hn := pairDifference_normalized B P Q hPQ
  have hz := normalizedProjectionKK_stablyNull (G := singletonGroup) B (pairDifference P Q) hn
    (idealIdempotentDifference_null p q hp hq h)
  have hc := normalizedProjectionKK_difference (G := singletonGroup) B P Q hPQ
  have h₀ := hc.symm.trans hz
  have h₁ := (idealRelative_congr B _ _ _ _ _ _ (idealMatrix_idem B p hp) (idealMatrix_idem B q hq) _
    (fun _ _ => rfl) (idealMatrix_raw B p hp) (idealMatrix_raw B q hq)).symm.trans h₀
  exact sub_eq_zero.mp ((idealMatrix_relative_class B p q hp hq hps hqs).symm.trans h₁)

end IdealProjections

private theorem omega_hom_eq {Y : Obj.{u} ℂ singletonGroup} (f g : EquivHom S Y)
    (h : omega Y (ofHom f) = omega Y (ofHom g)) : ofHom f=ofHom g := by
  let B := Y.alg.carrier
  let : Fact (IsCStar ℂ B) := ⟨Y.admissible.2.1⟩
  let : SeparableSpace B := Y.admissible.2.2
  let X := trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) B
  let t : EquivHom Y X :=
    ⟨NonUnitalStarAlgHom.id ℂ B,fun k a => by
      have hk : k=1 := Subsingleton.elim _ _
      subst k
      rw [IsometricAction.one_apply,IsometricAction.one_apply]⟩
  let s : EquivHom X Y :=
    ⟨NonUnitalStarAlgHom.id ℂ B,fun k a => by
      have hk : k=1 := Subsingleton.elim _ _
      subst k
      rw [IsometricAction.one_apply,IsometricAction.one_apply]⟩
  let p := f.toHom (scalarUnit.{u} (𝕜 := ℂ))
  let q := g.toHom (scalarUnit.{u} (𝕜 := ℂ))
  have hp : p*p=p := by rw [← map_mul,scalarUnit_sq]
  have hq : q*q=q := by rw [← map_mul,scalarUnit_sq]
  have hunit : star (scalarUnit.{u} (𝕜 := ℂ))=scalarUnit := by
    apply ULift.down_injective
    exact star_one _
  have hps : star p=p := by rw [← map_star,hunit]
  have hqs : star q=q := by rw [← map_star,hunit]
  have hpq := (omega_hom Y f).symm.trans (h.trans (omega_hom Y g))
  have he (a : (S).alg.carrier) : scalarDown ℂ singletonGroup a • scalarUnit (𝕜 := ℂ) = a := by
    apply ULift.down_injective
    exact mul_one _
  have hf : f.comp t=scalarProjectionHom X p hp hps := EquivHom.ext fun a =>
    (congrArg f.toHom (he a).symm).trans (map_smul f.toHom _ _)
  have hg : g.comp t=scalarProjectionHom X q hq hqs := EquivHom.ext fun a =>
    (congrArg g.toHom (he a).symm).trans (map_smul g.toHom _ _)
  have hs : t.comp s=EquivHom.id Y := EquivHom.ext fun _ => rfl
  have hfg : ofHom f ≫ ofHom t = ofHom g ≫ ofHom t := by
    rw [← ofHom_comp,← ofHom_comp,hf,hg]
    exact scalarProjectionHom_class_eq B p q hp hq hps hqs hpq
  have hc := congrArg (fun a => a ≫ ofHom s) hfg
  rw [Category.assoc,Category.assoc,← ofHom_comp,hs,ofHom_id,Category.comp_id,Category.comp_id] at hc
  exact hc

theorem omega_injective (Y : Obj.{u} ℂ singletonGroup) : Function.Injective (omega Y) := by
  apply (injective_iff_map_eq_zero (omega Y)).mpr
  intro a ha
  obtain ⟨Z,f,g,b,d,hb,hd⟩ := exists_hom_difference a
  have hω := omega_natural b a
  rw [hb,ha,map_zero,map_sub,sub_eq_zero] at hω
  have hf := omega_hom_eq f g hω
  rw [← hd,hf,sub_self,Limits.zero_comp]

end Bost.KK.ScalarIndex
