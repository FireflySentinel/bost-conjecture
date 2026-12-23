module

public import Bost.KK.ScalarIndex.BaseProjection
public import Bost.KK.ScalarIndex.RelativeMatrixClass
public import Bost.KK.ScalarIndex.Omega
public import Bost.KTheory.Matrix
public import Bost.KTheory.BottSurjectivity
public import Bost.Graph.Bott.Class.Iter
public import Bost.Analytic.ProjectionDifference
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public noncomputable section

attribute [-instance] Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra Complex.instNormedField
  Complex.instDenselyNormedField

open TopologicalSpace CategoryTheory Matrix WithLp Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Classical Matrix.Norms.Operator unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u

private theorem orthogonalized_mul (A : Type u) [NonUnitalNormedRing A] [StarRing A] [CStarRing A]
    [NormedSpace ℂ A] [StarModule ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [CompleteSpace A]
    [Fact (IsCStar ℂ A)] [Fact (IsCStar ℂ (Unitization ℂ A))] (κ : Type) [Fintype κ]
    (m : Matrix κ κ (Unitization ℂ A)) (hm : m*m=m) :
    unitizedMatrixOrthogonal A κ m * m = m ∧
      m * unitizedMatrixOrthogonal A κ m = unitizedMatrixOrthogonal A κ m :=
  ⟨orthogonalIdempotent_right m hm
      (unitalMatrixOrthogonalize_isUnit (𝕜 := ℂ) (Unitization ℂ A) κ m hm),
    orthogonalIdempotent_left m hm⟩

section Object

variable (Z : Obj.{u} ℂ singletonGroup)
include Z

local instance zeroAxisCStar : Fact (IsCStar ℂ Z.alg.carrier) := ⟨Z.admissible.2.1⟩
local instance zeroAxisUnitizationCStar : Fact (IsCStar ℂ (Unitization ℂ Z.alg.carrier)) := ⟨unitization_isCStar Z.alg.carrier⟩
local instance zeroAxisUnitizationSeparable : SeparableSpace (Unitization ℂ Z.alg.carrier) :=
  (Unitization.uniformEquivProd (𝕜 := ℂ) (A := Z.alg.carrier)).symm.surjective.denseRange.separableSpace
    (Unitization.uniformEquivProd (𝕜 := ℂ) (A := Z.alg.carrier)).symm.continuous

private abbrev fromUnitization : (Unitization ℂ Z.alg.carrier) ≃ₐ[ℂ] (BanachUnitization ℂ Z.alg.carrier) := (unitizationAlgEquiv ℂ).symm

private def toTrivial : EquivHom Z (trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier) where
  toHom := NonUnitalStarAlgHom.id ℂ Z.alg.carrier
  equivariant g a := by
    have h : g = 1 := Subsingleton.elim _ _
    subst h
    change Z.alg.action.toMonoidHom 1 a = a
    rw [map_one]
    rfl

private def fromTrivial : EquivHom (trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier) Z where
  toHom := NonUnitalStarAlgHom.id ℂ Z.alg.carrier
  equivariant g a := by
    have h : g = 1 := Subsingleton.elim _ _
    subst h
    change a = Z.alg.action.toMonoidHom 1 a
    rw [map_one]
    rfl

private def inverseHom {M A : Type*} [NonUnitalNonAssocSemiring M] [DistribMulAction ℂ M]
    [NonUnitalNonAssocSemiring A] [DistribMulAction ℂ A] (g : M →ₙₐ[ℂ] A) (c : A → M)
    (hgc : ∀ a, g (c a) = a) (hcg : ∀ m, c (g m) = m) : A →ₙₐ[ℂ] M where
  toFun := c
  map_smul' r a := (congrArg c ((map_smul g r (c a)).trans (congrArg (r • ·) (hgc a))).symm).trans (hcg _)
  map_zero' := (congrArg c (map_zero g).symm).trans (hcg 0)
  map_add' a b := (congrArg c ((map_add g (c a) (c b)).trans (congrArg₂ (· + ·) (hgc a) (hgc b))).symm).trans (hcg _)
  map_mul' a b := (congrArg c ((map_mul g (c a) (c b)).trans (congrArg₂ (· * ·) (hgc a) (hgc b))).symm).trans (hcg _)

private def matrixCoordinates {κ : Type} [Fintype κ] {n : ℕ} (e : κ ≃ Fin n) :
    Matrix κ κ (Unitization ℂ Z.alg.carrier) →ₙₐ[ℂ] Matrix (Fin n) (Fin n) (BanachUnitization ℂ Z.alg.carrier) where
  toFun m := (m.map (fromUnitization Z)).submatrix e.symm e.symm
  map_smul' r m := Matrix.ext fun i j => map_smul (fromUnitization Z) r (m (e.symm i) (e.symm j))
  map_zero' := Matrix.ext fun _ _ => map_zero (fromUnitization Z)
  map_add' a b := Matrix.ext fun i j => map_add (fromUnitization Z) (a (e.symm i) (e.symm j)) (b (e.symm i) (e.symm j))
  map_mul' a b := by
    rw [Matrix.map_mul]
    exact (Matrix.submatrix_mul_equiv _ _ _ e.symm _).symm

section Abstract

variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n) {W : Obj.{u} ℂ singletonGroup}
  (coord : W.alg.carrier →ₙₐ[ℂ] Matrix (Fin n) (Fin n) (BanachUnitization ℂ Z.alg.carrier))

private theorem unitizedProjectionIndex (L : NonUnitalK ℂ («I» := W.alg.carrier) 0 →+ Bost.TopK.K ℂ (BanachUnitization ℂ Z.alg.carrier) 0)
    (hL : ∀ (p : W.alg.carrier) (hp : p*p=p) (h : coord p*coord p=coord p),
      L (idealIdempotentKZero p hp) = idemClass ℂ (coord p) h)
    (m : Matrix κ κ (Unitization ℂ Z.alg.carrier)) (hm : m*m=m) (t : EquivHom (scalarObj.{u,0} ℂ singletonGroup) W)
    (ht : coord (t.toHom scalarUnit) = matrixCoordinates Z e (unitizedMatrixOrthogonal Z.alg.carrier κ m)) :
    L (omega W (ofHom t)) = idemClass ℂ (m.map (fromUnitization Z)) (by rw [← Matrix.map_mul, hm]) := by
  let M := unitizedMatrixOrthogonal Z.alg.carrier κ m
  let hM := unitizedMatrixOrthogonal_idem Z.alg.carrier κ m hm
  have hz : t.toHom scalarUnit * t.toHom scalarUnit = t.toHom scalarUnit := by
    rw [← map_mul, scalarUnit_sq]
  have hi : coord (t.toHom scalarUnit) * coord (t.toHom scalarUnit) = coord (t.toHom scalarUnit) := by
    rw [← map_mul, hz]
  rw [omega_hom, hL _ _ hi]
  have ha : (M.map (fromUnitization Z)) * (M.map (fromUnitization Z)) = M.map (fromUnitization Z) := by
    rw [← Matrix.map_mul, hM]
  have hb : coord (t.toHom scalarUnit) = Matrix.reindex e e (M.map (fromUnitization Z)) := ht
  have ha' : Matrix.reindex e e (M.map (fromUnitization Z)) * Matrix.reindex e e (M.map (fromUnitization Z)) =
      Matrix.reindex e e (M.map (fromUnitization Z)) := by rw [← hb, hi]
  rw [idemClass_congr hi ha' hb, idemClass_reindex e _ ha ha']
  let x := M.map (fromUnitization Z)
  let y := m.map (fromUnitization Z)
  have hy : y*y=y := by
    change (m.map (fromUnitization Z)) * (m.map (fromUnitization Z)) = _
    rw [← Matrix.map_mul, hm]
  have hxy : x*y=y := by
    change (M.map (fromUnitization Z)) * (m.map (fromUnitization Z)) = m.map (fromUnitization Z)
    rw [← Matrix.map_mul]
    exact congrArg (fun a : Matrix κ κ (Unitization ℂ Z.alg.carrier) => a.map (fromUnitization Z))
      (orthogonalized_mul Z.alg.carrier κ m hm).1
  have hyx : y*x=x := by
    change (m.map (fromUnitization Z)) * (M.map (fromUnitization Z)) = M.map (fromUnitization Z)
    rw [← Matrix.map_mul]
    exact congrArg (fun a : Matrix κ κ (Unitization ℂ Z.alg.carrier) => a.map (fromUnitization Z))
      (orthogonalized_mul Z.alg.carrier κ m hm).2
  have h := idemClass_mvn (𝕜 := ℂ) x y (by rw [hxy, hy]) (by rw [hyx]; exact ha)
  rw [idemClass_congr _ hy hxy, idemClass_congr _ ha hyx] at h
  exact h.symm

private theorem abstractProjectionIndex [NeZero n] (hcont : Continuous coord) (j : EquivHom Z W)
    (hj : ∀ a, coord (j.toHom a) = (corner (𝕜 := ℂ) n a).map (includeIdeal ℂ))
    (p q : Matrix κ κ (Unitization ℂ Z.alg.carrier)) (hp : p*p=p) (hq : q*q=q)
    (s t : EquivHom (scalarObj.{u,0} ℂ singletonGroup) W)
    (hs : coord (s.toHom scalarUnit) = matrixCoordinates Z e (unitizedMatrixOrthogonal Z.alg.carrier κ p))
    (ht : coord (t.toHom scalarUnit) = matrixCoordinates Z e (unitizedMatrixOrthogonal Z.alg.carrier κ q))
    (a : scalarObj.{u,0} ℂ singletonGroup ⟶ Z) (h : a ≫ ofHom j = ofHom s - ofHom t) :
    (omega Z a).val = idemClass ℂ (p.map (fromUnitization Z)) (by rw [← Matrix.map_mul, hp]) -
      idemClass ℂ (q.map (fromUnitization Z)) (by rw [← Matrix.map_mul, hq]) := by
  obtain ⟨L,hL,hcorner⟩ := exists_matrixKZeroMap_corner n coord hcont j.toHom.toNonUnitalAlgHom
    (Criterion.Haar.continuous j) hj
  have hk := congrArg (fun c => L (omega W c)) h
  change L (omega W (a ≫ ofHom j)) = L (omega W (ofHom s - ofHom t)) at hk
  rw [omega_natural, scalarKMap_ofHom, hcorner, map_sub, map_sub,
    unitizedProjectionIndex Z e coord L hL p hp s hs, unitizedProjectionIndex Z e coord L hL q hq t ht] at hk
  exact hk

end Abstract

section Compact

variable (κ : Type) [Fintype κ] [DecidableEq κ]

private def compactEntries : (freeCompactObj (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ).alg.carrier →ₙₐ[ℂ] Matrix κ κ (Unitization ℂ Z.alg.carrier) :=
  inverseHom (compactMatrixHom (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ).toNonUnitalAlgHom
    (compactMatrixEntry (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ)
    (compactOfMatrix_entry (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ)
    (fun m => Matrix.ext (compactMatrixEntry_of (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ m))

omit [DecidableEq κ] in
private theorem compactEntries_of (m : Matrix κ κ (Unitization ℂ Z.alg.carrier)) :
    compactEntries Z κ (compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ m) = m :=
  Matrix.ext (compactMatrixEntry_of (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ m)

omit [DecidableEq κ] in
private theorem continuous_compactEntries (i j : κ) : Continuous fun T => compactEntries Z κ T i j :=
  (continuous_compactMatrixEntry (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ).matrix_elem i j

omit [DecidableEq κ] in
private theorem unitizedProjectionHom_unit (m : Matrix κ κ (Unitization ℂ Z.alg.carrier)) (hm : m*m=m) :
    (unitizedProjectionHom (G := singletonGroup) Z.alg.carrier κ m hm).toHom scalarUnit =
      compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ (unitizedMatrixOrthogonal Z.alg.carrier κ m) :=
  (unitizedProjectionHom_apply (G := singletonGroup) Z.alg.carrier κ m hm scalarUnit).trans (one_smul ℂ _)

private theorem freeCorner_inclusion (i : κ) (a : Z.alg.carrier) :
    ((freeCorner (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ i).corner.comp (freeMatrixInclusion Z.alg.carrier κ)).toHom a =
      compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ
        ((Matrix.single i i a).map (unitizationInclusion (G := singletonGroup) Z.alg.carrier).toHom) := by
  have h : (freeCorner (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ i).corner.toHom a =
      compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ (Matrix.single i i a) :=
    (compactOfMatrix_single (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ i a).symm.trans
      (congrArg (compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ) (by congr!))
  exact (congrArg (freeCompactMap Z.alg.carrier κ (Unitization ℂ Z.alg.carrier) (unitizationInclusion (G := singletonGroup) Z.alg.carrier).toHom).toHom h).trans
    (freeCompactMap_ofMatrix Z.alg.carrier κ (Unitization ℂ Z.alg.carrier) (unitizationInclusion (G := singletonGroup) Z.alg.carrier).toHom _)

end Compact

private theorem relativeProjectionIndex {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (m n : Matrix κ κ (Unitization ℂ Z.alg.carrier)) (hm : m*m=m) (hn : n*n=n) (he : ∀ i j,(m i j).fst=(n i j).fst) :
    ∃ a : scalarObj.{u,0} ℂ singletonGroup ⟶ Z,
      (omega Z a).val = idemClass ℂ (m.map (fromUnitization Z)) (by rw [← Matrix.map_mul, hm]) -
        idemClass ℂ (n.map (fromUnitization Z)) (by rw [← Matrix.map_mul, hn]) := by
  let e := Fintype.equivFin κ
  let : NeZero (Fintype.card κ) := ⟨Fintype.card_ne_zero⟩
  let j₀ := (freeCorner (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier κ (e.symm 0)).corner.comp
    (freeMatrixInclusion Z.alg.carrier κ)
  let j := (toTrivial Z).comp j₀
  let coord := (matrixCoordinates Z e).comp (compactEntries Z κ)
  have hcont : Continuous coord := by
    apply continuous_matrix
    intro a b
    exact (((unitizationCoordinates (𝕜 := ℂ) Z.alg.carrier).symm.continuous.comp
      (Unitization.uniformEquivProd (𝕜 := ℂ) (A := Z.alg.carrier)).continuous).comp
        (continuous_compactEntries Z κ (e.symm a) (e.symm b)))
  have hof (x : Matrix κ κ (Unitization ℂ Z.alg.carrier)) : coord (compactOfMatrix (𝕜 := ℂ) (G := singletonGroup) (Unitization ℂ Z.alg.carrier) κ x) =
      matrixCoordinates Z e x := congrArg (matrixCoordinates Z e) (compactEntries_of Z κ x)
  have hj (a : Z.alg.carrier) : coord (j.toHom a) = (corner (𝕜 := ℂ) (Fintype.card κ) a).map (includeIdeal ℂ) := by
    refine (congrArg coord (freeCorner_inclusion Z κ (e.symm 0) a)).trans ((hof _).trans ?_)
    change (((Matrix.single (e.symm 0) (e.symm 0) a).map
      (unitizationInclusion (G := singletonGroup) Z.alg.carrier).toHom).map (fromUnitization Z)).submatrix e.symm e.symm =
      (Matrix.single 0 0 a : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) Z.alg.carrier).map (includeIdeal ℂ)
    simp only [Matrix.map_single]
    apply Matrix.ext
    intro a' b'
    change (Matrix.single (e.symm 0) (e.symm 0) (includeIdeal ℂ a) : Matrix κ κ (BanachUnitization ℂ Z.alg.carrier)) (e.symm a') (e.symm b') =
      (Matrix.single 0 0 (includeIdeal ℂ a) : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) (BanachUnitization ℂ Z.alg.carrier)) a' b'
    simp only [Matrix.single, Matrix.of_apply, e.symm.injective.eq_iff]
  let a := relativeProjectionKK (G := singletonGroup) Z.alg.carrier κ m n hm hn he ≫ ofHom (fromTrivial Z)
  have h : a ≫ ofHom j = ofHom (unitizedProjectionHom (G := singletonGroup) Z.alg.carrier κ m hm) -
      ofHom (unitizedProjectionHom (G := singletonGroup) Z.alg.carrier κ n hn) := by
    have hid : (fromTrivial Z).comp (toTrivial Z) = EquivHom.id (trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) Z.alg.carrier) := EquivHom.ext fun _ => rfl
    have h₁ : ofHom (fromTrivial Z) ≫ ofHom j = ofHom j₀ := by
      rw [show ofHom j = ofHom (toTrivial Z) ≫ ofHom j₀ from ofHom_comp _ _, ← Category.assoc,
        ← ofHom_comp, hid, ofHom_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans ((congrArg (relativeProjectionKK (G := singletonGroup) Z.alg.carrier κ m n hm hn he ≫ ·) h₁).trans
      (relativeMatrixClass_ofHom (G := singletonGroup) Z.alg.carrier κ (e.symm 0) m n hm hn he))
  exact ⟨a, abstractProjectionIndex Z e coord hcont j hj m n hm hn (unitizedProjectionHom Z.alg.carrier κ m hm)
    (unitizedProjectionHom Z.alg.carrier κ n hn)
    ((congrArg coord (unitizedProjectionHom_unit Z κ m hm)).trans (hof _))
    ((congrArg coord (unitizedProjectionHom_unit Z κ n hn)).trans (hof _)) a h⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit Z in
private theorem suspendedClass_eq {R : Type u} [NormedRing R] [NormedAlgebra ℂ R] {κ : Type} [Fintype κ]
    [DecidableEq κ] {p q : Cubes R κ (axis ℂ 0 0)} (h : GenLoop.Homotopic p q) :
    classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp p) = classAt 0 (Cubes.susp q) :=
  classAt_hom 0 (Cubes.susp_hom h)

omit Z in
private theorem projection_difference_reference {R : Type u} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (p : Proj R ι) :
    idemClass ℂ p.val p.property - idemClass ℂ (reference R ι).val (reference R ι).property = projClass ℂ p := by
  let r := reference R ι
  rw [← Bost.Graph.Bott.projClass_pairDifference (⟨p.val, p.property⟩ : Idempotent R (ι ⊕ ι))
    (⟨r.val, r.property⟩ : Idempotent R (ι ⊕ ι))]
  let d := pairDifference (⟨p.val, p.property⟩ : Idempotent R (ι ⊕ ι))
    (⟨r.val, r.property⟩ : Idempotent R (ι ⊕ ι))
  let τ := (ι ⊕ ι) ⊕ (ι ⊕ ι)
  let e : Equiv.Perm τ := differenceCoords ι
  let u : (Matrix τ τ R)ˣ :=
    ⟨e.permMatrix R, (e⁻¹).permMatrix R,
      by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one],
      by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
  let P := orderedDifference p r
  have hP : u.val * d.val * u⁻¹.val = P.val := by
    change (e.toPEquiv.toMatrix * d.val) * e.symm.toPEquiv.toMatrix = _
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    all_goals rfl
  have hu : u.val * d.val = P.val * u.val := by
    rw [← hP, mul_assoc (u.val * d.val), Units.inv_mul, mul_one]
  have hs := homotopic_right_of_conjugacy (constCube ℂ P) (constCube ℂ d)
    (ContinuousMap.const _ u) (fun _ => hu) (by
      rintro _ ⟨i, _⟩
      exact Fin.elim0 i)
  have hd' : constCube ℂ (blockSum d (reference R τ)) = Cubes.right τ (constCube ℂ d) :=
    GenLoop.ext _ _ fun _ => rfl
  have hP' : constCube ℂ (blockSum P (reference R τ)) = Cubes.right τ (constCube ℂ P) :=
    GenLoop.ext _ _ fun _ => rfl
  have hclass : projClass ℂ (blockSum d (reference R τ)) =
      projClass ℂ (blockSum P (reference R τ)) := by
    rw [projClass, projClass, hd', hP']
    exact suspendedClass_eq hs
  rw [projClass_pad, projClass_pad] at hclass
  change projClass ℂ d = projClass ℂ p
  rw [hclass]
  change projClass ℂ (orderedDifference p (reference R ι)) = _
  rw [orderedDifference_ref, projClass_pad]

private theorem omega_relativeProjection [Nonempty ι] (p q : Proj (BanachUnitization ℂ Z.alg.carrier) ι)
    (he : onProj (scalarQuotient ℂ («I» := Z.alg.carrier)) p = onProj (scalarQuotient ℂ («I» := Z.alg.carrier)) q) :
    ∃ a : scalarObj.{u,0} ℂ singletonGroup ⟶ Z, (omega Z a).val = projClass ℂ p - projClass ℂ q := by
  obtain ⟨a, h⟩ := relativeProjectionIndex Z (rawProjection Z.alg.carrier p) (rawProjection Z.alg.carrier q)
    (rawProjection_idem Z.alg.carrier p) (rawProjection_idem Z.alg.carrier q) (rawProjection_same Z.alg.carrier p q he)
  have hm (s : Proj (BanachUnitization ℂ Z.alg.carrier) ι) : (rawProjection Z.alg.carrier s).map (fromUnitization Z) = s.val :=
    Matrix.ext fun i j => (unitizationAlgEquiv ℂ).symm_apply_apply (s.val i j)
  rw [idemClass_congr _ p.property (hm p), idemClass_congr _ q.property (hm q)] at h
  refine ⟨a, ?_⟩
  rw [h, ← projection_difference_reference p, ← projection_difference_reference q]
  abel

private theorem omega_surjective_object : Function.Surjective (omega Z) := by
  intro x
  obtain ⟨n,c,hx⟩ := complex_KZero_axisZero x.val
  let z : axis ℂ 0 0 → Set.Icc (0 : ℝ) 1 := fun i => Fin.elim0 i
  let p := c z
  have he : constCube ℂ p = c := GenLoop.ext _ _ fun y => by
    have hy : y = z := funext fun i => Fin.elim0 i
    subst y
    rfl
  have hp : projClass ℂ p = x.val := by
    rw [projClass, he]
    exact hx.symm
  by_cases h : Nonempty (Fin n)
  · let : Nonempty (Fin n) := h
    let Q := scalarQuotient ℂ («I» := Z.alg.carrier)
    let S := scalarSection ℂ («I» := Z.alg.carrier)
    let p₀ := onProj Q p
    let q := onProj S p₀
    have hQS : Q.comp S = ContinuousAlgHom.id ℂ ℂ := scalarQuotient_section ℂ
    have hq : onProj Q q = p₀ := by
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      change Q (S (p₀.val i j)) = p₀.val i j
      exact DFunLike.congr_fun hQS (p₀.val i j)
    have hz : projClass ℂ p₀ = 0 := by
      change projClass ℂ (onProj Q p) = 0
      rw [← Bost.Graph.Degrees.map_projClass Q p, hp]
      exact x.property
    have hqz : projClass ℂ q = 0 := by
      change projClass ℂ (onProj S p₀) = 0
      rw [← Bost.Graph.Degrees.map_projClass S p₀, hz, map_zero]
    obtain ⟨a, ha⟩ := omega_relativeProjection Z p q hq.symm
    exact ⟨a, Subtype.ext (by rw [ha, hp, hqz, sub_zero])⟩
  · let : IsEmpty (Fin n) := not_nonempty_iff.mp h
    have hr : p = reference (BanachUnitization ℂ Z.alg.carrier) (Fin n) := by
      apply Subtype.ext
      apply Matrix.ext
      rintro (i | i) _ <;> exact isEmptyElim i
    refine ⟨0, Subtype.ext ?_⟩
    rw [map_zero, ← hp, hr, projClass_reference]
    all_goals rfl

end Object

variable (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B]

theorem omega_surjective :
    Function.Surjective (omega (trivialCoeffObj (𝕜 := ℂ) (G := singletonGroup) B)) :=
  omega_surjective_object _

end Bost.KK.ScalarIndex
