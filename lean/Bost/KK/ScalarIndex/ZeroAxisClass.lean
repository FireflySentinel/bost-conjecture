module

public import Bost.KK.ScalarIndex.MatrixUnitization
public import Bost.KTheory.Matrix
public import Bost.KTheory.ProjectionComparison
public import Bost.Graph.Bott.Class.Iter
public import Bost.Analytic.ProjectionDifference
public import Mathlib.LinearAlgebra.Matrix.Permutation

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Matrix WithLp Bost.TopK Bost.Spec Bost.Finite Bost.KTheory
open scoped Matrix.Norms.Operator unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar Factorization Criterion.Universal _root_.Bost.KK.Group

universe u

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] [SeparableSpace B]

local notation "U" => Unitization 𝕜 B
local notation "V" => BanachUnitization 𝕜 B

local instance zeroAxisClassUnitizationCStar : Fact (IsCStar 𝕜 U) := ⟨unitization_isCStar B⟩


local notation "fromU" => (AlgEquiv.symm (unitizationAlgEquiv 𝕜) : Unitization 𝕜 B ≃ₐ[𝕜] BanachUnitization 𝕜 B)

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] [SeparableSpace B] in
theorem idemClass_reindex_mvn {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n)
    (x y : Matrix κ κ V) (hx : x*x=x) (hy : y*y=y) (hxy : x*y=y) (hyx : y*x=x)
    (w : Matrix (Fin n) (Fin n) V) (hw : w*w=w) (hwx : w = Matrix.reindex e e x) :
    idemClass 𝕜 w hw = idemClass 𝕜 y hy := by
  subst hwx
  rw [idemClass_reindex e _ hx hw]
  have h' := idemClass_mvn (𝕜 := 𝕜) x y (by rw [hxy, hy]) (by rw [hyx]; exact hx)
  rw [idemClass_congr _ hy hxy, idemClass_congr _ hx hyx] at h'
  exact h'.symm

omit [SeparableSpace B] in
open scoped Classical in
theorem idemClass_orthogonal {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (e : κ ≃ Fin n)
    (m : Matrix κ κ U) (hm : m*m=m) (w : Matrix (Fin n) (Fin n) V) (hw : w*w=w)
    (hwx : w = Matrix.reindex e e ((unitizedMatrixOrthogonal B κ m).map fromU))
    (hy : m.map fromU * m.map fromU = m.map fromU) :
    idemClass 𝕜 w hw = idemClass 𝕜 (m.map fromU) hy := by
  have hd : ‹DecidableEq κ› = Classical.decEq κ := Subsingleton.elim _ _
  subst hd
  have hM : unitizedMatrixOrthogonal B κ m * unitizedMatrixOrthogonal B κ m =
      unitizedMatrixOrthogonal B κ m := unitizedMatrixOrthogonal_idem B κ m hm
  refine idemClass_reindex_mvn B e ((unitizedMatrixOrthogonal B κ m).map fromU) _ ?_ hy ?_ ?_
    w hw hwx
  · rw [← Matrix.map_mul, hM]
  · rw [← Matrix.map_mul]
    exact congrArg (fun a => a.map fromU) (orthogonalIdempotent_right m hm
      (unitalMatrixOrthogonalize_isUnit (𝕜 := 𝕜) U κ m hm))
  · rw [← Matrix.map_mul]
    exact congrArg (fun a => a.map fromU) (orthogonalIdempotent_left m hm)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [CompleteSpace R] in
open scoped Classical in
theorem classAt_susp_hom {κ : Type} [Fintype κ] [DecidableEq κ]
    {p q : Cubes R κ (axis ℂ 0 0)} (h : GenLoop.Homotopic p q) :
    classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp p) = classAt 0 (Cubes.susp q) :=
  classAt_hom 0 (Cubes.susp_hom h)

open scoped Classical in
theorem projection_difference_reference (p : Proj R ι) :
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
    exact classAt_susp_hom hs
  rw [projClass_pad, projClass_pad] at hclass
  change projClass ℂ d = projClass ℂ p
  rw [hclass]
  change projClass ℂ (orderedDifference p (reference R ι)) = _
  rw [orderedDifference_ref, projClass_pad]

end Bost.KK.ScalarIndex
