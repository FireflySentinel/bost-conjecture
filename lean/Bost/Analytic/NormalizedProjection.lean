module

public import Bost.Analytic.CrossedUnitization
public import Bost.TopK.MatrixMap

@[expose] public section

noncomputable section
open scoped Classical
open Matrix Topology
open Bost.TopK

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜]
    {F E K Q : Type*} [NormedRing F] [NormedRing E] [NormedRing K] [NormedRing Q]
    [NormedAlgebra 𝕜 F] [NormedAlgebra 𝕜 E] [NormedAlgebra 𝕜 K] [NormedAlgebra 𝕜 Q]
    {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev NormalizedProj (p : F →A[𝕜] K) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  {v : Proj F ι // onProj p v = reference K ι}

def normalizedReference (p : F →A[𝕜] K) : NormalizedProj p ι :=
  ⟨reference F ι, onProj_ref p⟩

variable (p : F →A[𝕜] K) (q : E →A[𝕜] Q) (f : F →A[𝕜] E) (k : K →A[𝕜] Q)
    (h : q.comp f = k.comp p)

include h in
theorem onProj_square (v : Proj F ι) :
    onProj q (onProj f v) = onProj k (onProj p v) := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact DFunLike.congr_fun h (v.val i j)

def normalizedProjMap (v : NormalizedProj p ι) : NormalizedProj q ι :=
  ⟨onProj f v.val, by rw [onProj_square p q f k h, v.property, onProj_ref]⟩

theorem normalizedProjMap_ref :
    normalizedProjMap p q f k h (normalizedReference p (ι := ι)) = normalizedReference q :=
  Subtype.ext (onProj_ref f)

variable (hf : Function.Injective f)
    (liftZero : ∀ e, q e = 0 → ∃ a, p a = 0 ∧ f a = e)

include hf liftZero in
theorem normalizedProjMap_bijective :
    Function.Bijective (normalizedProjMap (ι := ι) p q f k h) := by
  have hinj : Function.Injective (onMatrix f : Matrix (ι ⊕ ι) (ι ⊕ ι) F →+*
      Matrix (ι ⊕ ι) (ι ⊕ ι) E) :=
    injective_mapMatrix f.toAlgHom.toRingHom hf
  constructor
  · intro u v huv
    exact Subtype.ext (Subtype.ext (hinj (congrArg (fun x : NormalizedProj q ι => x.val.val) huv)))
  · intro v
    let b := (reference E ι).val
    have hv : onMatrix q v.val.val = (reference Q ι).val := congrArg Subtype.val v.property
    have hz : onMatrix q (v.val.val - b) = 0 := by
      rw [map_sub, hv]
      change (reference Q ι).val - onMatrix q (reference E ι).val = 0
      rw [show onMatrix q (reference E ι).val = (reference Q ι).val from onBase q, sub_self]
    have hentry (i j : ι ⊕ ι) : ∃ a, p a = 0 ∧ f a = (v.val.val - b) i j :=
      liftZero _ (congrArg (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) Q => M i j) hz)
    choose w hp hw using hentry
    let W : Matrix (ι ⊕ ι) (ι ⊕ ι) F := w
    let B := (reference F ι).val
    have hp' : onMatrix p W = 0 := Matrix.ext hp
    have hf' : onMatrix f W = v.val.val - b := Matrix.ext hw
    have hm : onMatrix f (W + B) = v.val.val := by
      rw [map_add, hf', show onMatrix f B = b from onBase f, sub_add_cancel]
    have hidem : (W + B) * (W + B) = W + B := hinj (by
      rw [map_mul, hm]
      exact v.val.property)
    let x : Proj F ι := ⟨W + B, hidem⟩
    have hpx : onProj p x = reference K ι := by
      apply Subtype.ext
      change onMatrix p (W + B) = _
      rw [map_add, hp', zero_add]
      exact onBase p
    exact ⟨⟨x, hpx⟩, Subtype.ext (Subtype.ext hm)⟩

def normalizedProjHomeomorph (hf' : IsEmbedding f) :
    NormalizedProj p ι ≃ₜ NormalizedProj q ι := by
  let e := Equiv.ofBijective (normalizedProjMap (ι := ι) p q f k h)
    (normalizedProjMap_bijective p q f k h hf liftZero)
  have hm : IsEmbedding (onMatrix f : Matrix (ι ⊕ ι) (ι ⊕ ι) F →+*
      Matrix (ι ⊕ ι) (ι ⊕ ι) E) := hf'.matrix_map
  refine ⟨e, ((onProj_continuous f).comp continuous_subtype_val).subtype_mk _, ?_⟩
  have hcomp : (onMatrix f) ∘ (fun v => (e.symm v).val.val) = fun v => v.val.val := by
    funext v
    exact congrArg (fun x : NormalizedProj q ι => x.val.val) (e.apply_symm_apply v)
  have hc : Continuous (fun v => (e.symm v).val.val) :=
    hm.continuous_iff.mpr (hcomp ▸ continuous_subtype_val.comp continuous_subtype_val)
  exact (hc.subtype_mk _).subtype_mk _

@[simp] theorem normalizedProjHomeomorph_apply (hf' : IsEmbedding f) (v : NormalizedProj p ι) :
    (normalizedProjHomeomorph p q f k h hf liftZero hf' v).val = onProj f v.val := rfl

section Crossed

variable {G A : Type*} [Group G] [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A)

def continuousCrossedUnitizationLift :
    BanachUnitization 𝕜 (CrossedProduct α) →A[𝕜] CrossedProduct (unitizationAction α) :=
  ⟨crossedUnitizationLift α, (crossedUnitizationLift_closedEmbedding α).continuous⟩

def crossedScalarAlgebraMap : 𝕜 →A[𝕜] ScalarCrossedProduct 𝕜 G :=
  ⟨Algebra.ofId _ _, continuous_algebraMap _ _⟩

theorem crossedUnitizationSquare :
    (crossedScalarQuotient α).comp (continuousCrossedUnitizationLift α) =
      (crossedScalarAlgebraMap (𝕜 := 𝕜) (G := G)).comp
        (scalarQuotient 𝕜 (I := CrossedProduct α)) :=
  ContinuousAlgHom.ext (crossedUnitizationLift_scalar α)

def crossedNormalizedProj :
    NormalizedProj (scalarQuotient 𝕜 (I := CrossedProduct α)) ι ≃ₜ
      NormalizedProj (crossedScalarQuotient α) ι :=
  normalizedProjHomeomorph _ _ _ _ (crossedUnitizationSquare α)
    (crossedUnitizationLift_injective α) (crossedUnitizationLift_of_quotient_zero α)
    (crossedUnitizationLift_closedEmbedding α).isEmbedding

end Crossed

end Bost.Analytic
