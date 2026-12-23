module

public import Bost.Amenable.HigsonKasparovTripleSplit
public import Bost.Amenable.HigsonKasparovBlockNaturality

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.Amenable.HigsonKasparov

variable {m n k : ℕ}

def firstSpinEmbed (m n : ℕ) : SpinOps m →⋆ₐ[ℂ] SpinOps (m+n) :=
  (splitSpinHom m n).comp (firstTensor (Fock m) (Fock n))

def secondSpinEmbed (m n : ℕ) : SpinOps n →⋆ₐ[ℂ] SpinOps (m+n) :=
  (splitSpinHom m n).comp (secondTensor (Fock m) (Fock n))

theorem firstSpinEmbed_eq (T : SpinOps m) : firstSpinEmbed m n T =
    splitSpinHom m n (firstTensor (Fock m) (Fock n) T) := rfl

theorem secondSpinEmbed_eq (T : SpinOps n) : secondSpinEmbed m n T =
    splitSpinHom m n (secondTensor (Fock m) (Fock n) T) := rfl

theorem firstSpinEmbed_apply (T : SpinOps m) (x : Fock m) (y : Fock n) :
    firstSpinEmbed m n T (fockJoin m n (x ⊗ₜ[ℂ] y)) = fockJoin m n (T x ⊗ₜ[ℂ] y) := by
  change (fockJoin m n).conjStarAlgEquiv (firstTensor _ _ T) (fockJoin m n (x ⊗ₜ[ℂ] y)) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,firstTensor_apply]

theorem secondSpinEmbed_apply (T : SpinOps n) (x : Fock m) (y : Fock n) :
    secondSpinEmbed m n T (fockJoin m n (x ⊗ₜ[ℂ] y)) = fockJoin m n (x ⊗ₜ[ℂ] T y) := by
  change (fockJoin m n).conjStarAlgEquiv (secondTensor _ _ T) (fockJoin m n (x ⊗ₜ[ℂ] y)) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply,secondTensor_apply]

def spinCast {a b : ℕ} (e : a = b) : SpinOps a ≃⋆ₐ[ℂ] SpinOps b :=
  (fockCast e).conjStarAlgEquiv

theorem spinCast_apply_apply {a b : ℕ} (e : a = b) (T : SpinOps a) (x : Fock a) :
    spinCast e T (fockCast e x) = fockCast e (T x) := by
  change (fockCast e).conjStarAlgEquiv T (fockCast e x) = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]

theorem tripleSpin_ext {S T : SpinOps (m+(n+k))}
    (h : ∀ (x : Fock m) (y : Fock n) (z : Fock k),
      S (fockJoin m (n+k) (x ⊗ₜ[ℂ] fockJoin n k (y ⊗ₜ[ℂ] z))) =
      T (fockJoin m (n+k) (x ⊗ₜ[ℂ] fockJoin n k (y ⊗ₜ[ℂ] z)))) : S = T := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Finset (Fin (m+(n+k)))) ℂ).toBasis.ext
  intro I
  obtain ⟨⟨U,V⟩,hUV⟩ := (fockIndexJoin m (n+k)).surjective I
  obtain ⟨⟨V,W⟩,rfl⟩ := (fockIndexJoin n k).surjective V
  rw [← hUV]
  simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
  change S (eK (fockIndexJoin m (n+k) (U,fockIndexJoin n k (V,W)))) =
    T (eK (fockIndexJoin m (n+k) (U,fockIndexJoin n k (V,W))))
  simpa only [fockJoin_apply] using h (eK U) (eK V) (eK W)

theorem spinCast_first_first (T : SpinOps m) :
    spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k (firstSpinEmbed m n T)) =
      firstSpinEmbed m (n+k) T := by
  apply tripleSpin_ext
  intro x y z
  rw [← fockJoin_assoc_apply x y z,spinCast_apply_apply,firstSpinEmbed_apply,firstSpinEmbed_apply,
    fockJoin_assoc_apply, fockJoin_assoc_apply,firstSpinEmbed_apply]

theorem spinCast_first_second (T : SpinOps n) :
    spinCast (Nat.add_assoc m n k) (firstSpinEmbed (m+n) k (secondSpinEmbed m n T)) =
      secondSpinEmbed m (n+k) (firstSpinEmbed n k T) := by
  apply tripleSpin_ext
  intro x y z
  rw [← fockJoin_assoc_apply x y z,spinCast_apply_apply,firstSpinEmbed_apply,secondSpinEmbed_apply,
    fockJoin_assoc_apply, fockJoin_assoc_apply,secondSpinEmbed_apply,firstSpinEmbed_apply]

theorem spinCast_second (T : SpinOps k) :
    spinCast (Nat.add_assoc m n k) (secondSpinEmbed (m+n) k T) =
      secondSpinEmbed m (n+k) (secondSpinEmbed n k T) := by
  apply tripleSpin_ext
  intro x y z
  rw [← fockJoin_assoc_apply x y z,spinCast_apply_apply,secondSpinEmbed_apply,
    fockJoin_assoc_apply, fockJoin_assoc_apply,secondSpinEmbed_apply,secondSpinEmbed_apply]

theorem stageTransition_as_blend (f : Stage m) (x : StageSpace (m+n)) :
    stageTransition m n f x =
      spectralBlend (bottRadius (splitStageCoordinates m n x).1)
        (secondSpinEmbed m n (bottOp (splitStageCoordinates m n x).1))
        (firstSpinEmbed m n (f (splitPositive (splitStageCoordinates m n x))))
        (firstSpinEmbed m n (f (splitNegative (splitStageCoordinates m n x)))) := by
  change splitStageFunction (transitionFunction f) x = _
  rw [splitStageFunction_apply,transition_as_blend,starAlgHom_spectralBlend]
  rfl

end Bost.Amenable.HigsonKasparov
