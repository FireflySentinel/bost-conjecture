module

public import Bost.Criterion.Universal.ModuleCorner
public import Bost.Criterion.Universal.CornerData
public import Bost.KK.Descent.Factorization.Matrix2
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap TopologicalSpace

namespace Bost.Criterion.Universal

open Analytic Statement KK KK.Factorization

universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
    (X : Obj.{u} 𝕜 G)


local notation "E" => selfEquivariantModule X.alg.action
local notation "M" => EquivariantHilbertModule.hilbert (selfEquivariantModule X.alg.action)
local notation "C" => compact E

set_option backward.isDefEq.respectTransparency false

instance selfEquivariantContinuous : (selfEquivariantModule X.alg.action).StronglyContinuous :=
  ⟨X.continuous.continuous_orbit⟩

def selfCompactHom : EquivHom X (compactObj E) where
  toHom :=
    { toFun := fun b => ⟨Kernel.fullLeftHom X b,Kernel.fullLeft_compact b⟩
      map_zero' := Subtype.ext (map_zero (Kernel.fullLeftHom X))
      map_add' a b := Subtype.ext (map_add (Kernel.fullLeftHom X) a b)
      map_mul' a b := Subtype.ext (map_mul (Kernel.fullLeftHom X) a b)
      map_smul' r b := Subtype.ext (map_smul (Kernel.fullLeftHom X) r b)
      map_star' b := Subtype.ext (map_star (Kernel.fullLeftHom X) b) }
  equivariant g b := Subtype.ext (Kernel.fullLeft_equivariant g b).symm

theorem selfCompactHom_injective : Function.Injective (selfCompactHom X).toHom := by
  intro a b h
  exact Matrix2.selfLeft_injective X (congrArg (fun T : C => T.val.val) h)

theorem selfCompactHom_surjective : Function.Surjective (selfCompactHom X).toHom := by
  let L : X.alg.carrier →L[𝕜] (X.alg.carrier →L[𝕜] X.alg.carrier) := ContinuousLinearMap.mul 𝕜 _
  let R : Submodule 𝕜 (X.alg.carrier →L[𝕜] X.alg.carrier) := L.toLinearMap.range
  have hclosed : IsClosed (R : Set (X.alg.carrier →L[𝕜] X.alg.carrier)) := by
    dsimp only [R]
    change IsClosed (Set.range L)
    exact (Matrix2.selfLeft_isometry X).isClosedEmbedding.isClosed_range
  have hsp : Submodule.span 𝕜 (Set.range fun p : X.alg.carrier × X.alg.carrier =>
      (selfHilbertModule (𝕜:=𝕜) (B:=X.alg.carrier)).rankOne p.1 p.2) ≤ R := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨a,b⟩,rfl⟩
    change (selfHilbertModule (𝕜:=𝕜) (B:=X.alg.carrier)).rankOne a b∈R
    rw [self_rankOne]
    dsimp only [R]
    exact LinearMap.mem_range.mpr ⟨_,rfl⟩
  intro T
  have hT : T.val.val ∈ (selfHilbertModule (𝕜:=𝕜) (B:=X.alg.carrier)).compactOperators := T.property
  have hr : T.val.val∈R := closure_minimal (fun _ ht => hsp ht) hclosed hT
  dsimp only [R] at hr
  obtain ⟨b,hb⟩ := LinearMap.mem_range.mp hr
  exact ⟨b,Subtype.ext (Subtype.ext hb)⟩

def selfCompactEquiv : X.alg.carrier ≃⋆ₐ[𝕜] C :=
  StarAlgEquiv.ofBijective (selfCompactHom X).toHom ⟨selfCompactHom_injective X,selfCompactHom_surjective X⟩

def selfCompactInv : EquivHom (compactObj E) X :=
  MeyerNest.KKCone.symmOfBijective (selfCompactHom X)
    ⟨selfCompactHom_injective X,selfCompactHom_surjective X⟩

def selfCompactIso : @Iso (StarObj.{u} 𝕜 G) _ X (compactObj E) where
  hom := selfCompactHom X
  inv := selfCompactInv X
  hom_inv_id := EquivHom.ext (fun b => (selfCompactEquiv X).symm_apply_apply b)
  inv_hom_id := EquivHom.ext (fun b => (selfCompactEquiv X).apply_symm_apply b)

variable {X} (D : CornerData X)

def selfEmbedding : ModuleEmbedding (selfEquivariantModule X.alg.action) D.E where
  map := D.create
  adjoint := D.annihilate
  adjoint_inner := D.adjoint
  left_inverse := D.annihilate_create
  equivariant g x := (D.create_equivariant g x).symm

theorem selfEmbedding_corner : (selfCompactHom X).comp (selfEmbedding D).corner = D.corner := by
  apply EquivHom.ext
  intro b
  apply Subtype.ext
  apply Subtype.ext
  ext x
  rfl

end Bost.Criterion.Universal
