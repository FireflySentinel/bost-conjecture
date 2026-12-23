module

public import Bost.KK.ScalarIndex.MatrixCompact
public import Bost.KK.RealCStar.IdempotentCompact
public import Bost.KK.Uniqueness.CompactIdeal
public import Bost.Criterion.Haar.CompactGreenJulgProjectionCycle

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace
open scoped Classical

namespace Bost.KK.ScalarIndex

open Analytic Statement RealCStar

universe u v

variable {𝕜 : Type} [RCLike 𝕜] (B : Type u) [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B]
  [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (ι : Type) [Fintype ι]

local notation "H" => freeModule (𝕜 := 𝕜) B ι
local notation "D" => HilbertModule.adjointable (H)
local notation "M" => Matrix ι ι (Unitization 𝕜 B)

def matrixProjection (p : M) : D := orthogonalIdempotent (matrixAdjHom B ι p)

theorem matrixSymmetric_isUnit (p : M) (hp : p*p=p) :
    IsUnit (idempotentSymmetric (matrixAdjHom B ι p)) := by
  apply isUnit_idempotentSymmetric (adjointable_isCStar (H))
  rw [← map_mul,hp]

theorem matrixProjection_idem (p : M) (hp : p*p=p) : matrixProjection B ι p * matrixProjection B ι p = matrixProjection B ι p :=
  orthogonalIdempotent_idem _ (by rw [← map_mul,hp]) (matrixSymmetric_isUnit B ι p hp)

theorem matrixProjection_star (p : M) (hp : p*p=p) : star (matrixProjection B ι p) = matrixProjection B ι p :=
  orthogonalIdempotent_star _ (by rw [← map_mul,hp]) (matrixSymmetric_isUnit B ι p hp)

theorem matrixProjection_eq_self (p : M) (hp : p*p=p) (hs : star p=p) :
    matrixProjection B ι p = matrixAdjHom B ι p := by
  apply orthogonalIdempotent_eq_self
  · rw [← map_mul,hp]
  · change star (matrixAdj B ι p)=matrixAdj B ι p
    rw [← matrixAdj_star,hs]
  · exact matrixSymmetric_isUnit B ι p hp

theorem matrixProjection_compact (p q : M) (hp : p*p=p) (hq : q*q=q)
    (he : ∀ i j,(p i j).fst=(q i j).fst) :
    (matrixProjection B ι p).val-(matrixProjection B ι q).val ∈ (H).compactOperators := by
  let K := Uniqueness.compactIdealReal (H)
  have hpq : matrixAdjHom B ι p - matrixAdjHom B ι q ∈ K.ideal := by
    simp only [K,Uniqueness.compactIdealReal,TwoSidedIdeal.mem_mk']
    change (matrixAdjHom B ι p).val-(matrixAdjHom B ι q).val ∈ (H).compactOperators
    exact matrixAdj_sub_mem_compact B ι p q he
  have h := orthogonalIdempotent_sub_mem K.ideal (fun hx => K.star_mem hx) _ _ hpq
    (matrixSymmetric_isUnit B ι p hp) (matrixSymmetric_isUnit B ι q hq)
  simp only [K,Uniqueness.compactIdealReal,TwoSidedIdeal.mem_mk'] at h
  exact h

variable (G : Type v) [Group G] [TopologicalSpace G]

abbrev trivialModule : EquivariantHilbertModule (IsometricAction.trivial : IsometricAction 𝕜 G B) where
  hilbert := H
  act _ := LinearIsometryEquiv.refl 𝕜 _
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_right _ _ _ := rfl
  act_inner _ _ _ := rfl

instance scalarTrivialActionSC : (IsometricAction.trivial : IsometricAction 𝕜 G B).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩

instance scalarTrivialModuleSC : (trivialModule (𝕜 := 𝕜) B ι G).StronglyContinuous :=
  ⟨fun _ => continuous_const⟩

omit [Fintype ι] [TopologicalSpace G] in
theorem trivialModule_translate (g : G) (T : D) :
    (trivialModule (𝕜 := 𝕜) B ι G).translate g T = T := Subtype.ext (ContinuousLinearMap.ext fun _ => rfl)

variable [SeparableSpace B]

theorem freeModule_countablyGenerated : (H).CountablyGenerated :=
  Coproduct.countablyGenerated (copies (𝕜 := 𝕜) B ι) (fun _ =>
    self_countablyGenerated (B := B) (dense_products (𝕜 := 𝕜) B))

def relativeProjectionCycle (p q : M) (hp : p*p=p) (hq : q*q=q)
    (he : ∀ i j,(p i j).fst=(q i j).fst) :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction 𝕜 G 𝕜)
      (IsometricAction.trivial : IsometricAction 𝕜 G B) :=
  Criterion.Haar.greenRelativeProjectionCycle (trivialModule B ι G)
    (freeModule_countablyGenerated (𝕜 := 𝕜) B ι) (matrixProjection B ι p) (matrixProjection B ι q)
    (matrixProjection_idem B ι p hp) (matrixProjection_idem B ι q hq)
    (matrixProjection_star B ι p hp) (matrixProjection_star B ι q hq)
    (fun g => trivialModule_translate B ι G g _) (fun g => trivialModule_translate B ι G g _)
    (matrixProjection_compact B ι p q hp hq he)

end Bost.KK.ScalarIndex
