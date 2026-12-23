module

public import Bost.KK.RealTensor.StableBound
public import Bost.KK.RealTensor.StableMultiplier
public import Bost.KK.RealTensor.StableCompact
public import Bost.KK.RealTensor.StableGeneric

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.RealTensor

open Analytic Statement Criterion.Universal

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

variable (A : Obj.{u} ℝ G)

theorem corner_hom_isometry {X K : Obj.{u} ℝ PUnit.{1}} (j : EquivHom X K) (D : CornerData X)
    (κ : K.alg.carrier →⋆ₙₐ[ℝ] D.E.hilbert.adjointable)
    (hj : ∀ b, κ (j.toHom b) = CornerData.cornerAdj D b) (x : Product X A) :
    ‖map j.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier) x‖ = ‖x‖ :=
  le_antisymm (RealCStar.norm_map_le (𝕜 := ℝ) (isCStar _ _)
      (map j.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier)) x)
    (norm_le_norm_map_corner A D κ j.toHom hj x)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem coefficientHom_isIso_of_corner {X K : Obj.{u} ℝ PUnit.{1}} (j : EquivHom X K)
    (P : CoefficientProjection K.alg.carrier)
    (hj : ∀ b, P.op (j.toHom b) = j.toHom b)
    (hiso : ∀ x : Product X A, ‖map j.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier) x‖ = ‖x‖)
    (hsurj : ∀ k, ∃ b, j.toHom b = P.op (star (P.op (star k))))
    (hK : ∀ (Z : Submodule ℝ K.alg.carrier), IsClosed (Z : Set K.alg.carrier) →
      (∀ k l, star (P.op (star k)) * P.op l ∈ Z) → ∀ m, m ∈ Z) :
    IsIso (ofHom (coefficientHom A j)) := by
  let Q := cornerMultiplier A K P
  let J : Product X A →⋆ₙₐ[ℝ] Product K A :=
    map j.toHom (NonUnitalStarAlgHom.id ℝ A.alg.carrier)
  have hmem (x : Product X A) : J x ∈ Q.cornerAlgebra :=
    ⟨productProjection_coefficient P j.toHom hj x,
      productProjectionRight_coefficient P j.toHom hj x⟩
  let e : EquivHom (object X A) Q.cornerObject :=
    { toHom :=
        { toFun := fun x => ⟨J x, hmem x⟩
          map_smul' := fun r x => Subtype.ext (map_smul J r x)
          map_zero' := Subtype.ext (map_zero J)
          map_add' := fun x y => Subtype.ext (map_add J x y)
          map_mul' := fun x y => Subtype.ext (map_mul J x y)
          map_star' := fun x => Subtype.ext (map_star J x) }
      equivariant := fun g x => Subtype.ext ((coefficientHom A j).equivariant g x) }
  have he : Function.Bijective e.toHom := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · have hJ : Isometry J := AddMonoidHomClass.isometry_of_norm J hiso
      exact hJ.injective (congrArg Subtype.val h)
    · obtain ⟨x, hx⟩ := productProjection_mem_range P j.toHom hiso hsurj
        (show Product K A from z.val)
      refine ⟨x, Subtype.ext (hx.trans ?_)⟩
      have h₁ : productProjectionRight P (show Product K A from z.val) =
          (show Product K A from z.val) := z.property.2
      have h₂ : productProjection P (show Product K A from z.val) =
          (show Product K A from z.val) := z.property.1
      rw [h₁]
      exact h₂
  have h : ofHom (coefficientHom A j) =
      (MeyerNest.KKCone.isoOfBijective e he).hom ≫ ofHom Q.cornerInclusion := by
    change _ = ofHom e ≫ ofHom Q.cornerInclusion
    rw [← ofHom_comp]
    exact congrArg ofHom (EquivHom.ext fun _ => rfl)
  have hfull : Dense (Submodule.span ℝ (Set.range fun q : Q.moduleSub × Q.moduleSub =>
      q.1.val * star q.2.val) : Set (object K A).alg.carrier) := by
    refine (productProjection_full (A := A.alg.carrier) P A.admissible.2.1 hK).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨(⟨a.val, (Q.mem_moduleSub _).2 a.property⟩,
      ⟨b.val, (Q.mem_moduleSub _).2 b.property⟩), rfl⟩
  have := Q.cornerInclusion_isIso hfull
  rw [h]
  infer_instance

theorem functor_moritaStable : MoritaStable (functor A) := by
  intro X D
  exact coefficientHom_isIso_of_corner A D.corner (cornerCoefficientProjection D)
    (cornerLeft_corner D)
    (corner_hom_isometry A D.corner D (compactCoefficient D) (compactCoefficient_corner D))
    (corner_compression_surj D) (corner_compact_dense D)

end Bost.KK.RealTensor
