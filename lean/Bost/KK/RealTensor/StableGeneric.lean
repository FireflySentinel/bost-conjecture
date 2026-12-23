module

public import Bost.KK.RealTensor.StableCorner
public import Bost.KK.RealCStar

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {K A X : Type u}
  [NonUnitalNormedRing K] [StarRing K] [CStarRing K] [NormedSpace ℝ K] [StarModule ℝ K]
  [IsScalarTower ℝ K K] [SMulCommClass ℝ K K] [CompleteSpace K]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [NonUnitalNormedRing X] [StarRing X] [CStarRing X] [NormedSpace ℝ X] [StarModule ℝ X]
  [IsScalarTower ℝ X X] [SMulCommClass ℝ X X] [CompleteSpace X]
  (P : CoefficientProjection K) (j : X →⋆ₙₐ[ℝ] K)

theorem productProjection_coefficient (hj : ∀ b, P.op (j b) = j b) (x : Carrier X A) :
    productProjection P (map j (NonUnitalStarAlgHom.id ℝ A) x) =
      map j (NonUnitalStarAlgHom.id ℝ A) x := by
  refine denseRange_tens.induction_on x (isClosed_eq
    ((productProjection P).continuous.comp (continuous_map _ _)) (continuous_map _ _))
    fun t => ?_
  induction t with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul b a =>
    rw [tens_tmul, map_tmul, productProjection_tmul, hj]

theorem productProjectionRight_coefficient (hj : ∀ b, P.op (j b) = j b) (x : Carrier X A) :
    productProjectionRight P (map j (NonUnitalStarAlgHom.id ℝ A) x) =
      map j (NonUnitalStarAlgHom.id ℝ A) x := by
  have h : star (map j (NonUnitalStarAlgHom.id ℝ A) x) =
      map j (NonUnitalStarAlgHom.id ℝ A) (star x) :=
    (map_star (map j (NonUnitalStarAlgHom.id ℝ A)) x).symm
  change star (productProjection P (star (map j (NonUnitalStarAlgHom.id ℝ A) x))) = _
  rw [h, productProjection_coefficient P j hj, ← h]
  exact star_star _

theorem productProjection_mem_range
    (hiso : ∀ x : Carrier X A, ‖map j (NonUnitalStarAlgHom.id ℝ A) x‖ = ‖x‖)
    (hsurj : ∀ k, ∃ b, j b = P.op (star (P.op (star k)))) (z : Carrier K A) :
    productProjection P (productProjectionRight P z) ∈
      Set.range (map j (NonUnitalStarAlgHom.id ℝ A)) := by
  have hJ : Isometry (map j (NonUnitalStarAlgHom.id ℝ A)) :=
    AddMonoidHomClass.isometry_of_norm (map j (NonUnitalStarAlgHom.id ℝ A)) hiso
  refine denseRange_tens.induction_on z (hJ.isClosedEmbedding.isClosed_range.preimage
    ((productProjection P).continuous.comp (productProjectionRight P).continuous)) fun t => ?_
  induction t with
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b, ?_⟩
    rw [map_add, ha, hb, map_add, map_add, map_add]
  | tmul k a =>
    obtain ⟨b, hb⟩ := hsurj k
    refine ⟨tmul b a, ?_⟩
    rw [map_tmul, tens_tmul, productProjectionRight_tmul, productProjection_tmul, hb]
    rfl

theorem productProjection_full (hA : Statement.IsCStar ℝ A)
    (hK : ∀ (Z : Submodule ℝ K), IsClosed (Z : Set K) →
      (∀ k l, star (P.op (star k)) * P.op l ∈ Z) → ∀ m, m ∈ Z) :
    Dense (Submodule.span ℝ (Set.range fun q : {y : Carrier K A // productProjectionRight P y = y} ×
      {y : Carrier K A // productProjectionRight P y = y} => q.1.val * star q.2.val) :
      Set (Carrier K A)) := by
  let S : Submodule ℝ (Carrier K A) :=
    (Submodule.span ℝ (Set.range fun q : {y : Carrier K A // productProjectionRight P y = y} ×
      {y : Carrier K A // productProjectionRight P y = y} =>
        q.1.val * star q.2.val)).topologicalClosure
  have hS : IsClosed (S : Set (Carrier K A)) := Submodule.isClosed_topologicalClosure _
  have hgen (k l : K) (a b : A) :
      tmul (star (P.op (star k)) * P.op l) (a * star b) ∈ S := by
    have h : productProjectionRight P (tmul k a) *
          star (productProjectionRight P (tmul (star l) b)) =
        tmul (star (P.op (star k)) * P.op l) (a * star b) := by
      rw [productProjectionRight_tmul, productProjectionRight_tmul, star_tmul, star_star,
        star_star, tmul_mul]
    rw [← h]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨(⟨_, productProjectionRight_idem P (tmul k a)⟩,
        ⟨_, productProjectionRight_idem P (tmul (star l) b)⟩), rfl⟩)
  have hprod (a b : A) (m : K) : tmul m (a * star b) ∈ S := by
    let L : K →ₗ[ℝ] Carrier K A := (tens K A) ∘ₗ (TensorProduct.mk ℝ K A).flip (a * star b)
    have hL : Continuous L := (continuous_tmul K A).comp (continuous_id.prodMk continuous_const)
    exact hK (S.comap L) (hS.preimage hL) (fun k l => hgen k l a b) m
  have htm (m : K) (c : A) : tmul m c ∈ S := by
    have hc : Continuous fun c : A => tmul m c :=
      (continuous_tmul K A).comp (continuous_const.prodMk continuous_id)
    let T : Submodule ℝ A := S.comap ((tens K A) ∘ₗ TensorProduct.mk ℝ K A m)
    have h : Submodule.span ℝ (Set.range fun p : A × A => p.1 * star p.2) ≤ T := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨a, b⟩, rfl⟩
      exact hprod a b m
    exact closure_minimal (s := (Submodule.span ℝ (Set.range fun p : A × A => p.1 * star p.2) :
        Set A)) h (hS.preimage hc) (RealCStar.mem_closure_span_mul_star_rclike hA c)
  have htens (t : K ⊗[ℝ] A) : tens _ _ t ∈ S := by
    induction t with
    | add s t hs ht => rw [map_add]; exact S.add_mem hs ht
    | tmul m c => exact htm m c
  have hd : Dense (S : Set (Carrier K A)) := by
    refine (denseRange_tens (D := K) (A := A)).mono ?_
    rintro _ ⟨t, rfl⟩
    exact htens t
  intro z
  have h := hd z
  rw [hS.closure_eq] at h
  exact h

end Bost.KK.RealTensor
