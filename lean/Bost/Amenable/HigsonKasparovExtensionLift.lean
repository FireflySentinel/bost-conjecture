module

public import Bost.Amenable.HigsonKasparovCrossedLift
public import Bost.Amenable.CompletelyPositiveLifting

@[expose] public section

noncomputable section
open Set Filter Topology OAI.WeakPureInfiniteness
open scoped CStarAlgebra ComplexOrder

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v w

local instance extensionMatrixRealModule {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : Type*} [Fintype n] : Module ℝ (CStarMatrix n n A) :=
  Module.complexToReal _

theorem positive_star {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    [PartialOrder A] [StarOrderedRing A] [PartialOrder B] [StarOrderedRing B]
    (f : A →L[ℂ] B) (hf : ∀ a, 0 ≤ a → 0 ≤ f a) (a : A) : f (star a) = star (f a) := by
  have hsa (h : A) (hh : IsSelfAdjoint h) : IsSelfAdjoint (f h) := by
    have he : f h = f h⁺ - f h⁻ := by rw [← map_sub, CFC.posPart_sub_negPart h hh]
    rw [he]
    exact (IsSelfAdjoint.of_nonneg (hf _ (CFC.posPart_nonneg h))).sub
      (IsSelfAdjoint.of_nonneg (hf _ (CFC.negPart_nonneg h)))
  have hr := (hsa _ (realPart a).property).star_eq
  have hi := (hsa _ (imaginaryPart a).property).star_eq
  have ha : (realPart a : A) + Complex.I • (imaginaryPart a : A) = a :=
    realPart_add_I_smul_imaginaryPart a
  conv_lhs => rw [← ha]
  conv_rhs => rw [← ha]
  rw [star_add, star_smul, (realPart a).property.star_eq, (imaginaryPart a).property.star_eq,
    map_add, map_add, map_smul, map_smul, star_add, star_smul, hr, hi]

theorem completelyPositive_gram {A F : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra F] [PartialOrder A] [StarOrderedRing A] [PartialOrder F]
    [StarOrderedRing F] (σ : A →L[ℂ] F) (hσ : CompletelyPositive σ) :
    (∀ a, σ (star a) = star (σ a)) ∧ ∀ (n : ℕ) (a : Fin n → A),
      ∃ z : CStarMatrix (Fin n) (Fin n) F,
        CStarMatrix.ofMatrix (fun i j => σ (star (a i) * a j)) = star z * z := by
  refine ⟨fun a => positive_star σ (fun x hx => ?_) a, fun n a => ?_⟩
  · have h := hσ 1 (CStarMatrix.ofMatrix fun _ _ => x) (by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have h := Lifting.matrix_gram_nonneg (B := A) (m := 1) (κ := Unit) fun _ _ => y
      simpa only [Fintype.sum_unique, ← hy] using h)
    obtain ⟨z, hz⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h
    have h1 : σ x = star (z 0 0) * z 0 0 := by
      have h2 := congrArg (fun m : CStarMatrix (Fin 1) (Fin 1) F => m 0 0) hz
      refine h2.trans ?_
      rw [CStarMatrix.mul_apply, Fin.sum_univ_one]
      rfl
    rw [h1]
    exact star_mul_self_nonneg _
  · have h1 := hσ n _ (Lifting.matrix_gram_nonneg (B := A) (m := n) (κ := Unit) fun _ i => a i)
    simp only [Fintype.sum_unique] at h1
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h1

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action}

local notation "A" => P.obj.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra

def liftOfSection {F : Type w} [NonUnitalCStarAlgebra F]     (β : IsometricAction ℂ G F)
    (q : F →⋆ₙₐ[ℂ] A) (hq : ∀ g f, q (β g f) = P.obj.alg.action g (q f))
    (ρ : F →⋆ₙₐ[ℂ] C) (hρ : ∀ g f, ρ (β g f) = E.normContinuousEndomorphismAction g (ρ f))
    (hk : ∀ f, q f = 0 → ρ f ∈ compactPart E)
    (σ : A →L[ℂ] F) (hstar : ∀ a, σ (star a) = star (σ a))
    (hσ : ∀ (n : ℕ) (a : Fin n → A), ∃ z : CStarMatrix (Fin n) (Fin n) F,
      CStarMatrix.ofMatrix (fun i j => σ (star (a i) * a j)) = star z * z)
    (hn : ‖σ‖ ≤ 1) (hs : ∀ a, q (σ a) = a) : ExtensionLift P E := by
  refine
    { lift :=
        (LinearMap.mkContinuous
          { toFun := ρ, map_add' := map_add ρ, map_smul' := map_smul ρ } 1 fun f => by
          rw [one_mul]
          exact NonUnitalStarAlgHom.norm_apply_le ρ f).comp σ
      norm_le := fun a => ?_
      map_star := fun a => ?_
      positive := fun n a y => ?_
      mul_compact := fun a b => ?_
      equivariant_compact := fun g a => ?_ }
  · refine (NonUnitalStarAlgHom.norm_apply_le ρ (σ a)).trans ?_
    exact (σ.le_opNorm a).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg a)).trans_eq
      (one_mul _))
  · change ρ (σ (star a)) = star (ρ (σ a))
    rw [hstar, map_star]
  · obtain ⟨z, hz⟩ := hσ n a
    let w : CStarMatrix (Fin n) (Fin n) C := CStarMatrix.mapₙₐ ρ z
    have hw : (CStarMatrix.ofMatrix fun i j => ρ (σ (star (a i) * a j)) :
        CStarMatrix (Fin n) (Fin n) C) = star w * w := by
      have h2 : CStarMatrix.mapₙₐ ρ
            (CStarMatrix.ofMatrix fun i j => σ (star (a i) * a j)) =
          CStarMatrix.ofMatrix fun i j => ρ (σ (star (a i) * a j)) := by
        apply CStarMatrix.ext
        intro i j
        rfl
      rw [← h2, hz, map_mul, map_star]
    have he (i j : Fin n) : (E.normContinuousEndomorphism (ρ (σ (star (a i) * a j)))).val (y j) =
        ∑ k, (star (E.normContinuousEndomorphism (w k i))).val
          ((E.normContinuousEndomorphism (w k j)).val (y j)) := by
      have h2 : ρ (σ (star (a i) * a j)) = ∑ k, star (w k i) * w k j := by
        have h3 := congrArg (fun m : CStarMatrix (Fin n) (Fin n) C => m i j) hw
        exact h3.trans (CStarMatrix.mul_apply ..)
      have h4 : E.normContinuousEndomorphism (ρ (σ (star (a i) * a j))) =
          ∑ k, star (E.normContinuousEndomorphism (w k i)) *
            E.normContinuousEndomorphism (w k j) := by
        rw [h2]
        change E.normContinuousEndomorphismsInclusion _ = _
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_star]; rfl
      have h5 : (E.normContinuousEndomorphism (ρ (σ (star (a i) * a j)))).val =
          ∑ k, (star (E.normContinuousEndomorphism (w k i)) *
            E.normContinuousEndomorphism (w k j)).val := by
        rw [h4]
        change E.hilbert.adjointable.val _ = _
        rw [map_sum]
        rfl
      rw [h5, _root_.sum_apply]
      rfl
    let v (k : Fin n) : E.hilbert.V :=
      ∑ i, (E.normContinuousEndomorphism (w k i)).val (y i)
    have hsum : ∑ i, ∑ j, E.hilbert.inner (y i)
          ((E.normContinuousEndomorphism (ρ (σ (star (a i) * a j)))).val (y j)) =
        ∑ k, E.hilbert.inner (v k) (v k) := by
      have h1 (i j : Fin n) : E.hilbert.inner (y i)
            ((E.normContinuousEndomorphism (ρ (σ (star (a i) * a j)))).val (y j)) =
          ∑ k, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i))
            ((E.normContinuousEndomorphism (w k j)).val (y j)) := by
        rw [he]
        refine (map_sum (E.hilbert.innerLinear (y i)) _ _).trans
          (Finset.sum_congr rfl fun k _ => ?_)
        exact (E.hilbert.isAdjoint_star (E.normContinuousEndomorphism (w k i)) (y i) _).symm
      have h2 (k : Fin n) : E.hilbert.inner (v k) (v k) =
          ∑ i, ∑ j, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i))
            ((E.normContinuousEndomorphism (w k j)).val (y j)) := by
        have h3 (x : E.hilbert.V) : E.hilbert.inner x (v k) =
            ∑ j, E.hilbert.inner x ((E.normContinuousEndomorphism (w k j)).val (y j)) :=
          map_sum (E.hilbert.innerLinear x) _ _
        have h4 (z : E.hilbert.V) : E.hilbert.inner (v k) z =
            ∑ i, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i)) z := by
          rw [← E.hilbert.inner_star, h3, star_sum]
          exact Finset.sum_congr rfl fun i _ => E.hilbert.inner_star _ _
        rw [h4]
        exact Finset.sum_congr rfl fun i _ => h3 _
      simp only [h1]
      calc ∑ i, ∑ j, ∑ k, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i))
            ((E.normContinuousEndomorphism (w k j)).val (y j))
          = ∑ i, ∑ k, ∑ j, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i))
              ((E.normContinuousEndomorphism (w k j)).val (y j)) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, E.hilbert.inner ((E.normContinuousEndomorphism (w k i)).val (y i))
              ((E.normContinuousEndomorphism (w k j)).val (y j)) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun k _ => (h2 k).symm
    change ∃ b, ∑ i, ∑ j, E.hilbert.inner (y i)
      ((E.normContinuousEndomorphism (ρ (σ (star (a i) * a j)))).val (y j)) = star b * b
    rw [hsum]
    change IsHSq (∑ k, E.hilbert.inner (v k) (v k))
    let : PartialOrder D.alg.carrier := CStarAlgebra.spectralOrder _
    let : StarOrderedRing D.alg.carrier := CStarAlgebra.spectralOrderedRing _
    exact (isHSq_iff _).mpr (Finset.sum_nonneg fun k _ =>
      (isHSq_iff _).mp (E.hilbert.inner_positive _))
  · change (E.normContinuousEndomorphism (ρ (σ a) * ρ (σ b) - ρ (σ (a * b)))).val ∈ _
    rw [← map_mul, ← map_sub]
    refine hk _ ?_
    rw [map_sub, map_mul, hs, hs, hs, sub_self]
  · change (E.normContinuousEndomorphism (E.normContinuousEndomorphismAction g (ρ (σ a)) -
      ρ (σ (P.obj.alg.action g a)))).val ∈ _
    rw [← hρ, ← map_sub]
    refine hk _ ?_
    rw [map_sub, hq, hs, hs, sub_self]

end Bost.Amenable.HigsonKasparov.ProperExtension
