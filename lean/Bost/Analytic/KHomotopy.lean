module

public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.CoefficientMap
public import Bost.TopK.Sized

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology.Homotopy

namespace Bost.TopK

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {A D : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] [NormedRing D] [NormedAlgebra 𝕜 D]

def continuousAlgHomAt {X : Type*} [TopologicalSpace X] (f : X → A →ₐ[𝕜] D)
    (hf : Continuous fun z : X × A => f z.1 z.2) (x : X) : A →A[𝕜] D :=
  ⟨f x, hf.comp (continuous_const.prodMk continuous_id)⟩

theorem map_eq_of_algHomotopy (f : I → A →ₐ[𝕜] D)
    (hf : Continuous fun z : I × A => f z.1 z.2) (j : ℤ) :
    map (continuousAlgHomAt f hf 0) j = map (continuousAlgHomAt f hf 1) j := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a, p, rfl⟩ := exists_family x
  rw [map_classOf, map_classOf]
  apply classOf_hom
  refine Spec.post_hom (fun z => onProj (continuousAlgHomAt f hf z.1) (p z.2)) ?_
    (fun _ => rfl) (fun _ => rfl) ?_
  · apply Continuous.subtype_mk
    apply continuous_matrix
    intro i k
    exact hf.comp (continuous_fst.prodMk
      ((p.val.continuous.subtype_val.matrix_elem i k).comp continuous_snd))
  · intro t z hz
    exact (congrArg (onProj (continuousAlgHomAt f hf t)) (p.property z hz)).trans (onProj_ref _)

end Bost.TopK

namespace Bost.Analytic

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
    {A D : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [NonUnitalNormedRing D] [NormedSpace 𝕜 D] [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]

theorem nonUnitalK_map_eq_of_algHomotopy (f : I → A →ₙₐ[𝕜] D)
    (hf : Continuous fun z : I × A => f z.1 z.2) (j : ℤ) :
    nonUnitalKComparisonMap (f 0) (hf.comp (continuous_const.prodMk continuous_id)) j =
      nonUnitalKComparisonMap (f 1) (hf.comp (continuous_const.prodMk continuous_id)) j := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun (TopK.map_eq_of_algHomotopy (fun t => unitizedComparison (f t))
    (continuous_unitizedComparison_family f hf) j) x.val

variable {G : Type*} [Group G] [CompleteSpace A] [CompleteSpace D]
    {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G D}

theorem crossedNonUnitalK_map_eq_of_algHomotopy (f : I → A →ₙₐ[𝕜] D)
    (hc : Continuous fun z : I × A => f z.1 z.2)
    (hf : ∀ t a, ‖f t a‖ ≤ ‖a‖) (he : ∀ t g a, f t (α g a) = β g (f t a)) (j : ℤ) :
    nonUnitalKComparisonMap (CrossedProduct.mapCoefficients (f 0) (hf 0) (he 0))
      (CrossedProduct.continuous_coefficientLinearMap (f 0) (hf 0)) j =
    nonUnitalKComparisonMap (CrossedProduct.mapCoefficients (f 1) (hf 1) (he 1))
      (CrossedProduct.continuous_coefficientLinearMap (f 1) (hf 1)) j :=
  nonUnitalK_map_eq_of_algHomotopy (fun t => CrossedProduct.mapCoefficients (f t) (hf t) (he t))
    (CrossedProduct.continuous_mapCoefficients_family f hc hf he) j

end Bost.Analytic
