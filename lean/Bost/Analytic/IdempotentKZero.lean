module

public import Definitions.Analytic.IdempotentKZero

public import Bost.Analytic.NonUnitalComparison
public import Bost.Analytic.RelativeRepresentatives
public import Bost.TopK.SizedMap

@[expose] public section

noncomputable section
open scoped Classical Topology.Homotopy
open Bost.TopK Bost.Spec

namespace Bost.Analytic

variable {𝕜 : Type} {A : Type*} [RCLike 𝕜] [BottData 𝕜]
variable [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)]
variable [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]

omit [BottData 𝕜] [NeZero (BottData.d 𝕜)] [NeZero (BottData.c 𝕜)] in
@[simp] theorem scalar_idealIdempotentProjection (p : A) (hp : p * p = p) :
    onProj (scalarQuotient 𝕜 (I := A)) (idealIdempotentProjection (𝕜 := 𝕜) p hp) = reference 𝕜 (Fin 1) := by
  apply Subtype.ext
  apply Matrix.ext
  rintro (i | i) (j | j) <;> simp [onProj, onMatrix, idealIdempotentProjection, reference, base,
    Matrix.one_apply]
  exact scalarQuotient_includeIdeal 𝕜 p

theorem idealIdempotentKZero_path (p : Set.Icc (0 : ℝ) 1 → A) (hp : Continuous p)
    (h : ∀ t, p t * p t = p t) :
    idealIdempotentKZero (𝕜 := 𝕜) (p 0) (h 0) = idealIdempotentKZero (p 1) (h 1) := by
  have hi : Continuous (includeIdeal 𝕜 (I := A)) :=
    (AddMonoidHomClass.isometry_of_norm (includeIdeal 𝕜 (I := A))
      (fun a : A => includeIdeal_norm 𝕜 a)).continuous
  have hP : Continuous (fun t => idealIdempotentProjection (𝕜 := 𝕜) (p t) (h t)) := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    rintro (i | i) (j | j)
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact hi.comp hp
  apply Subtype.ext
  apply classAt_hom 0
  apply Cubes.susp_hom
  refine ⟨{
    toFun := fun z => idealIdempotentProjection (𝕜 := 𝕜) (p z.1) (h z.1)
    continuous_toFun := hP.comp continuous_fst
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
    prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩

theorem idealIdempotentKZero_parameter_path {T : Type*} (p : T → A) (h : ∀ t, p t * p t = p t)
    (v : Set.Icc (0 : ℝ) 1 → T) (hv : Continuous (p ∘ v)) {a b : T}
    (h0 : v 0 = a) (h1 : v 1 = b) :
    idealIdempotentKZero (𝕜 := 𝕜) (p a) (h a) = idealIdempotentKZero (𝕜 := 𝕜) (p b) (h b) := by
  subst a
  subst b
  exact idealIdempotentKZero_path (𝕜 := 𝕜) (p ∘ v) hv (fun t => h (v t))

variable {D : Type*} [NonUnitalNormedRing D] [NormedSpace 𝕜 D]
variable [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D]

theorem map_idealIdempotentKZero (f : A →ₙₐ[𝕜] D) (hf : Continuous f) (p : A) (hp : p * p = p) :
    nonUnitalKComparisonMap f hf 0 (idealIdempotentKZero p hp) =
      idealIdempotentKZero (f p) (by rw [← map_mul, hp]) := by
  let q := unitizedComparisonContinuous f hf
  have hq : q (includeIdeal 𝕜 p) = includeIdeal 𝕜 (f p) := by
    apply WithLp.ofLp_injective 1
    change WithLp.ofLp (unitizedComparison f (includeIdeal 𝕜 p)) = _
    rw [unitizedComparison_apply]
    exact Unitization.ext rfl rfl
  let v := idealIdempotentCube (𝕜 := 𝕜) p hp
  have hp' : f p * f p = f p := by rw [← map_mul, hp]
  let v' := idealIdempotentCube (𝕜 := 𝕜) (f p) hp'
  have he : onCubes q v = v' := by
    apply GenLoop.ext
    intro z
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    change q ((idealIdempotentProjection (𝕜 := 𝕜) p hp).val i j) =
      (idealIdempotentProjection (𝕜 := 𝕜) (f p) hp').val i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [idealIdempotentProjection, Matrix.one_apply, hq]
  apply Subtype.ext
  let w : Cubes (BanachUnitization 𝕜 A) (Next 𝕜 (Fin 1)) (axis 𝕜 0 (0+1)) := Cubes.susp v
  change TopK.map q 0 (classAt (𝕜 := 𝕜) (j := 0) 0 w) = classAt (𝕜 := 𝕜) (j := 0) 0 (Cubes.susp v')
  refine (map_classAt (j := 0) q 0 w).trans ?_
  have hw : onCubes q w = Cubes.susp (onCubes q v) := onCubes_susp q v
  rw [hw, he]

theorem map_idealIdempotentKZero_eq (f : A →ₙₐ[𝕜] D) (hf : Continuous f)
    (p : A) (hp : p * p = p) (q : D) (hq : q * q = q) (he : f p = q) :
    nonUnitalKComparisonMap f hf 0 (idealIdempotentKZero p hp) = idealIdempotentKZero q hq := by
  subst q
  exact map_idealIdempotentKZero f hf p hp

end Bost.Analytic
