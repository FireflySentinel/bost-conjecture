module

public import Bost.RealComplex.NonUnital
public import Bost.Analytic.NonUnitalKFunctoriality
public import Bost.Analytic.IdempotentKZero

@[expose] public section

noncomputable section
open scoped Classical unitInterval Topology Topology.Homotopy
open Bost.TopK Bost.Spec Bost.Telescope Bost.Analytic GenLoop WithLp

namespace Bost.RealComplex

variable (V : Type*) [NonUnitalNormedRing V] [NormedSpace ℂ V] [IsScalarTower ℂ V V]
    [SMulCommClass ℂ V V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [IsScalarTower ℝ V V]
    [SMulCommClass ℝ V V]

variable [CompleteSpace V] (j : ℤ)

attribute [local irreducible] kEquiv Bost.TopK.map

theorem nonUnitalEquiv_idempotent (p : V) (hp : p * p = p) :
    nonUnitalEquiv V 0 (idealIdempotentKZero (𝕜 := ℝ) p hp) =
      idealIdempotentKZero (𝕜 := ℂ) p hp := by
  apply Subtype.ext
  rw [nonUnitalEquiv_val]
  change kEquiv 0 (map (inc V) 0 (classAt (𝕜 := ℝ) (j := 0) 0
    (Cubes.susp (𝕜 := ℝ) (idealIdempotentCube (𝕜 := ℝ) p hp)))) =
    classAt (𝕜 := ℂ) (j := 0) 0 (Cubes.susp (𝕜 := ℂ) (idealIdempotentCube (𝕜 := ℂ) p hp))
  refine (congrArg (kEquiv 0) (map_classAt (𝕜 := ℝ) (inc V) (j := 0) 0
    (Cubes.susp (𝕜 := ℝ) (idealIdempotentCube (𝕜 := ℝ) p hp) :
      Cubes (BanachUnitization ℝ V) (Next ℝ (Fin 1)) (axis ℝ 0 (0 + 1))))).trans ?_
  have h₁ : onCubes (inc V) (Cubes.susp (𝕜 := ℝ) (idealIdempotentCube (𝕜 := ℝ) p hp)) =
      Cubes.susp (𝕜 := ℝ) (onCubes (inc V) (idealIdempotentCube (𝕜 := ℝ) p hp)) :=
    onCubes_susp _ _
  refine (congrArg (fun q : Cubes (BanachUnitization ℂ V) (Next ℝ (Fin 1)) (axis ℝ 0 (0 + 1)) =>
    kEquiv 0 (classAt (𝕜 := ℝ) (j := 0) 0 q)) h₁).trans ?_
  refine (kEquiv_cube _).trans ?_
  congr 2
  refine GenLoop.ext _ _ fun y => Subtype.ext ?_
  change onMatrix (inc V) (idealIdempotentProjection (𝕜 := ℝ) p hp).val =
    (idealIdempotentProjection (𝕜 := ℂ) p hp).val
  have hi : inc V (includeIdeal ℝ p) = includeIdeal ℂ p := by
    change incHom V (includeIdeal ℝ p) = includeIdeal ℂ p
    rw [incHom_apply]
    apply (WithLp.equiv 1 (Unitization ℂ V)).injective
    refine Unitization.ext ?_ rfl
    change ((0 : ℝ) : ℂ) = 0
    exact Complex.ofReal_zero
  apply _root_.Matrix.ext
  rintro (a | a) (b | b)
  · change inc V ((1 : Matrix (Fin 1) (Fin 1) (BanachUnitization ℝ V)) a b) =
      (1 : Matrix (Fin 1) (Fin 1) (BanachUnitization ℂ V)) a b
    obtain rfl := Subsingleton.elim a b
    rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · exact map_zero (inc V)
  · exact map_zero (inc V)
  · exact hi

theorem nonUnitalEquiv_natural {V' : Type*} [NonUnitalNormedRing V'] [NormedSpace ℂ V']
    [IsScalarTower ℂ V' V'] [SMulCommClass ℂ V' V'] [NormedSpace ℝ V'] [IsScalarTower ℝ ℂ V']
    [IsScalarTower ℝ V' V'] [SMulCommClass ℝ V' V'] [CompleteSpace V']
    (f : V →ₙₐ[ℂ] V') (g : V →ₙₐ[ℝ] V') (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, g x = f x) (x : NonUnitalK ℝ («I» := V) j) :
    nonUnitalEquiv V' j (nonUnitalKComparisonMap g hg j x) =
      nonUnitalKComparisonMap f hf j (nonUnitalEquiv V j x) := by
  apply Subtype.ext
  let fC := unitizedComparisonContinuous f hf
  let fR := unitizedComparisonContinuous g hg
  let gC : BanachUnitization ℂ V →A[ℝ] BanachUnitization ℂ V' :=
    ⟨fC.toAlgHom.restrictScalars ℝ, fC.cont⟩
  change kEquiv j (map (inc V') j (map fR j x.val)) = map fC j (kEquiv j (map (inc V) j x.val))
  rw [← kEquiv_natural fC gC (fun _ => rfl)]
  have he : (inc V').comp fR = gC.comp (inc V) := by
    apply ContinuousAlgHom.ext
    intro z
    change incHom V' (fR z) = fC (incHom V z)
    have h₁ : fR z = toLp 1 ⟨(ofLp z).fst, g (ofLp z).snd⟩ := by
      apply (WithLp.equiv 1 (Unitization ℝ V')).injective
      refine Unitization.ext ?_ ?_
      · change (ofLp z).fst + 0 = (ofLp z).fst
        exact add_zero _
      · change 0 + g (ofLp z).snd = g (ofLp z).snd
        exact zero_add _
    have h₂ (w : BanachUnitization ℂ V) : fC w = toLp 1 ⟨(ofLp w).fst, f (ofLp w).snd⟩ := by
      apply (WithLp.equiv 1 (Unitization ℂ V')).injective
      refine Unitization.ext ?_ ?_
      · change (ofLp w).fst + 0 = (ofLp w).fst
        exact add_zero _
      · change 0 + f (ofLp w).snd = f (ofLp w).snd
        exact zero_add _
    rw [h₁, incHom_apply, incHom_apply, h₂]
    change toLp 1 _ = toLp 1 (⟨(((ofLp z).fst : ℝ) : ℂ), f (ofLp z).snd⟩ : Unitization ℂ V')
    rw [← h]
  have h₁ := DFunLike.congr_fun (map_comp (j := j) fR (inc V')) x.val
  have h₂ := DFunLike.congr_fun (map_comp (j := j) (inc V) gC) x.val
  rw [he] at h₁
  change _ = map (inc V') j (map fR j x.val) at h₁
  change _ = map gC j (map (inc V) j x.val) at h₂
  rw [← h₁, h₂]

end Bost.RealComplex
