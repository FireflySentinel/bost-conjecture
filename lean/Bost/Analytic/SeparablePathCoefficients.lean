module

public import Bost.Analytic.SectionDensity
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

@[expose] public section

noncomputable section
open Set TopologicalSpace ContinuousMap
open scoped unitInterval Polynomial

namespace Bost.Analytic

private theorem separableSpace_realPaths : SeparableSpace C(I, ℝ) := by
  let X := (Polynomial.X : ℝ[X]).toContinuousMapOn (Set.Icc 0 1)
  let S := Submodule.span ℝ (range fun n : ℕ => X ^ n)
  have hS : IsSeparable (S : Set C(I, ℝ)) := (countable_range _).isSeparable.span
  have hp (p : ℝ[X]) : p.toContinuousMapOn (Set.Icc 0 1) ∈ S := by
    let Φ := Polynomial.toContinuousMapOnAlgHom (Set.Icc (0 : ℝ) 1)
    change Φ p ∈ S
    refine p.induction_on' (fun p q hp hq => ?_) (fun n a => ?_)
    · rw [map_add]
      exact S.add_mem hp hq
    · rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      rw [show Φ (Polynomial.C a) = algebraMap ℝ C(I, ℝ) a from Φ.commutes a]
      exact S.smul_mem a (Submodule.subset_span (mem_range_self n))
  have hDense : Dense (S : Set C(I, ℝ)) := by
    intro f
    have hApprox := continuousMap_mem_polynomialFunctions_closure (0 : ℝ) 1 f
    change f ∈ closure (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(I, ℝ)) at hApprox
    apply closure_mono _ hApprox
    rw [polynomialFunctions_coe]
    rintro _ ⟨p,rfl⟩
    exact hp p
  rw [← isSeparable_univ_iff, ← dense_iff_closure_eq.mp hDense]
  exact hS.closure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def elementarySection : C(I, ℝ) →L[ℝ] V →L[ℝ] C(I, V) :=
  LinearMap.mkContinuous₂
    { toFun f :=
        { toFun v := ⟨fun t => f t • v, f.continuous.smul continuous_const⟩
          map_add' v w := ContinuousMap.ext fun t => smul_add (f t) v w
          map_smul' s v := ContinuousMap.ext fun t => smul_comm (f t) s v }
      map_add' f g := LinearMap.ext fun v => ContinuousMap.ext fun t => add_smul (f t) (g t) v
      map_smul' s f := LinearMap.ext fun v => ContinuousMap.ext fun t => mul_smul s (f t) v }
    1 (fun f v => by
      rw [one_mul]
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg f) (norm_nonneg v))).mpr
      intro t
      change ‖f t • v‖ ≤ _
      exact (norm_smul (f t) v).trans_le (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm t) (norm_nonneg v)))

theorem separableSpace_pathCoefficients [SeparableSpace V] : SeparableSpace C(I, V) := by
  let : SeparableSpace C(I, ℝ) := separableSpace_realPaths
  let E (p : C(I, ℝ) × V) := elementarySection p.1 p.2
  let S := Submodule.span ℝ (range E)
  have hE : Continuous E := (elementarySection.continuous.comp continuous_fst).clm_apply continuous_snd
  have hSep : IsSeparable (S : Set C(I, V)) := (isSeparable_range hE).span
  have hDense : DenseRange S.subtype := by
    apply denseRange_of_elementarySections S.subtype.toAddMonoidHom (id : V → V) denseRange_id
    intro f v
    exact ⟨⟨E (f,v), Submodule.subset_span (mem_range_self _)⟩, fun _ => rfl⟩
  have hSpan : Dense (S : Set C(I, V)) := fun x =>
    closure_mono (by rintro _ ⟨y,rfl⟩; exact y.property) (hDense x)
  rw [← isSeparable_univ_iff, ← dense_iff_closure_eq.mp hSpan]
  exact hSep.closure

end Bost.Analytic
