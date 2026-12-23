module

public import Bost.Amenable.HigsonKasparovLocalStageLimit

@[expose] public noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

def LocallyUniformUnit {X B : Type*} [TopologicalSpace X] [CStarAlgebra B] (f : ℕ → X → B) : Prop :=
  ∀ K : Set X, IsCompact K → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ K, ‖f n x-1‖ < ε

theorem locallyUniformUnit_cauchy {X B : Type*} [TopologicalSpace X] [CStarAlgebra B] {f : ℕ → X → B}
    (hf : LocallyUniformUnit f) : LocallyUniformCauchy f := by
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hf K hK (ε/2) (half_pos hε)
  refine ⟨N,fun i hi j hj x hx => ?_⟩
  calc
    _ ≤ ‖f i x-1‖+‖1-f j x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (f i x-1) (1-f j x)
    _ < ε := by rw [norm_sub_rev (1:B)]; linarith [hN i hi x hx,hN j hj x hx]

theorem locallyUniformUnit_pointwise {X B : Type*} [TopologicalSpace X] [CStarAlgebra B] {f : ℕ → X → B}
    (hf : LocallyUniformUnit f) (x : X) : Tendsto (fun n => f n x) atTop (𝓝 1) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := hf {x} isCompact_singleton ε hε
  exact ⟨N,fun n hn => by rw [dist_eq_norm]; exact hN n hn x (mem_singleton x)⟩

theorem locallyUniformUnit_comp {X Y B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CStarAlgebra B]
    {f : ℕ → Y → B} (hf : LocallyUniformUnit f) (g : X → Y) (hg : Continuous g) :
    LocallyUniformUnit (fun n x => f n (g x)) := by
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hf (g '' K) (hK.image hg) ε hε
  exact ⟨N,fun i hi x hx => hN i hi _ (mem_image_of_mem g hx)⟩

theorem locallyUniformUnit_spectral {X Y U V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CStarAlgebra U] [CStarAlgebra V] (ev : X → (U×U) →⋆ₐ[ℂ] V)
    {f : ℕ → Y → U} (hf : LocallyUniformUnit f)
    (p q : X → Y) (hp : Continuous p) (hq : Continuous q) :
    LocallyUniformUnit (fun n x => ev x (f n (p x),f n (q x))) := by
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hf (p '' K ∪ q '' K) ((hK.image hp).union (hK.image hq)) ε hε
  refine ⟨N,fun i hi x hx => ?_⟩
  rw [← map_one (ev x),← map_sub]
  refine (NonUnitalStarAlgHom.norm_apply_le (ev x).toNonUnitalStarAlgHom _).trans_lt ?_
  change max ‖f i (p x)-1‖ ‖f i (q x)-1‖ < ε
  exact max_lt (hN i hi _ (Or.inl (mem_image_of_mem p hx))) (hN i hi _ (Or.inr (mem_image_of_mem q hx)))

theorem locallyUniformUnit_bottFunction {f : ℕ → C₀(ℝ,ℂ)}
    (hf : LocallyUniformUnit (fun n x => f n x)) (m : ℕ) :
    LocallyUniformUnit (fun (n : ℕ) (x : StageSpace m) => bottFunction (f n) x) :=
  locallyUniformUnit_spectral bottSpectralEval hf bottRadius (fun x => -bottRadius x)
    (continuous_bottRadius m) (continuous_bottRadius m).neg

theorem locallyUniformUnit_stageTransition {m n : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformUnit (fun n x => f n x)) :
    LocallyUniformUnit (fun j x => stageTransition m n (f j) x) := by
  have hs := locallyUniformUnit_spectral (splitSpectralEval (m:=m) (n:=n)) hf
    splitPositive splitNegative (continuous_splitPositive m n) (continuous_splitNegative m n)
  have hc := locallyUniformUnit_comp hs (splitStageCoordinates m n) (splitStageCoordinates m n).continuous
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hc K hK ε hε
  refine ⟨N,fun i hi x hx => ?_⟩
  change ‖splitSpinHom m n (splitSpectralEval (splitStageCoordinates m n x)
    (f i (splitPositive (splitStageCoordinates m n x)),f i (splitNegative (splitStageCoordinates m n x))))-1‖ < ε
  rw [← map_one (splitSpinHom m n),← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (splitSpinHom m n).toNonUnitalStarAlgHom _).trans_lt (hN i hi x hx)

theorem locallyUniformUnit_stageAffineFunction {m : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformUnit (fun n x => f n x)) (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    LocallyUniformUnit (fun n x => stageAffineFunction u b (f n) x) := by
  have hc := locallyUniformUnit_comp hf (stageAffineHomeo u b).symm (stageAffineHomeo u b).symm.continuous
  intro K hK ε hε
  obtain ⟨N,hN⟩ := hc K hK ε hε
  refine ⟨N,fun i hi x hx => ?_⟩
  change ‖stageFiberAction u (f i ((stageAffineHomeo u b).symm x))-1‖ < ε
  rw [← map_one (stageFiberAction u),← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (stageFiberAction u).toNonUnitalStarAlgHom _).trans_lt (hN i hi x hx)

theorem locallyUniformUnit_stageOfAffineIso {m n : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformUnit (fun j x => f j x)) (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n) :
    LocallyUniformUnit (fun j x => stageOfAffineIso e (f j) x) := by
  have he := dim_eq_of_affineIso e
  subst n
  simp only [stageOfAffineIso_same]
  exact locallyUniformUnit_stageAffineFunction hf e.linearIsometryEquiv (e 0)

theorem locallyUniformUnit_affineTransition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P Q : FiniteAffineStage H} (h : P ≤ Q) {f : ℕ → finiteAffineAlg P}
    (hf : LocallyUniformUnit (fun j x => f j x)) :
    LocallyUniformUnit (fun j x => finiteAffineTransition h (f j) x) :=
  locallyUniformUnit_stageOfAffineIso (locallyUniformUnit_stageTransition hf)
    ((finiteAffineAdaptedChart H P Q h).trans (finiteAffineChart H Q).symm)

theorem tendsto_mul_stage_of_locallyUniformUnit {m : ℕ} {f : ℕ → Stage m}
    (hf : LocallyUniformUnit (fun j x => f j x)) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n, ‖f n‖ ≤ C)
    (a : Stage m) : Tendsto (fun n => f n*a) atTop (𝓝 a) := by
  have hc := cauchySeq_mul_stage_of_locallyUniform (locallyUniformUnit_cauchy hf) C hC hb a
  obtain ⟨b,hb'⟩ := cauchySeq_tendsto_of_complete hc
  have he : b = a := by
    apply ZeroAtInftyContinuousMap.ext
    intro x
    have hp : Tendsto (fun n => (f n*a) x) atTop (𝓝 (b x)) :=
      ((BoundedContinuousFunction.evalCLM ℂ x).continuous.comp ZeroAtInftyContinuousMap.isometry_toBCF.continuous).tendsto b |>.comp hb'
    have hq : Tendsto (fun n => (f n*a) x) atTop (𝓝 (a x)) := by
      have h := (locallyUniformUnit_pointwise hf x).mul_const (a x)
      change Tendsto (fun n => f n x*a x) atTop (𝓝 (a x))
      simpa only [one_mul] using h
    exact tendsto_nhds_unique hp hq
  rwa [he] at hb'

end Bost.Amenable.HigsonKasparov
