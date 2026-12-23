module

public import Bost.Amenable.HigsonKasparovProjectionBlocks
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace InnerProductSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gramSchmidt_orthonormal_fixed {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℝ v) (i : Fin m) :
    gramSchmidt ℝ v i = v i := by
  exact congrFun (gramSchmidt_of_orthogonal ℝ hv.2) i

theorem continuousAt_gramSchmidt_orthonormal {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℝ v) (i : Fin m) :
    ContinuousAt (fun f : Fin m → H => gramSchmidt ℝ f i) v := by
  induction i using (WellFounded.induction (r:=((· < ·) : Fin m → Fin m → Prop)) wellFounded_lt) with
  | h i ih =>
    simp_rw [gramSchmidt_def ℝ _ i,Submodule.starProjection_singleton]
    apply ContinuousAt.sub (continuous_apply i).continuousAt
    apply tendsto_finsetSum
    intro j hj
    have hji := Finset.mem_Iio.mp hj
    have hC := ih j hji
    have hD := (hC.norm.pow 2)
    have hd : (‖gramSchmidt ℝ v j‖:ℝ)^2 ≠ 0 := by rw [gramSchmidt_orthonormal_fixed v hv,hv.1]; norm_num
    exact ((hC.inner (continuous_apply i).continuousAt).div hD hd).smul hC

theorem gramSchmidtNormed_orthonormal_fixed {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℝ v) (i : Fin m) :
    gramSchmidtNormed ℝ v i = v i := by
  rw [gramSchmidtNormed,gramSchmidt_orthonormal_fixed v hv,hv.1]
  change (1:ℝ)⁻¹ • v i = v i
  rw [inv_one,one_smul]

theorem continuousAt_gramSchmidtNormed_orthonormal {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℝ v) (i : Fin m) :
    ContinuousAt (fun f : Fin m → H => gramSchmidtNormed ℝ f i) v := by
  have hC := continuousAt_gramSchmidt_orthonormal v hv i
  have hn : ‖gramSchmidt ℝ v i‖ ≠ 0 := by rw [gramSchmidt_orthonormal_fixed v hv,hv.1]; norm_num
  exact (hC.norm.inv₀ hn).smul hC

variable [SeparableSpace H]

theorem exists_orthonormal_frame_denseFiniteSpan {m : ℕ} (v : Fin m → H) (hv : Orthonormal ℝ v) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∃ w : Fin m → H, Orthonormal ℝ w ∧
      (∀ i, w i ∈ denseFiniteSpan H n) ∧ (∀ i, ‖w i-v i‖ < ε) := by
  let f (n : ℕ) (i : Fin m) := finiteProjection H n (v i)
  have hf : Tendsto f atTop (𝓝 v) := tendsto_pi_nhds.mpr fun i =>
    finiteProjection_tendsto H id tendsto_id (v i)
  have hli := hf.eventually hv.linearIndependent.eventually
  have hnear (i : Fin m) : ∀ᶠ n in atTop, ‖gramSchmidtNormed ℝ (f n) i-v i‖ < ε := by
    have h := (continuousAt_gramSchmidtNormed_orthonormal v hv i).tendsto.comp hf
    rw [gramSchmidtNormed_orthonormal_fixed v hv i] at h
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
    simpa only [Function.comp_apply,dist_eq_norm] using hn
  obtain ⟨n,hn,hε'⟩ := (hli.and (eventually_all.mpr hnear)).exists
  refine ⟨n,gramSchmidtNormed ℝ (f n),gramSchmidtNormed_orthonormal hn,?_ ,hε'⟩
  intro i
  have h : gramSchmidtNormed ℝ (f n) i ∈ Submodule.span ℝ (range (gramSchmidtNormed ℝ (f n))) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [span_gramSchmidtNormed_range,span_gramSchmidt] at h
  exact (Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact ((denseFiniteSpan H n).orthogonalProjectionOnto (v j)).property)) h

end Bost.Amenable.HigsonKasparov
