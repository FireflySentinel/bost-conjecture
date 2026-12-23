module

public import Bost.Amenable.HigsonKasparovBlockRecognize
public import Bost.Amenable.HigsonKasparovAmbientCoordinates

@[expose] public noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable {m n : ℕ}

theorem orthonormal_frame (e : RealVec m →ₗᵢ[ℝ] RealVec (m+n)) :
    Orthonormal ℝ (fun j : Fin m => e (EuclideanSpace.single j 1)) := by
  exact EuclideanSpace.orthonormal_single.comp_linearIsometry e

theorem exists_frame_extension (e : RealVec m →ₗᵢ[ℝ] RealVec (m+n)) :
    ∃ u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n), ∀ x, u (leftCoordinateIncl m n x) = e x := by
  classical
  let j : Fin m → Fin (m+n) := Fin.castAdd n
  let f : Fin (m+n) → RealVec (m+n) := fun i =>
    if h : i ∈ range j then e (EuclideanSpace.single (Classical.choose h) 1) else 0
  have hf (i : Fin m) : f (j i) = e (EuclideanSpace.single i 1) := by
    have h : j i ∈ range j := mem_range_self i
    change (if h : j i ∈ range j then e (EuclideanSpace.single (Classical.choose h) 1) else 0) = _
    rw [dite_eq_left h]
    have he : Classical.choose h = i := (Fin.castAdd_injective m n) (Classical.choose_spec h)
    rw [he]
  let q : Fin m ≃ range j := Equiv.ofInjective j (Fin.castAdd_injective m n)
  have ho : Orthonormal ℝ ((range j).domRestrict f) := by
    have hq : (fun i : Fin m => e (EuclideanSpace.single i 1)) ∘ q.symm = (range j).domRestrict f := by
      funext i
      obtain ⟨i,rfl⟩ := q.surjective i
      rw [Function.comp_apply,Equiv.symm_apply_apply]
      exact (hf i).symm
    rw [← hq]
    exact (orthonormal_frame e).comp q.symm q.symm.injective
  have hc : Module.finrank ℝ (RealVec (m+n)) = Fintype.card (Fin (m+n)) := finrank_euclideanSpace
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq hc
  let u := ((EuclideanSpace.basisFun (Fin (m+n)) ℝ).equiv b (Equiv.refl _))
  refine ⟨u,?_⟩
  have hL : u.toLinearEquiv.toLinearMap.comp (leftCoordinateIncl m n).toLinearMap = e.toLinearMap := by
    apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    change u (leftCoordinateIncl m n (EuclideanSpace.single i 1)) = e (EuclideanSpace.single i 1)
    rw [leftCoordinateIncl_single]
    have hbu : u (EuclideanSpace.single (i.castAdd n) 1) = b (i.castAdd n) := by
      simpa only [EuclideanSpace.basisFun_apply,Equiv.refl_apply,u] using
        (OrthonormalBasis.equiv_apply_basis (EuclideanSpace.basisFun (Fin (m+n)) ℝ) b (Equiv.refl _) (i.castAdd n))
    rw [hbu,hb _ (mem_range_self i),hf]
  intro x
  exact congrArg (fun L : RealVec m →ₗ[ℝ] RealVec (m+n) => L x) hL

def orthogonalOperators (d : ℕ) : Set (RealVec d →L[ℝ] RealVec d) :=
  {u | ∀ x, ‖u x‖ = ‖x‖}

theorem orthogonalOperators_isCompact (d : ℕ) : IsCompact (orthogonalOperators d) := by
  let _ : ProperSpace (RealVec d →L[ℝ] RealVec d) := FiniteDimensional.proper ℝ _
  have hclosed : IsClosed (orthogonalOperators d) := by
    have he : orthogonalOperators d = ⋂ x : RealVec d, {u | ‖u x‖ = ‖x‖} := by
      ext u
      simp [orthogonalOperators]
    rw [he]
    exact isClosed_iInter fun x => isClosed_eq (continuous_id.clm_apply continuous_const).norm continuous_const
  apply (isCompact_closedBall (0 : RealVec d →L[ℝ] RealVec d) 1).of_isClosed_subset hclosed
  intro u hu
  change ∀ x, ‖u x‖ = ‖x‖ at hu
  apply mem_closedBall_zero_iff.mpr
  exact ContinuousLinearMap.opNorm_le_bound u zero_le_one (fun x => by rw [hu,one_mul])

def orthogonalEquivOfOperator {d : ℕ} (u : RealVec d →L[ℝ] RealVec d) (hu : u ∈ orthogonalOperators d) :
    RealVec d ≃ₗᵢ[ℝ] RealVec d :=
  let v : RealVec d →ₗᵢ[ℝ] RealVec d := ⟨u.toLinearMap,hu⟩
  LinearIsometryEquiv.ofSurjective v (v.toLinearMap.injective_iff_surjective.mp v.injective)

theorem orthogonalEquivOfOperator_apply {d : ℕ} (u : RealVec d →L[ℝ] RealVec d) (hu : u ∈ orthogonalOperators d)
    (x : RealVec d) : orthogonalEquivOfOperator u hu x = u x := rfl

def coordinateOperator (u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n)) :
    RealVec (m+n) →L[ℝ] RealVec (m+n) := u.toLinearIsometry.toContinuousLinearMap

theorem near_frame_extension (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ e : RealVec m →ₗᵢ[ℝ] RealVec (m+n),
      (∀ i : Fin m, ‖e (EuclideanSpace.single i 1) - leftCoordinateIncl m n (EuclideanSpace.single i 1)‖ < δ) →
      ∃ u : RealVec (m+n) ≃ₗᵢ[ℝ] RealVec (m+n),
        ‖coordinateOperator u - 1‖ < ε ∧ ∀ x, u (leftCoordinateIncl m n x) = e x := by
  by_contra! h
  choose e he hbad using fun j : ℕ => h (1/(j+1:ℝ)) (by positivity)
  choose u hu using fun j : ℕ => exists_frame_extension (e j)
  let v (j : ℕ) := coordinateOperator (u j)
  have hv (j : ℕ) : v j ∈ orthogonalOperators (m+n) := (u j).norm_map
  obtain ⟨L,hL,φ,hφ,hlim⟩ := (orthogonalOperators_isCompact (m+n)).isSeqCompact hv
  let U := orthogonalEquivOfOperator L hL
  have hfix (i : Fin m) : U (leftCoordinateIncl m n (EuclideanSpace.single i 1)) =
      leftCoordinateIncl m n (EuclideanSpace.single i 1) := by
    let x := leftCoordinateIncl m n (EuclideanSpace.single i 1)
    have hl : Tendsto (fun j => u (φ j) x) atTop (𝓝 (U x)) :=
      ((ContinuousLinearMap.apply ℝ _ x).continuous.tendsto L).comp hlim
    have h1 : Tendsto (fun j => e j (EuclideanSpace.single i 1)) atTop (𝓝 x) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      refine squeeze_zero (fun j => norm_nonneg _) (fun j => (he j i).le) ?_
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := h1.comp hφ.tendsto_atTop
    have hh (j : ℕ) : u (φ j) x = e (φ j) (EuclideanSpace.single i 1) := hu (φ j) _
    exact tendsto_nhds_unique hl (by simpa only [hh,Function.comp_def] using h2)
  have hfix' (x : RealVec m) : U (leftCoordinateIncl m n x) = leftCoordinateIncl m n x := by
    have h : U.toLinearEquiv.toLinearMap.comp (leftCoordinateIncl m n).toLinearMap =
        (leftCoordinateIncl m n).toLinearMap := by
      apply (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      exact hfix i
    exact congrArg (fun f : RealVec m →ₗ[ℝ] RealVec (m+n) => f x) h
  let W (j : ℕ) := U.symm.trans (u (φ j))
  have hw (j : ℕ) : ∀ x, W j (leftCoordinateIncl m n x) = e (φ j) x := by
    intro x
    change u (φ j) (U.symm (leftCoordinateIncl m n x)) = _
    nth_rw 1 [← hfix' x]
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact hu (φ j) x
  have hnorm (j : ℕ) : ‖coordinateOperator (W j) - 1‖ ≤ ‖v (φ j)-L‖ := by
    have hEq : coordinateOperator (W j)-1 = (v (φ j)-L).comp (coordinateOperator U.symm) := by
      apply ContinuousLinearMap.ext
      intro x
      change u (φ j) (U.symm x)-x = u (φ j) (U.symm x)-U (U.symm x)
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [hEq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left (LinearIsometry.norm_toContinuousLinearMap_le U.symm.toLinearIsometry)
        (norm_nonneg _)).trans_eq (mul_one _))
  have hh := Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨j,hj⟩ := hh.exists
  obtain ⟨x,hx⟩ := hbad (φ j) (W j) ((hnorm j).trans_lt (by simpa only [dist_eq_norm,Function.comp_def] using hj))
  exact hx (hw j x)

end Bost.Amenable.HigsonKasparov
