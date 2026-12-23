module

public import Bost.Lafforgue.Poincare.ActionFib
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.StarSubalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

open scoped InnerProductSpace

namespace Bost.Lafforgue.Dirac

open Bost.Lafforgue

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

noncomputable instance instInnerProductSpaceLam : InnerProductSpace ℂ (Lam W) :=
  PiLp.innerProductSpace (𝕜 := ℂ) fun k : Fin (Module.finrank ℝ W + 1) => Fib W k

instance instFiniteDimensionalLam : FiniteDimensional ℂ (Lam W) :=
  inferInstanceAs (FiniteDimensional ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ W + 1) => Fib W k))

instance instCompleteSpaceLam : CompleteSpace (Lam W) :=
  FiniteDimensional.complete ℂ (Lam W)

omit [FiniteDimensional ℝ W] in
theorem extMul_add (v : W) {k : ℕ} (ω η : Alt W k) :
    extMul v (ω + η) = extMul v ω + extMul v η := by
  ext x
  simp [extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.sum_add_distrib,
    smul_add]

omit [FiniteDimensional ℝ W] in
theorem extMul_smul (v : W) {k : ℕ} (c : ℂ) (ω : Alt W k) :
    extMul v (c • ω) = c • extMul v ω := by
  have e : (innerSL ℝ v).smulRight (c • ω) = c • (innerSL ℝ v).smulRight ω := by
    ext y z
    simp [smul_comm c]
  simp only [extMul]
  rw [e]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul c _

omit [FiniteDimensional ℝ W] in
theorem extMul_add_left (v w : W) {k : ℕ} (ω : Alt W k) :
    extMul (v + w) ω = extMul v ω + extMul w ω := by
  ext x
  simp [extMul, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.sum_add_distrib,
    add_smul, smul_add]

omit [FiniteDimensional ℝ W] in
theorem extMul_smul_left (c : ℝ) (v : W) {k : ℕ} (ω : Alt W k) :
    extMul (c • v) ω = (c : ℂ) • extMul v ω := by
  have e : (innerSL ℝ (c • v)).smulRight ω = (c : ℂ) • (innerSL ℝ v).smulRight ω := by
    ext y z
    simp [mul_smul]
  simp only [extMul]
  rw [e]
  exact ContinuousAlternatingMap.alternatizeUncurryFin_smul (c : ℂ) _

noncomputable def extFun (w : W) (x : (k : Fin (Module.finrank ℝ W + 1)) → Fib W k) :
    (k : Fin (Module.finrank ℝ W + 1)) → Fib W k
  | ⟨0, _⟩ => 0
  | ⟨k + 1, h⟩ => toFib W (k + 1) (extMul w ((toFib W k).symm (x ⟨k, by omega⟩)))

theorem extFun_add (w : W) (x y : (k : Fin (Module.finrank ℝ W + 1)) → Fib W k) :
    extFun w (x + y) = extFun w x + extFun w y := by
  funext ⟨k, hk⟩
  rcases k with _ | k
  · show (0 : Fib W 0) = 0 + 0
    simp
  · simp [extFun, extMul_add]

theorem extFun_smul (w : W) (c : ℂ) (x : (k : Fin (Module.finrank ℝ W + 1)) → Fib W k) :
    extFun w (c • x) = c • extFun w x := by
  funext ⟨k, hk⟩
  rcases k with _ | k
  · show (0 : Fib W 0) = c • 0
    simp
  · simp [extFun, extMul_smul]

noncomputable def extL (w : W) : Lam W →ₗ[ℂ] Lam W where
  toFun x := WithLp.toLp 2 (extFun w (WithLp.ofLp x))
  map_add' x y := by
    rw [WithLp.ofLp_add, extFun_add, WithLp.toLp_add]
  map_smul' c x := by
    rw [WithLp.ofLp_smul, extFun_smul, WithLp.toLp_smul]
    rfl

noncomputable def extC (w : W) : Lam W →L[ℂ] Lam W := LinearMap.toContinuousLinearMap (extL w)

noncomputable def cliff (w : W) : Lam W →L[ℂ] Lam W :=
  extC w + star (extC w)

theorem isSelfAdjoint_cliff (w : W) : IsSelfAdjoint (cliff w) := by
  exact IsSelfAdjoint.add_star_self (extC w)

noncomputable def ClAlg (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] : StarSubalgebra ℂ (Lam W →L[ℂ] Lam W) :=
  StarAlgebra.adjoin ℂ (Set.range (cliff (W := W)))

instance isClosed_ClAlg : IsClosed (ClAlg W : Set (Lam W →L[ℂ] Lam W)) :=
  (ClAlg W).toSubalgebra.toSubmodule.closed_of_finiteDimensional

theorem cliff_mem (w : W) : cliff w ∈ ClAlg W :=
  StarAlgebra.subset_adjoin ℂ _ ⟨w, rfl⟩

theorem pt_trL_id (a : Lam W) : pt_trL (ContinuousLinearMap.id ℝ W) a = a := by
  have h : ∀ k (x : Fib W k), pt_trF (ContinuousLinearMap.id ℝ W) x = x := fun k x => by
    simp only [pt_trF]
    rw [show ((toFib W k).symm x).compContinuousLinearMap (ContinuousLinearMap.id ℝ W) =
      (toFib W k).symm x by ext; simp]
    simp
  simp only [pt_trL, h]

noncomputable def lamIso (u : W ≃ₗᵢ[ℝ] W) : Lam W ≃ₗᵢ[ℂ] Lam W where
  toFun := pt_trL (u.symm : W →L[ℝ] W)
  invFun := pt_trL (u : W →L[ℝ] W)
  map_add' := pt_trL_add _
  map_smul' := pt_trL_smul _
  left_inv a := by
    rw [pt_trL_comp, show (u.symm : W →L[ℝ] W).comp (u : W →L[ℝ] W) =
      ContinuousLinearMap.id ℝ W by ext; simp, pt_trL_id]
  right_inv a := by
    rw [pt_trL_comp, show (u : W →L[ℝ] W).comp (u.symm : W →L[ℝ] W) =
      ContinuousLinearMap.id ℝ W by ext; simp, pt_trL_id]
  norm_map' a := pt_norm_trL _ (fun v => u.symm.norm_map v) a

theorem lamIso_apply (u : W ≃ₗᵢ[ℝ] W) (a : Lam W) :
    lamIso u a = pt_trL (u.symm : W →L[ℝ] W) a := rfl

omit [FiniteDimensional ℝ W] in
theorem extMul_comp (u : W ≃ₗᵢ[ℝ] W) (w : W) {k : ℕ} (ω : Alt W k) :
    (extMul w ω).compContinuousLinearMap (u.symm : W →L[ℝ] W) =
      extMul (u w) (ω.compContinuousLinearMap (u.symm : W →L[ℝ] W)) := by
  ext v
  simp only [extMul, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : inner ℝ w ((u.symm : W →L[ℝ] W) (v i)) = inner ℝ (u w) (v i) := by
    rw [← u.inner_map_map w]
    simp
  simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_apply]
  rw [e]
  rfl

theorem lamIso_extC (u : W ≃ₗᵢ[ℝ] W) (w : W) (a : Lam W) :
    lamIso u (extC w a) = extC (u w) (lamIso u a) := by
  rw [lamIso_apply, lamIso_apply]
  change pt_trL _ (WithLp.toLp 2 (extFun w (WithLp.ofLp a))) =
    WithLp.toLp 2 (extFun (u w) (WithLp.ofLp (pt_trL _ a)))
  simp only [pt_trL, WithLp.ofLp_toLp]
  congr 1
  funext ⟨k, hk⟩
  rcases k with _ | k
  · show pt_trF _ (0 : Fib W 0) = 0
    simp only [pt_trF, map_zero]
    rw [show ((0 : Alt W 0)).compContinuousLinearMap ((u.symm : W →L[ℝ] W)) = 0 by ext; simp]
    simp
  · simp only [extFun, pt_trF, LinearEquiv.symm_apply_apply]
    rw [extMul_comp]

theorem lamIso_mul_extC (u : W ≃ₗᵢ[ℝ] W) (w : W) :
    (lamIso u).conjStarAlgEquiv (extC w) = extC (u w) := by
  ext a
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, lamIso_extC,
    LinearIsometryEquiv.apply_symm_apply]

theorem lamIso_cliff (u : W ≃ₗᵢ[ℝ] W) (w : W) :
    (lamIso u).conjStarAlgEquiv (cliff w) = cliff (u w) := by
  let f : (Lam W →L[ℂ] Lam W) ≃⋆ₐ[ℂ] (Lam W →L[ℂ] Lam W) := (lamIso u).conjStarAlgEquiv
  change f.toFun (extC w + star (extC w)) = extC (u w) + star (extC (u w))
  have h : f.toFun (extC w) = extC (u w) := lamIso_mul_extC u w
  calc
    _ = f.toFun (extC w)+f.toFun (star (extC w)) :=
      f.toStarRingEquiv.toRingEquiv.map_add' (extC w) (star (extC w))
    _ = f.toFun (extC w)+star (f.toFun (extC w)) :=
      congrArg (f.toFun (extC w) + ·) (f.toStarRingEquiv.map_star' (extC w))
    _ = _ := by rw [h]

theorem map_ClAlg (u : W ≃ₗᵢ[ℝ] W) {T : Lam W →L[ℂ] Lam W} (hT : T ∈ ClAlg W) :
    (lamIso u).conjStarAlgEquiv T ∈ ClAlg W := by
  have h : ClAlg W ≤ (ClAlg W).comap (lamIso u).conjStarAlgEquiv.toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ ⟨w, rfl⟩
    change (lamIso u).conjStarAlgEquiv (cliff w) ∈ ClAlg W
    rw [lamIso_cliff]
    exact cliff_mem _
  exact h hT

end Bost.Lafforgue.Dirac
