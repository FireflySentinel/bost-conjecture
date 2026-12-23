module

public import Bost.Lafforgue.Descent.IndexUnique
public import Bost.Lafforgue.Descent.IndexNatural

@[expose] public section

noncomputable section
open scoped Topology
open WithLp ContinuousLinearMap Bost.Analytic Bost.Analytic.BanachPair Bost.TopK Bost.Spec

namespace Bost.Lafforgue

theorem isClosed_cubeBoundary {N : Type} [Fintype N] : IsClosed (Cube.boundary N) := by
  have h : Cube.boundary N = ⋃ i : N, (fun u : N → unitInterval => u i) ⁻¹'
      ({0, 1} : Set unitInterval) := by
    ext u
    simp [Cube.boundary]
  rw [h]
  exact isClosed_iUnion_of_finite fun i =>
    (isClosed_singleton.union isClosed_singleton).preimage (continuous_apply i)

variable {B B' : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B]
  [SMulCommClass ℂ B B] [CompleteSpace B]
  [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B']
  [SMulCommClass ℂ B' B'] [CompleteSpace B']
  {Z : BanachPair ℂ B} {Z' : BanachPair ℂ B'} {j : ℤ} {a : ℕ}

namespace IndexProblem

variable (π : IndexProblem Z (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1))))

theorem exists_indexData : ∃ n m : ℕ, Nonempty (IndexData π (Fin n) (Fin m)) := by
  obtain ⟨n, s, -⟩ := π.exists_stepOne isClosed_cubeBoundary one_pos
  obtain ⟨m, d, -, -⟩ := s.exists_indexData isClosed_cubeBoundary one_pos
  exact ⟨n, m, ⟨d⟩⟩

def cls : TopK.K ℂ (BanachUnitization ℂ B) j :=
  (Classical.choice π.exists_indexData.choose_spec.choose_spec).cls

theorem cls_eq {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (d : IndexData π σ τ) : π.cls = d.cls :=
  IndexData.cls_eq _ _


private def zeroStep (h : ∀ x, π.P x = π.Q x) : StepOne π (Fin 1) where
  y := fun _ => 0
  ξ := fun _ => 0
  continuous_y := continuous_const
  continuous_ξ := continuous_const
  small_v x := by
    have he : embZ (σ := Fin 1) (π.Q x).2 * embZ (π.Q x).2 = embZ (π.Q x).2 := by
      rw [← embZ_mul, π.idem_Q_right]
    rw [h x, kOp, he, he, sub_self, rowOp_zero, colOp_zero, mul_zero, sub_zero,
      mul_zero, zero_mul, norm_zero]
    exact one_pos
  boundary_y _ _ := rfl
  boundary_ξ _ _ := rfl

omit [CompleteSpace B] in
private theorem zeroStep_q (h : ∀ x, π.P x = π.Q x) (x : axis ℂ j (a+1) → unitInterval) :
    (zeroStep π h).q x = iotaD := by
  change qOp (π.P x).2 (π.Q x).2 0 0 = iotaD
  rw [h x, qOp_boundary (π.idem_Q_right x)]

private def zeroIndexData (h : ∀ x, π.P x = π.Q x) : IndexData π (Fin 1) (Fin 1) where
  toStepOne := zeroStep π h
  y' := fun _ => stdRight
  ξ' := fun _ => stdLeft
  continuous_y' := continuous_const
  continuous_ξ' := continuous_const
  small_c x := by
    rw [zeroStep_q π h, sigOp_std, sub_self, mul_zero, zero_mul, norm_zero]
    exact one_pos
  boundary_y' _ _ := rfl
  boundary_ξ' _ _ := rfl

private theorem zeroIndexData_out (h : ∀ x, π.P x = π.Q x) :
    (zeroIndexData π h).out = ContinuousMap.const _ (blockOne (Fin 1) (Fin 1)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  change outMat ((zeroStep π h).q x) (stdRight (Z := Z) (σ := Fin 1) (τ := Fin 1)) stdLeft =
    Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (BanachUnitization ℂ B)) 0 0 0
  rw [zeroStep_q π h, outMat_boundary]

theorem cls_zero (h : ∀ x, π.P x = π.Q x) : π.cls = 0 := by
  let d := zeroIndexData π h
  have hout : d.out = ContinuousMap.const _ (blockOne (Fin 1) (Fin 1)) := zeroIndexData_out π h
  rw [π.cls_eq d, IndexData.cls, IndexData.cube]
  calc
    classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube d.out (ContinuousMap.const _ (blockOne (Fin 1) (Fin 1))) _) =
        classAt (𝕜 := ℂ) (j := j) a (pairDifferenceCube d.out d.out (fun _ _ => rfl)) := by
      apply congrArg (classAt (𝕜 := ℂ) (j := j) a)
      apply GenLoop.ext
      intro x
      exact congrArg (pairDifference (d.out x)) (congrArg (fun f => f x) hout).symm
    _ = 0 := classAt_pairDifferenceCube_self (𝕜 := ℂ) (j := j) a _ _

theorem map_cls
    (π' : IndexProblem Z' (axis ℂ j (a+1) → unitInterval) (Cube.boundary (axis ℂ j (a+1))))
    (θ : B →ₙₐ[ℂ] B') (hθ : Continuous θ) (hθs : Function.Surjective θ)
    (πL : Z.Left →L[ℂ] Z'.Left) (πR : Z.Right →L[ℂ] Z'.Right) (hπR : Function.Surjective πR)
    (hcoeff : ∀ (b : B) (z : Z.Right), πR (Z.right b z) = Z'.right (θ b) (πR z))
    (hpair : ∀ (ξ : Z.Left) (z : Z.Right), Z'.pairing (πL ξ) (πR z) = θ (Z.pairing ξ z))
    (hP : ∀ x z, πR ((π.P x).2 z) = (π'.P x).2 (πR z))
    (hQ : ∀ x z, πR ((π.Q x).2 z) = (π'.Q x).2 (πR z)) :
    TopK.map (unitizedComparisonContinuous θ hθ) j π.cls = π'.cls := by
  obtain ⟨σ, τ, _, _, _, _, d, d', h⟩ :=
    π.exists_map_cls π' θ hθ hθs πL πR hπR hcoeff hpair hP hQ
  rw [π.cls_eq d, π'.cls_eq d', h]

omit [CompleteSpace B'] in
theorem map_cls_homotopy
    (Φ : unitInterval → (BanachUnitization ℂ B →A[ℂ] BanachUnitization ℂ B'))
    (hΦ : Continuous fun p : unitInterval × BanachUnitization ℂ B => Φ p.1 p.2) :
    TopK.map (Φ 0) j π.cls = TopK.map (Φ 1) j π.cls :=
  IndexData.map_cls_homotopy _ Φ hΦ

end IndexProblem

end Bost.Lafforgue
