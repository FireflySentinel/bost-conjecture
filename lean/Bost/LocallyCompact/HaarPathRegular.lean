module

public import Bost.LocallyCompact.HaarPathVectorTest
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter Bost.Analytic
open scoped ENNReal Topology

namespace Bost.LocallyCompact

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

local notation "V" => Lp A 1 μ

def pathRegularShift (g : G) : V →ₗᵢ[𝕜] V :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun h => g⁻¹*h) (measurePreserving_mul_left μ g⁻¹)

omit [SecondCountableTopology G] [R1Space G] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A]
    [CompleteSpace A] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem pathRegularShift_ae (g : G) (x : V) :
    (pathRegularShift (𝕜 := 𝕜) μ g x : G → A) =ᵐ[μ] fun h => x (g⁻¹*h) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [SecondCountableTopology G] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] in
theorem continuous_pathRegularShift (x : V) : Continuous fun g : G => pathRegularShift (𝕜 := 𝕜) μ g x := by
  let F : C(G,C(G,G)) :=
    (⟨fun z : G×G => z.1⁻¹*z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G×G,G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (1:ℝ≥0∞) ≠ ∞)

omit [R1Space G] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem pathRegularDiagonal_memLp (a : A) (x : V) : MemLp (fun g => α g⁻¹ a*x g) 1 μ := by
  have ha : Continuous (fun g : G => α g⁻¹ a) :=
    (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_inv
  exact ((Lp.memLp x).norm.const_smul ‖a‖).mono'
    (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x))
    (ae_of_all _ fun g => (norm_mul_le _ _).trans_eq (by rw [α.norm_apply]; rfl))

def pathRegularDiagonalFun (a : A) (x : V) : V :=
  (pathRegularDiagonal_memLp α μ a x).toLp (fun g => α g⁻¹ a*x g)

omit [R1Space G] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem pathRegularDiagonalFun_ae (a : A) (x : V) :
    (pathRegularDiagonalFun α μ a x : G → A) =ᵐ[μ] fun g => α g⁻¹ a*x g :=
  MemLp.coeFn_toLp _

theorem norm_pathRegularDiagonalFun_le (a : A) (x : V) :
    ‖pathRegularDiagonalFun α μ a x‖ ≤ ‖a‖*‖x‖ := by
  rw [← norm_smul_of_nonneg (norm_nonneg a)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [pathRegularDiagonalFun_ae α μ a x,Lp.coeFn_smul ‖a‖ x] with g h₁ h₂
  rw [h₁,h₂,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg a)]
  exact (norm_mul_le _ _).trans_eq (by rw [α.norm_apply])

def pathRegularDiagonal (a : A) : V →L[𝕜] V :=
  ({ toFun := pathRegularDiagonalFun α μ a
     map_add' x y := by
       apply Lp.ext
       filter_upwards [pathRegularDiagonalFun_ae α μ a (x+y),Lp.coeFn_add x y,
         Lp.coeFn_add (pathRegularDiagonalFun α μ a x) (pathRegularDiagonalFun α μ a y),
         pathRegularDiagonalFun_ae α μ a x,pathRegularDiagonalFun_ae α μ a y] with g h₁ h₂ h₃ h₄ h₅
       rw [h₁,h₂,h₃,Pi.add_apply,Pi.add_apply,h₄,h₅,mul_add]
     map_smul' c x := by
       apply Lp.ext
       filter_upwards [pathRegularDiagonalFun_ae α μ a (c • x),Lp.coeFn_smul c x,
         Lp.coeFn_smul c (pathRegularDiagonalFun α μ a x),pathRegularDiagonalFun_ae α μ a x] with g h₁ h₂ h₃ h₄
       simp only [RingHom.id_apply]
       rw [h₁,h₂,h₃,Pi.smul_apply,Pi.smul_apply,h₄,mul_smul_comm] } : V →ₗ[𝕜] V).mkContinuous ‖a‖
    (norm_pathRegularDiagonalFun_le α μ a)

theorem pathRegularDiagonal_ae (a : A) (x : V) :
    (pathRegularDiagonal α μ a x : G → A) =ᵐ[μ] fun g => α g⁻¹ a*x g :=
  pathRegularDiagonalFun_ae α μ a x

def pathRegularCovariant : CovariantRepresentation α V where
  representation :=
    { toFun := pathRegularDiagonal α μ
      map_zero' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularDiagonal_ae α μ 0 x,Lp.coeFn_zero A 1 μ] with g h₁ h₂
        change pathRegularDiagonal α μ 0 x g = (0 : V) g
        rw [h₁,h₂,map_zero,zero_mul,Pi.zero_apply]
      map_add' a b := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularDiagonal_ae α μ (a+b) x,pathRegularDiagonal_ae α μ a x,
          pathRegularDiagonal_ae α μ b x,Lp.coeFn_add (pathRegularDiagonal α μ a x) (pathRegularDiagonal α μ b x)]
          with g h₁ h₂ h₃ h₄
        change pathRegularDiagonal α μ (a+b) x g = (pathRegularDiagonal α μ a x+pathRegularDiagonal α μ b x) g
        rw [h₁,h₄,Pi.add_apply,h₂,h₃,map_add,add_mul]
      map_mul' a b := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularDiagonal_ae α μ (a*b) x,
          pathRegularDiagonal_ae α μ a (pathRegularDiagonal α μ b x),pathRegularDiagonal_ae α μ b x] with g h₁ h₂ h₃
        change pathRegularDiagonal α μ (a*b) x g = pathRegularDiagonal α μ a (pathRegularDiagonal α μ b x) g
        rw [h₁,h₂,h₃,map_mul,mul_assoc]
      map_smul' c a := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularDiagonal_ae α μ (c • a) x,pathRegularDiagonal_ae α μ a x,
          Lp.coeFn_smul c (pathRegularDiagonal α μ a x)] with g h₁ h₂ h₃
        change pathRegularDiagonal α μ (c • a) x g = (c • pathRegularDiagonal α μ a x) g
        rw [h₁,h₃,Pi.smul_apply,h₂,α.map_smul,smul_mul_assoc] }
  group :=
    { toFun g := (pathRegularShift (𝕜 := 𝕜) μ g).toContinuousLinearMap
      map_one' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularShift_ae (𝕜 := 𝕜) μ 1 x] with h hh
        change pathRegularShift (𝕜 := 𝕜) μ 1 x h = x h
        simpa only [inv_one,one_mul] using hh
      map_mul' g k := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [pathRegularShift_ae (𝕜 := 𝕜) μ (g*k) x,
          pathRegularShift_ae (𝕜 := 𝕜) μ g (pathRegularShift (𝕜 := 𝕜) μ k x),
          (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (pathRegularShift_ae (𝕜 := 𝕜) μ k x)]
          with h h₁ h₂ h₃
        change pathRegularShift (𝕜 := 𝕜) μ (g*k) x h =
          pathRegularShift (𝕜 := 𝕜) μ g (pathRegularShift (𝕜 := 𝕜) μ k x) h
        rw [h₁,h₂,h₃,mul_inv_rev,mul_assoc] }
  representation_bound a := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_pathRegularDiagonalFun_le α μ a)
  group_bound g := (pathRegularShift (A := A) (𝕜 := 𝕜) μ g).norm_toContinuousLinearMap_le
  covariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [pathRegularShift_ae (𝕜 := 𝕜) μ g (pathRegularDiagonal α μ a x),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (pathRegularDiagonal_ae α μ a x),
      pathRegularDiagonal_ae α μ (α g a) (pathRegularShift (𝕜 := 𝕜) μ g x),
      pathRegularShift_ae (𝕜 := 𝕜) μ g x] with t h₁ h₂ h₃ h₄
    change pathRegularShift (𝕜 := 𝕜) μ g (pathRegularDiagonal α μ a x) t =
      pathRegularDiagonal α μ (α g a) (pathRegularShift (𝕜 := 𝕜) μ g x) t
    rw [h₁,h₂,h₃,h₄,mul_inv_rev,inv_inv,α.mul_apply]

instance : (pathRegularCovariant α μ).StronglyContinuous :=
  ⟨continuous_pathRegularShift (𝕜 := 𝕜) μ⟩

theorem pathRegularCovariant_representation_one (hα : ∀ g, α g (1:A) = 1) :
    (pathRegularCovariant α μ).representation 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [pathRegularDiagonal_ae α μ 1 x] with g hg
  change pathRegularDiagonal α μ 1 x g = x g
  simpa only [hα,one_mul] using hg

end Bost.LocallyCompact
