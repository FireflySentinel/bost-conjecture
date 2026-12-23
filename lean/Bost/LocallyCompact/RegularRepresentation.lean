module

public import Bost.LocallyCompact.IntegratedRepresentation
public import Bost.Analytic.CrossedInvolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter ContinuousLinearMap
open scoped ENNReal Topology InnerProductSpace

namespace Bost.LocallyCompact

variable {𝕜 G A H : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [R1Space G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [NormedSpace ℝ H] [CompleteSpace H]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] (μ : Measure G) [IsMulLeftInvariant μ]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (ρ : A →ₙₐ[𝕜] (H →L[𝕜] H)) (hρ : ∀ a, ‖ρ a‖ ≤ ‖a‖)

abbrev HaarL2 := Lp H 2 μ

local notation "V" => HaarL2 (H := H) μ

def haarRegularShift (g : G) : V →ₗᵢ[𝕜] V :=
  Lp.compMeasurePreservingₗᵢ 𝕜 (fun h => g⁻¹ * h) (measurePreserving_mul_left μ g⁻¹)

omit [SecondCountableTopology G] [R1Space G] [NormedSpace ℝ H] [CompleteSpace H] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem haarRegularShift_ae (g : G) (v : V) :
    (haarRegularShift (𝕜 := 𝕜) μ g v : G → H) =ᵐ[μ] fun h => v (g⁻¹ * h) :=
  Lp.coeFn_compMeasurePreserving _ _

omit [SecondCountableTopology G] [R1Space G] [NormedSpace ℝ H] [CompleteSpace H] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
@[simp] theorem haarRegularShift_one (v : V) : haarRegularShift (𝕜 := 𝕜) μ 1 v = v := by
  apply Lp.ext
  filter_upwards [haarRegularShift_ae (𝕜 := 𝕜) μ 1 v] with h hh
  simpa only [inv_one, one_mul] using hh

omit [SecondCountableTopology G] [R1Space G] [NormedSpace ℝ H] [CompleteSpace H] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem haarRegularShift_mul (g k : G) (v : V) :
    haarRegularShift (𝕜 := 𝕜) μ (g * k) v = haarRegularShift (𝕜 := 𝕜) μ g (haarRegularShift (𝕜 := 𝕜) μ k v) := by
  apply Lp.ext
  filter_upwards [haarRegularShift_ae (𝕜 := 𝕜) μ (g * k) v,
    haarRegularShift_ae (𝕜 := 𝕜) μ g (haarRegularShift (𝕜 := 𝕜) μ k v),
    (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (haarRegularShift_ae (𝕜 := 𝕜) μ k v)]
    with h ha hb hc
  simp only [ha, hb, hc, mul_inv_rev, mul_assoc]

omit [SecondCountableTopology G] [NormedSpace ℝ H] [CompleteSpace H] in
theorem continuous_haarRegularShift (v : V) : Continuous fun g : G => haarRegularShift (𝕜 := 𝕜) μ g v := by
  let F : C(G, C(G, G)) := (⟨fun z : G × G => z.1⁻¹ * z.2, continuous_fst.inv.mul continuous_snd⟩ : C(G × G, G)).curry
  exact continuous_const.compMeasurePreservingLp F.continuous
    (fun g => measurePreserving_mul_left μ g⁻¹) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)

private def coefficientCLM : A →L[𝕜] (H →L[𝕜] H) :=
  ({ toFun := ρ
     map_add' := map_add ρ
     map_smul' := map_smul ρ } : A →ₗ[𝕜] (H →L[𝕜] H)).mkContinuous 1
    (fun a => (hρ a).trans_eq (one_mul _).symm)

include hρ in
omit [R1Space G] [NormedSpace ℝ H] [CompleteSpace H] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem diagonal_memLp (a : A) (v : V) : MemLp (fun h : G => ρ (α h⁻¹ a) (v h)) 2 μ := by
  have hc : Continuous fun z : (H →L[𝕜] H) × H => z.1 z.2 := continuous_fst.clm_apply continuous_snd
  have hα : Continuous fun h : G => ρ (α h⁻¹ a) :=
    (coefficientCLM ρ hρ).continuous.comp ((IsometricAction.StronglyContinuous.continuous_orbit (α := α) a).comp continuous_inv)
  have hs := hc.comp_aestronglyMeasurable (hα.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable v))
  exact ((Lp.memLp v).norm.const_smul ‖a‖).mono' hs (ae_of_all _ fun h =>
    ((ρ (α h⁻¹ a)).le_opNorm (v h)).trans (mul_le_mul_of_nonneg_right
      ((hρ _).trans_eq (α.norm_apply _ _)) (norm_nonneg _)))

def haarRegularDiagonalFun (a : A) (v : V) : V :=
  (diagonal_memLp α μ ρ hρ a v).toLp fun h => ρ (α h⁻¹ a) (v h)

omit [R1Space G] [NormedSpace ℝ H] [CompleteSpace H] [μ.IsMulLeftInvariant]
    [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem haarRegularDiagonalFun_ae (a : A) (v : V) :
    (haarRegularDiagonalFun α μ ρ hρ a v : G → H) =ᵐ[μ] fun h => ρ (α h⁻¹ a) (v h) :=
  MemLp.coeFn_toLp _

omit [R1Space G] [CompleteSpace H] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] in
theorem norm_haarRegularDiagonalFun_le (a : A) (v : V) :
    ‖haarRegularDiagonalFun α μ ρ hρ a v‖ ≤ ‖a‖ * ‖v‖ := by
  rw [← norm_smul_of_nonneg (norm_nonneg a)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [haarRegularDiagonalFun_ae α μ ρ hρ a v, Lp.coeFn_smul ‖a‖ v] with h hh hs
  rw [hh, hs, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)]
  exact ((ρ (α h⁻¹ a)).le_opNorm (v h)).trans (mul_le_mul_of_nonneg_right
    ((hρ _).trans_eq (α.norm_apply _ _)) (norm_nonneg _))

def haarRegularDiagonal (a : A) : V →L[𝕜] V :=
  ({ toFun := haarRegularDiagonalFun α μ ρ hρ a
     map_add' x y := by
       apply Lp.ext
       filter_upwards [haarRegularDiagonalFun_ae α μ ρ hρ a (x + y), Lp.coeFn_add x y,
         Lp.coeFn_add (haarRegularDiagonalFun α μ ρ hρ a x) (haarRegularDiagonalFun α μ ρ hρ a y),
         haarRegularDiagonalFun_ae α μ ρ hρ a x, haarRegularDiagonalFun_ae α μ ρ hρ a y]
         with h hab had hadd hx hy
       rw [hab, had, hadd, Pi.add_apply, Pi.add_apply, hx, hy, map_add]
     map_smul' r x := by
       apply Lp.ext
       filter_upwards [haarRegularDiagonalFun_ae α μ ρ hρ a (r • x), Lp.coeFn_smul r x,
         Lp.coeFn_smul r (haarRegularDiagonalFun α μ ρ hρ a x), haarRegularDiagonalFun_ae α μ ρ hρ a x]
         with h h₁ h₂ h₃ h₄
       simp only [RingHom.id_apply] at h₃ ⊢
       rw [h₁, h₂, h₃, Pi.smul_apply, Pi.smul_apply, h₄, map_smul] } : V →ₗ[𝕜] V).mkContinuous
    ‖a‖ (norm_haarRegularDiagonalFun_le α μ ρ hρ a)

omit [R1Space G] [CompleteSpace H] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] in
theorem haarRegularDiagonal_ae (a : A) (v : V) :
    (haarRegularDiagonal α μ ρ hρ a v : G → H) =ᵐ[μ] fun h => ρ (α h⁻¹ a) (v h) :=
  haarRegularDiagonalFun_ae α μ ρ hρ a v

omit [R1Space G] [CompleteSpace H] [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop] in
theorem norm_haarRegularDiagonal_le (a : A) : ‖haarRegularDiagonal α μ ρ hρ a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_haarRegularDiagonalFun_le α μ ρ hρ a)

def haarRegularCovariant : Analytic.CovariantRepresentation α V where
  representation :=
    { toFun := haarRegularDiagonal α μ ρ hρ
      map_zero' := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [haarRegularDiagonal_ae α μ ρ hρ 0 x, Lp.coeFn_zero H 2 μ] with t ha hz
        change (haarRegularDiagonal α μ ρ hρ 0 x) t = (0 : V) t
        rw [ha, hz, map_zero, map_zero]
        rfl
      map_add' a b := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [haarRegularDiagonal_ae α μ ρ hρ (a + b) x,
          Lp.coeFn_add (haarRegularDiagonal α μ ρ hρ a x) (haarRegularDiagonal α μ ρ hρ b x),
          haarRegularDiagonal_ae α μ ρ hρ a x, haarRegularDiagonal_ae α μ ρ hρ b x] with t ha hsum hb hc
        exact ha.trans (by
          rw [map_add, map_add, _root_.add_apply]
          exact ((hsum.trans (by rw [Pi.add_apply, hb, hc]))).symm)
      map_mul' a b := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [haarRegularDiagonal_ae α μ ρ hρ (a * b) x,
          haarRegularDiagonal_ae α μ ρ hρ a (haarRegularDiagonal α μ ρ hρ b x),
          haarRegularDiagonal_ae α μ ρ hρ b x] with t ha hb hc
        change (haarRegularDiagonal α μ ρ hρ (a * b) x) t =
          (haarRegularDiagonal α μ ρ hρ a (haarRegularDiagonal α μ ρ hρ b x)) t
        rw [ha, hb, hc, map_mul, map_mul]
        rfl
      map_smul' r a := by
        apply ContinuousLinearMap.ext
        intro x
        apply Lp.ext
        filter_upwards [haarRegularDiagonal_ae α μ ρ hρ (r • a) x,
          Lp.coeFn_smul r (haarRegularDiagonal α μ ρ hρ a x), haarRegularDiagonal_ae α μ ρ hρ a x]
          with t ha hsum hb
        change (haarRegularDiagonal α μ ρ hρ (r • a) x) t = (r • haarRegularDiagonal α μ ρ hρ a x) t
        rw [ha, hsum, Pi.smul_apply, hb, α.map_smul, map_smul]
        rfl }
  group :=
    { toFun g := (haarRegularShift (𝕜 := 𝕜) μ g).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext (haarRegularShift_one (𝕜 := 𝕜) μ)
      map_mul' g k := ContinuousLinearMap.ext (haarRegularShift_mul (𝕜 := 𝕜) μ g k) }
  representation_bound := norm_haarRegularDiagonal_le α μ ρ hρ
  group_bound g := (haarRegularShift (H := H) (𝕜 := 𝕜) μ g).norm_toContinuousLinearMap_le
  covariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [haarRegularShift_ae (𝕜 := 𝕜) μ g (haarRegularDiagonal α μ ρ hρ a x),
      (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae (haarRegularDiagonal_ae α μ ρ hρ a x),
      haarRegularDiagonal_ae α μ ρ hρ (α g a) (haarRegularShift (𝕜 := 𝕜) μ g x),
      haarRegularShift_ae (𝕜 := 𝕜) μ g x] with t h₁ h₂ h₃ h₄
    change (haarRegularShift (𝕜 := 𝕜) μ g (haarRegularDiagonal α μ ρ hρ a x)) t =
      (haarRegularDiagonal α μ ρ hρ (α g a) (haarRegularShift (𝕜 := 𝕜) μ g x)) t
    rw [h₁, h₂, h₃, h₄, mul_inv_rev, inv_inv, α.mul_apply]

instance : (haarRegularCovariant α μ ρ hρ).StronglyContinuous :=
  ⟨continuous_haarRegularShift (𝕜 := 𝕜) μ⟩

section Adjoint

variable [IsScalarTower ℝ 𝕜 H]

omit [R1Space G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
omit [IsScalarTower ℝ 𝕜 H] in
theorem haarRegularCovariant_star_group (g : G) :
    star ((haarRegularCovariant α μ ρ hρ).group g) = (haarRegularCovariant α μ ρ hρ).group g⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  have h := (haarRegularShift (𝕜 := 𝕜) μ g).inner_map_map (haarRegularShift (𝕜 := 𝕜) μ g⁻¹ x) y
  rw [← haarRegularShift_mul, mul_inv_cancel, haarRegularShift_one] at h
  exact h.symm

variable [StarRing A] [α.PreservesStar] (hstar : ∀ a, ρ (star a) = star (ρ a))

omit [R1Space G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
include hstar in
omit [IsScalarTower ℝ 𝕜 H] in
theorem haarRegularCovariant_star_representation (a : A) :
    star ((haarRegularCovariant α μ ρ hρ).representation a) =
      (haarRegularCovariant α μ ρ hρ).representation (star a) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪haarRegularDiagonal α μ ρ hρ (star a) x, y⟫_𝕜 = ⟪x, haarRegularDiagonal α μ ρ hρ a y⟫_𝕜
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [haarRegularDiagonal_ae α μ ρ hρ (star a) x,
    haarRegularDiagonal_ae α μ ρ hρ a y] with t h₁ h₂
  simp only [h₁, h₂, IsometricAction.PreservesStar.map_star, hstar, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]

end Adjoint

section Completion

variable [IsScalarTower ℝ 𝕜 H]
    [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A] [CompleteSpace A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [SFinite μ]

def reducedHaarSubalgebra : NonUnitalSubalgebra 𝕜 (V →L[𝕜] V) :=
  ((haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ).range.topologicalClosure

def regularHaarComparison : HaarCrossedProduct α μ →ₙₐ[𝕜] reducedHaarSubalgebra α μ ρ hρ :=
  let f := (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ
  f.codRestrict (reducedHaarSubalgebra α μ ρ hρ) (fun a =>
    NonUnitalSubalgebra.le_topologicalClosure _ (f.mem_range_self a))

omit [IsScalarTower ℝ 𝕜 A] in
theorem norm_regularHaarComparison_le (a : HaarCrossedProduct α μ) : ‖regularHaarComparison α μ ρ hρ a‖ ≤ ‖a‖ :=
  (haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom_norm_le μ a

omit [IsScalarTower ℝ 𝕜 A] in
theorem denseRange_regularHaarComparison : DenseRange (regularHaarComparison α μ ρ hρ) := by
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hz : z.val ∈ closure (Set.range ((haarRegularCovariant α μ ρ hρ).integratedHaarAlgHom μ)) := z.property
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp hz ε hε
  exact ⟨regularHaarComparison α μ ρ hρ a, ⟨a, rfl⟩, ha⟩

end Completion
end Bost.LocallyCompact
