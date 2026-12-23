module

public import Bost.Criterion.Haar.RealRegularNorm
public import Bost.Criterion.Haar.RestrictedRegularNorm
public import Bost.Statement.Reduced

@[expose] public noncomputable section

open MeasureTheory MeasureTheory.Measure Complex
open scoped CStarAlgebra ComplexOrder

namespace Bost.Criterion.Haar

open LocallyCompact Statement KK.Existence KK.Complexify KTheory


universe u v

variable {G : Type v} {D B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace ℝ D] [StarModule ℝ D]
  [IsScalarTower ℝ D D] [SMulCommClass ℝ D D] [CompleteSpace D]
  (α : IsometricAction ℝ G D) [α.StronglyContinuous] [α.PreservesStar]
  [NonUnitalCStarAlgebra B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [InnerRegular μ] [SFinite μ]
  (R : RealForm D B) (hc : IsCompat (asData R) α β)

local instance realReducedCoefficientOrder : PartialOrder B := CStarAlgebra.spectralOrder _
local instance realReducedCoefficientStarOrder : StarOrderedRing B := CStarAlgebra.spectralOrderedRing _

local notation "A" => realAlgebra D α

local instance realAlgebraStronglyContinuous : (A).action.StronglyContinuous := inferInstanceAs α.StronglyContinuous
local instance realAlgebraPreservesStar : (A).action.PreservesStar := inferInstanceAs α.PreservesStar
local notation "X" => HaarCrossedProduct α μ
local notation "Y" => HaarCrossedProduct β μ
local notation "E" => HaarComplexification.equiv α β μ R
local notation "N" => universalRegularHaarComparison β μ
local notation "P" => toReduced μ A
local notation "Iₗ" => haarRealInclude (β := β) μ R
local notation "σ" => faithfulCoefficientRepresentation B

local instance realReducedNormCStar : NonUnitalCStarAlgebra ↥(UniversalReducedHaarCrossedProduct β μ) :=
  universalReducedHaarCStarAlgebra β μ

local instance realReducedNormAddComm : AddCommMonoid ↥(UniversalReducedHaarCrossedProduct β μ) :=
  (realReducedNormCStar (μ := μ) (β := β)).toNonUnitalNormedRing.toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid

local instance realReducedNormAddMonoid : AddMonoid ↥(UniversalReducedHaarCrossedProduct β μ) :=
  (realReducedNormCStar (μ := μ) (β := β)).toNonUnitalNormedRing.toNormedAddCommGroup.toAddCommGroup.toAddCommMonoid.toAddMonoid


def restrictedFaithful : RegularRep A where
  H := faithfulCoefficientHilbert B
  inner := InnerProductSpace.complexToReal
  real := NormedSpace.complexToReal
  π := restrictedRep R σ
  le a := (restrictedRep_norm R σ a).le.trans ((NonUnitalStarAlgHom.norm_apply_le σ (R.ι a)).trans_eq (R.norm_ι a))

include hc in
theorem reduced_realInclude_norm_le (a : X) : ‖N (Iₗ a)‖ ≤ ‖P a‖ := by
  have h := restrictedRegular_norm μ R hc σ a
  refine h.symm.trans_le ?_
  exact norm_regular_le_toReduced μ A a (restrictedFaithful α R)

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] [α.StronglyContinuous] [α.PreservesStar] in
private theorem regularRep_real_eq (r : RegularRep A) : r.real = r.inner.toNormedSpace := by
  apply NormedSpace.ext
  funext t x
  have h := r.tower.smul_assoc t (1 : ℝ) x
  change @SMul.smul ℝ r.H r.inner.toNormedSpace.toModule.toSMul (t * 1) x =
    @SMul.smul ℝ r.H r.real.toModule.toSMul t
      (@SMul.smul ℝ r.H r.inner.toNormedSpace.toModule.toSMul 1 x) at h
  have hone : @SMul.smul ℝ r.H r.inner.toNormedSpace.toModule.toSMul 1 x = x :=
    r.inner.toNormedSpace.toModule.one_smul x
  rw [mul_one, hone] at h
  exact h.symm

include hc in
theorem reduced_complex_re_norm_le (b : Y) : ‖P (E b).re‖ ≤ ‖N b‖ := by
  refine norm_toReduced_le_of_regular μ A (E b).re ‖N b‖ (norm_nonneg _) ?_
  intro r
  have hr := regularRep_real_eq α r
  cases r with
  | @mk H normed inner real tower complete π bound =>
    change real = inner.toNormedSpace at hr
    subst real
    have h := realRegular_norm_re μ R hc π bound b
    exact h.trans (norm_haarRegular_le_of_faithful β μ (complexRep R π) σ
      (faithfulCoefficientRepresentation_injective B) b)

include hc in
theorem reduced_complex_im_norm_le (b : Y) : ‖P (E b).im‖ ≤ ‖N b‖ := by
  refine norm_toReduced_le_of_regular μ A (E b).im ‖N b‖ (norm_nonneg _) ?_
  intro r
  have hr := regularRep_real_eq α r
  cases r with
  | @mk H normed inner real tower complete π bound =>
    change real = inner.toNormedSpace at hr
    subst real
    have h := realRegular_norm_im μ R hc π bound b
    exact h.trans (norm_haarRegular_le_of_faithful β μ (complexRep R π) σ
      (faithfulCoefficientRepresentation_injective B) b)

private theorem norm_decomposed_linear {S T : Type*} [NonUnitalNormedRing S] [NormedSpace ℂ S]
    [NonUnitalNormedRing T] [NormedSpace ℂ T] (f : S →ₙₐ[ℂ] T)
    {a b c : S} (h : a + I • b = c) : ‖f c‖ ≤ ‖f a‖ + ‖f b‖ := by
  rw [← h, map_add, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]

include hc in
theorem reduced_complex_norm_le (b : Y) : ‖N b‖ ≤ ‖P (E b).re‖ + ‖P (E b).im‖ := by
  have he := haarRealInclude_decompose (α := α) μ R b
  have hh := norm_decomposed_linear (N).toNonUnitalAlgHom he
  exact hh.trans (add_le_add (reduced_realInclude_norm_le α μ R hc _) (reduced_realInclude_norm_le α μ R hc _))

end Bost.Criterion.Haar
