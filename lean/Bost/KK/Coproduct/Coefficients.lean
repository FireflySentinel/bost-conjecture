module

public import Bost.LocallyCompact.C0CoefficientSumCoordinates
public import Bost.Analytic.CrossedInvolution
public import Bost.KK.RealCStar.ClosedSubalgebra

@[expose] public noncomputable section

open scoped Classical ENNReal
namespace Bost.KK.Coproduct

open Statement LocallyCompact RealCStar

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} {A : ι → Type u}
  [∀ i, NonUnitalNormedRing (A i)] [∀ i, StarRing (A i)] [∀ i, CStarRing (A i)]
  [∀ i, NormedSpace 𝕜 (A i)] [∀ i, StarModule 𝕜 (A i)] [∀ i, IsScalarTower 𝕜 (A i) (A i)]
  [∀ i, SMulCommClass 𝕜 (A i) (A i)] [∀ i, CompleteSpace (A i)]

theorem quasi_bound {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
    [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
    [CompleteSpace B] (h : IsCStar 𝕜 B) (a y : B)
    (hy : y + star a * a + star a * a * y = 0) : ‖y‖ ≤ ‖star a * a‖ := by
  have he : y + star a * a * y = -(star a * a) := eq_neg_of_add_eq_zero_left (by
    rw [add_right_comm]; exact hy)
  have hp : IsPos (star y * (y + star a * a * y) - star y * y) := by
    rw [mul_add, add_sub_cancel_left, ← mul_assoc, ← mul_assoc, ← star_mul, mul_assoc]
    exact isPos_star_mul_self (a*y)
  have hn := IsPos.norm_le h (isPos_star_mul_self y) hp
  rw [he, CStarRing.norm_star_mul_self] at hn
  rcases (norm_nonneg y).eq_or_lt with h₀ | h₀
  · rw [← h₀]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ h₀
  exact hn.trans ((norm_mul_le _ _).trans_eq (by rw [norm_star, norm_neg]))

theorem bounded_isCStar (h : ∀ i, IsCStar 𝕜 (A i)) : IsCStar 𝕜 (lp A ∞) := by
  apply isCStar_iff_quasi.mpr
  intro a
  choose y hy hy' using fun i => isCStar_iff_quasi.mp (h i) (a i)
  have hb : Memℓp y ∞ := by
    refine memℓp_infty_iff.mpr ⟨‖star a * a‖, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (quasi_bound (h i) _ _ (hy i)).trans
      (lp.norm_apply_le_norm ENNReal.top_ne_zero (star a * a) i)
  exact ⟨⟨y,hb⟩, lp.ext (funext hy), lp.ext (funext hy')⟩

local notation "C" => c0CoefficientSum (𝕜 := 𝕜) (A := A)

omit [∀ (i : ι), IsScalarTower 𝕜 (A i) (A i)] [∀ (i : ι), SMulCommClass 𝕜 (A i) (A i)] in
omit [∀ (i : ι), StarModule 𝕜 (A i)] [∀ (i : ι), CompleteSpace (A i)] in
theorem star_mem (x : C) : star x.val ∈ C := by
  let S : Set ↥C := {x | star x.val ∈ C}
  have hs : IsClosed S := isClosed_c0CoefficientSum.preimage (continuous_star.comp continuous_subtype_val)
  apply closure_minimal ?_ hs (dense_iUnion_c0CoefficientStage x)
  intro y hy
  obtain ⟨s, hw⟩ := Set.mem_iUnion.mp hy
  change star y.val ∈ C
  have hf : star y.val ∈ finiteCoefficientSections (𝕜 := 𝕜) s := by
    intro i hi
    rw [lp.star_apply, show y.val i = 0 from hw i hi, star_zero]
  exact subset_closure ⟨s,hf⟩

def coefficients : NonUnitalStarSubalgebra 𝕜 (lp A ∞) where
  __ := C
  star_mem' hx := star_mem ⟨_,hx⟩

theorem coefficients_isCStar (h : ∀ i, IsCStar 𝕜 (A i)) :
    IsCStar 𝕜 (coefficients (𝕜 := 𝕜) (A := A)) := by
  let : NormedSpace ℝ (lp A ∞) := NormedSpace.restrictScalars ℝ 𝕜 _
  let : IsScalarTower ℝ 𝕜 (lp A ∞) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let : IsScalarTower ℝ (lp A ∞) (lp A ∞) :=
    ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩
  let : SMulCommClass ℝ (lp A ∞) (lp A ∞) :=
    ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩
  let : StarModule ℝ (lp A ∞) := starModule_real (𝕜 := 𝕜)
  exact closed_isCStar coefficients isClosed_c0CoefficientSum (bounded_isCStar h)

end Bost.KK.Coproduct
