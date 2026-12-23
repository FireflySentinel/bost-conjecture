module
public import Bost.Criterion.Universal.L2Family

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap TopologicalSpace
open scoped ENNReal

namespace Bost.Criterion.Universal.L2Module
open Analytic Statement KK.RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M N : HilbertModule 𝕜 B) {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  [SecondCountableTopology S] [PseudoMetrizableSpace S] (μ : Measure S)
  (T : S → M.V →L[𝕜] N.V) (hT : Continuous fun z : S × M.V => T z.1 z.2)
  (hTN : ∀ t, ‖T t‖ ≤ 1)

local instance l2AdjointFamilyRealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2AdjointFamilyRealTower : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "P" => l2Pre M μ
local notation "Q" => l2Pre N μ

include hT hTN in
theorem family_memLp (x : (P).X) : MemLp (fun t => T t (x t)) 2 μ := by
  have hm := hT.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable x))
  exact (Lp.memLp x).norm.mono' hm (Eventually.of_forall fun t =>
    ((T t).le_opNorm _).trans ((mul_le_mul_of_nonneg_right (hTN t) (norm_nonneg _)).trans_eq (one_mul _)))

def family (x : (P).X) : (Q).X := (family_memLp M N μ T hT hTN x).toLp _
theorem family_ae (x : (P).X) : (family M N μ T hT hTN x : S → N.V) =ᵐ[μ] fun t => T t (x t) := MemLp.coeFn_toLp _

def familyLin : (P).X →ₗ[𝕜] (Q).X where
  toFun := family M N μ T hT hTN
  map_add' x y := by
    apply Lp.ext
    filter_upwards [family_ae M N μ T hT hTN (x+y), family_ae M N μ T hT hTN x,
      family_ae M N μ T hT hTN y, Lp.coeFn_add x y,
      Lp.coeFn_add (family M N μ T hT hTN x) (family M N μ T hT hTN y)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,h₅,Pi.add_apply,Pi.add_apply,h₂,h₃,map_add]
  map_smul' r x := by
    apply Lp.ext
    filter_upwards [family_ae M N μ T hT hTN (r • x),family_ae M N μ T hT hTN x,Lp.coeFn_smul r x,
      Lp.coeFn_smul r (family M N μ T hT hTN x)] with t h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₃,h₄,Pi.smul_apply,Pi.smul_apply,h₂,map_smul]

theorem family_pair_bound (h : ∀ t x, IsPos (M.inner x x-N.inner (T t x) (T t x))) (x : (P).X) :
    ‖(Q).pair (familyLin M N μ T hT hTN x) (familyLin M N μ T hT hTN x)‖ ≤ ‖(P).pair x x‖ := by
  let z := familyLin M N μ T hT hTN x
  have hpos : IsPos ((P).pair x x-(Q).pair z z) := by
    change IsPos ((∫ t, M.inner (x t) (x t) ∂μ)-(∫ t, N.inner (z t) (z t) ∂μ))
    rw [← integral_sub (pairing_integrable M μ x x) (pairing_integrable N μ z z)]
    apply integral_isPos (Fact.out : IsCStar 𝕜 B)
    · exact (pairing_integrable M μ x x).sub (pairing_integrable N μ z z)
    · filter_upwards [family_ae M N μ T hT hTN x] with t ht
      change z t=T t (x t) at ht
      rw [ht]
      exact h t (x t)
  exact IsPos.norm_le (Fact.out : IsCStar 𝕜 B) ((Q).pair_nonneg z) hpos

def familyExtended (h : ∀ t x, IsPos (M.inner x x-N.inner (T t x) (T t x))) :
    (P).toModule.V →L[𝕜] (Q).toModule.V :=
  (P).extend Q (familyLin M N μ T hT hTN) 1 zero_le_one
    (fun x => (family_pair_bound M N μ T hT hTN h x).trans_eq (by rw [one_pow,one_mul]))

theorem familyExtended_embed (h : ∀ t x, IsPos (M.inner x x-N.inner (T t x) (T t x))) (x : (P).X) :
    familyExtended M N μ T hT hTN h ((P).embed x)=(Q).embed (family M N μ T hT hTN x) :=
  (P).extend_embed Q (familyLin M N μ T hT hTN) 1 zero_le_one _ x

variable (T' : S → N.V →L[𝕜] M.V) (hT' : Continuous fun z : S × N.V => T' z.1 z.2)
  (hT'N : ∀ t, ‖T' t‖ ≤ 1)
  (ha : ∀ t x y, N.inner (T t x) y=M.inner x (T' t y))
  (hi : ∀ t, Function.LeftInverse (T' t) (T t))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [PseudoMetrizableSpace S] in
include ha hi in
theorem familyIsometry_pair_bound (t : S) (x : M.V) :
    IsPos (M.inner x x-N.inner (T t x) (T t x)) := by
  rw [ha,hi t x,sub_self]
  exact ⟨0, by simp⟩

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [SecondCountableTopology S] [PseudoMetrizableSpace S] in
include ha hi in
theorem familyAdjoint_pair_bound (t : S) (y : N.V) :
    IsPos (N.inner y y-M.inner (T' t y) (T' t y)) := by
  let z := T t (T' t y)
  have hz : N.inner z y = M.inner (T' t y) (T' t y) := ha t _ _
  have hz' : N.inner y z = M.inner (T' t y) (T' t y) := by
    rw [← N.inner_star,hz,M.inner_star]
  have hzz : N.inner z z = M.inner (T' t y) (T' t y) := by
    change N.inner (T t (T' t y)) (T t (T' t y)) = _
    rw [ha,hi t]
  have he : N.inner (y-z) (y-z) = N.inner y y-M.inner (T' t y) (T' t y) := by
    rw [N.inner_sub_right]
    have hsub (a b c : N.V) : N.inner (a-b) c=N.inner a c-N.inner b c := by
      rw [← N.inner_star,N.inner_sub_right,star_sub,N.inner_star,N.inner_star]
    rw [hsub,hsub,hz,hz',hzz,sub_self,sub_zero]
  rw [← he]
  exact N.inner_positive _

include ha in
theorem familyPair_adjoint (x : (P).X) (y : (Q).X) :
    (Q).pair (familyLin M N μ T hT hTN x) y = (P).pair x (familyLin N M μ T' hT' hT'N y) := by
  apply integral_congr_ae
  filter_upwards [family_ae M N μ T hT hTN x, family_ae N M μ T' hT' hT'N y] with t hx hy
  change N.inner (family M N μ T hT hTN x t) (y t)=M.inner (x t) (family N M μ T' hT' hT'N y t)
  rw [hx,hy,ha]

include ha in
theorem familyExtended_adjoint
    (h : ∀ t x, IsPos (M.inner x x-N.inner (T t x) (T t x)))
    (h' : ∀ t y, IsPos (N.inner y y-M.inner (T' t y) (T' t y)))
    (x : (P).toModule.V) (y : (Q).toModule.V) :
    (Q).toModule.inner (familyExtended M N μ T hT hTN h x) y =
      (P).toModule.inner x (familyExtended N M μ T' hT' hT'N h' y) :=
  (P).inner_extend_adjoint Q (familyLin M N μ T hT hTN) 1 zero_le_one _
    (familyLin N M μ T' hT' hT'N) 1 zero_le_one _ (familyPair_adjoint M N μ T hT hTN T' hT' hT'N ha) x y

include hi in
theorem family_inverse (x : (P).X) :
    family N M μ T' hT' hT'N (family M N μ T hT hTN x)=x := by
  apply Lp.ext
  filter_upwards [family_ae N M μ T' hT' hT'N (family M N μ T hT hTN x),family_ae M N μ T hT hTN x] with t h₁ h₂
  rw [h₁,h₂,hi t]

include hi in
theorem familyExtended_inverse
    (h : ∀ t x, IsPos (M.inner x x-N.inner (T t x) (T t x)))
    (h' : ∀ t y, IsPos (N.inner y y-M.inner (T' t y) (T' t y))) :
    Function.LeftInverse (familyExtended N M μ T' hT' hT'N h') (familyExtended M N μ T hT hTN h) := by
  intro x
  refine isClosed_property (P).denseRange_embed
    (isClosed_eq ((familyExtended N M μ T' hT' hT'N h').continuous.comp
      (familyExtended M N μ T hT hTN h).continuous) continuous_id) (fun z => ?_) x
  change familyExtended N M μ T' hT' hT'N h' (familyExtended M N μ T hT hTN h ((P).embed z))=(P).embed z
  rw [familyExtended_embed,familyExtended_embed,family_inverse M N μ T hT hTN T' hT' hT'N hi]

end Bost.Criterion.Universal.L2Module
