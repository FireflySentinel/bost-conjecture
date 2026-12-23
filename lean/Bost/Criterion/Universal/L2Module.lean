module
public import Bost.KK.Fiber.PreHilbert
public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public noncomputable section
open MeasureTheory Filter ContinuousLinearMap
open scoped ENNReal

namespace Bost.KK.RealCStar

open Statement

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  {S : Type*} [MeasurableSpace S] {μ : Measure S} (h : IsCStar 𝕜 B)

include h in
theorem integral_isPos (f : S → B) (hf : Integrable f μ) (hp : ∀ᵐ x ∂μ, IsPos (f x)) :
    IsPos (∫ x, f x ∂μ) := by
  let C : Set B := {a | IsPos a}
  have hs (r : ℝ) (hr : 0≤r) (a : B) (ha : a ∈ C) : r • a ∈ C := by
    change IsPos (r • a)
    rw [RCLike.real_smul_eq_coe_smul (K:=𝕜)]
    exact IsPos.smul_real ha hr
  have hc : Convex ℝ C := by
    intro a ha b hb x y hx hy _
    exact IsPos.add h (hs _ hx _ ha) (hs _ hy _ hb)
  have hclosed : IsClosed C := isClosed_isPos h
  change (∫ x, f x ∂μ) ∈ C
  by_contra hn
  obtain ⟨L,u,hu,hL⟩ := geometric_hahn_banach_point_closed hc hclosed hn
  have hz : (0:B) ∈ C := by
    change IsPos (0:B)
    exact ⟨0,by simp⟩
  have hneg : u<0 := by simpa only [map_zero] using hL 0 hz
  have hnonneg (a : B) (ha : a∈C) : 0≤L a := by
    by_contra! hbad
    let r := (|u|+1)/(-L a)
    have hr : 0≤r := div_nonneg (by positivity) (neg_nonneg.mpr hbad.le)
    have hh := hL _ (hs r hr a ha)
    rw [map_smul] at hh
    change u<r*L a at hh
    have he : r*L a= -(|u|+1) := by
      dsimp [r]
      field_simp [ne_of_lt hbad]
    rw [he,abs_of_neg hneg] at hh
    linarith
  have hI : 0≤∫ x, L (f x) ∂μ := integral_nonneg_of_ae (hp.mono fun x hx => hnonneg _ hx)
  rw [L.integral_comp_comm hf] at hI
  linarith

end Bost.KK.RealCStar

namespace Bost.Criterion.Universal.L2Module
open Analytic Statement KK.RealCStar

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  (M : HilbertModule 𝕜 B) {S : Type*} [MeasurableSpace S] (μ : Measure S)

local instance l2RealB : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ 𝕜 B
local instance l2RealTowerB : IsScalarTower ℝ 𝕜 B := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local notation "E" => Lp M.V 2 μ

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem pairing_integrable (x y : E) : Integrable (fun t => M.inner (x t) (y t)) μ := by
  have hmeas : AEStronglyMeasurable (fun t => M.inner (x t) (y t)) μ :=
    M.continuous_pairing.comp_aestronglyMeasurable ((Lp.aestronglyMeasurable x).prodMk (Lp.aestronglyMeasurable y))
  have hf : MemLp (fun t => ‖x t‖) 2 μ := (Lp.memLp x).norm
  have hg : MemLp (fun t => ‖y t‖) 2 μ := (Lp.memLp y).norm
  let : ENNReal.HolderTriple (2:ℝ≥0∞) 2 1 := inferInstance
  have hmul : Integrable (fun t => ‖x t‖*‖y t‖) μ := memLp_one_iff_integrable.mp (hf.mul hg)
  exact hmul.mono' hmeas (Eventually.of_forall fun t => M.inner_bound _ _)

def pairing (x : E) : E →ₗ[𝕜] B where
  toFun y := ∫ t, M.inner (x t) (y t) ∂μ
  map_add' y z := by
    rw [← integral_add (pairing_integrable M μ x y) (pairing_integrable M μ x z)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add y z] with t ht
    rw [ht]
    exact M.inner_add _ _ _
  map_smul' r y := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul r y] with t ht
    rw [ht,RingHom.id_apply]
    exact M.inner_smul _ _ _

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [Fact (IsCStar 𝕜 B)] in
theorem pairing_star (x y : E) : star (pairing M μ x y) = pairing M μ y x := by
  let L : B →L[ℝ] B :=
    { toFun := star
      map_add' := star_add
      map_smul' := by
        intro r a
        rw [RingHom.id_apply,RCLike.real_smul_eq_coe_smul (K:=𝕜),
          RCLike.real_smul_eq_coe_smul (K:=𝕜),star_smul,RCLike.star_def,RCLike.conj_ofReal]
      cont := continuous_star }
  change L (∫ t, M.inner (x t) (y t) ∂μ) = ∫ t, M.inner (y t) (x t) ∂μ
  rw [← L.integral_comp_comm (pairing_integrable M μ x y)]
  exact integral_congr_ae (Eventually.of_forall fun t => M.inner_star _ _)

def rightCLM (b : B) : E →L[𝕜] E := (M.right b).compLpL 2 μ
omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem rightCLM_ae (b : B) (x : E) :
    (rightCLM M μ b x : S → M.V) =ᵐ[μ] fun t => M.right b (x t) :=
  (M.right b).coeFn_compLpL x

def right : B →ₗ[𝕜] E →ₗ[𝕜] E where
  toFun b := (rightCLM M μ b).toLinearMap
  map_add' b c := by
    apply LinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [rightCLM_ae M μ (b+c) x,rightCLM_ae M μ b x,rightCLM_ae M μ c x,
      Lp.coeFn_add (rightCLM M μ b x) (rightCLM M μ c x)] with t ha hb hc hbc
    change rightCLM M μ (b+c) x t = ((rightCLM M μ b x)+(rightCLM M μ c x)) t
    change ((rightCLM M μ b x)+(rightCLM M μ c x)) t =
      rightCLM M μ b x t+rightCLM M μ c x t at hbc
    rw [ha,hbc,hb,hc,map_add,add_apply]
  map_smul' r b := by
    apply LinearMap.ext
    intro x
    apply Lp.ext
    filter_upwards [rightCLM_ae M μ (r • b) x,rightCLM_ae M μ b x,Lp.coeFn_smul r (rightCLM M μ b x)]
      with t ha hb hc
    change rightCLM M μ (r • b) x t = (r • rightCLM M μ b x) t
    change (r • rightCLM M μ b x) t = r • rightCLM M μ b x t at hc
    rw [ha,hc,hb,map_smul,smul_apply]

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem right_mul (b c : B) (x : E) :
    right M μ (b*c) x = right M μ c (right M μ b x) := by
  apply Lp.ext
  filter_upwards [rightCLM_ae M μ (b*c) x,rightCLM_ae M μ c (right M μ b x),rightCLM_ae M μ b x]
    with t h₁ h₂ h₃
  change rightCLM M μ (b*c) x t = rightCLM M μ c (rightCLM M μ b x) t
  change rightCLM M μ c (rightCLM M μ b x) t = M.right c (rightCLM M μ b x t) at h₂
  rw [h₁,h₂,h₃,M.right_mul]

omit [Fact (IsCStar 𝕜 B)] in
theorem pairing_right (x y : E) (b : B) :
    pairing M μ x (right M μ b y) = pairing M μ x y*b := by
  let L : B →L[𝕜] B := (ContinuousLinearMap.mul 𝕜 B).flip b
  change (∫ t, M.inner (x t) (right M μ b y t) ∂μ) = L (∫ t, M.inner (x t) (y t) ∂μ)
  rw [← L.integral_comp_comm (pairing_integrable M μ x y)]
  apply integral_congr_ae
  filter_upwards [rightCLM_ae M μ b y] with t ht
  change M.inner (x t) (rightCLM M μ b y t) = M.inner (x t) (y t)*b
  rw [ht,M.inner_right]

abbrev l2Pre : Bost.KK.Fiber.PreHilbert 𝕜 B where
  X := E
  pair := pairing M μ
  pair_star := pairing_star M μ
  pair_nonneg x := KK.RealCStar.integral_isPos (Fact.out : IsCStar 𝕜 B)
    (fun t => M.inner (x t) (x t)) (pairing_integrable M μ x x)
    (Eventually.of_forall fun t => M.inner_positive (x t))
  right := right M μ
  right_mul := right_mul M μ
  pair_right := pairing_right M μ

abbrev l2Module : HilbertModule 𝕜 B := (l2Pre M μ).toModule

end Bost.Criterion.Universal.L2Module
