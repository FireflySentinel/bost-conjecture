module

public import Bost.Amenable.HigsonKasparovDilationFunctions
public import Bost.Amenable.HigsonKasparovProperAlgebra
public import Bost.Amenable.HigsonKasparovBottCycle
public import Bost.Criterion.Universal.SelfCompact

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Polynomial Bost.Analytic Bost.KK.Factorization
open scoped ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

section Multiplier

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Φ" => dualDiracMorphism H unitTime

local instance factDilatedBott1 : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) := ⟨hilbertAlgebra_isCStar⟩

local instance dilatedCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

def hilbertLeft : HilbertAlgebra H →⋆ₙₐ[ℂ] (M).adjointable :=
  Kernel.fullLeftHom P

def dilatedBott (s : Ici (1:ℝ)) : (M).adjointable :=
  globalBottAdjointable H+hilbertLeft A hlinear hcocycle (Φ (bottDilationDefect s))

omit [CompleteSpace H] [SeparableSpace H] in
theorem dualDirac_unitTime_apply (f : C₀(ℝ,ℂ)) :
    Φ f = hilbertStageInclude H (affineOriginStage H) (bottFunction f) := by
  rw [dualDiracMorphism_apply,dilation_unitTime]

omit [CompleteSpace H] [SeparableSpace H] in
theorem globalBottAdjointable_dualDirac (k : C₀(ℝ,ℂ)) :
    (globalBottAdjointable H).val (Φ k) = Φ (bottTimes id continuous_id 1 k) := by
  change (globalBottTransform H).fst (Φ k) = _
  have h₁ : Tendsto (fun n => globalBottApproximant H n*Φ k) atTop
      (𝓝 ((globalBottTransform H).fst (Φ k))) :=
    StrictLimit.tendsto_left (globalBottApproximant H) 1 zero_le_one
      (norm_globalBottApproximant H) _ _ (Φ k)
  have h₂ : Tendsto (fun n => Φ (bottApproximant n*k)) atTop
      (𝓝 (Φ (bottTimes id continuous_id 1 k))) :=
    ((AddMonoidHomClass.continuous_of_bound Φ 1 fun f =>
      (NonUnitalStarAlgHom.norm_apply_le Φ f).trans_eq (one_mul _).symm).tendsto _).comp
      (tendsto_bottApproximant_mul k)
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  rw [map_mul,dualDirac_unitTime_apply (bottApproximant n)]
  rfl

omit [CompleteSpace H] in
theorem dilatedBott_dualDirac (s : Ici (1:ℝ)) (k : C₀(ℝ,ℂ)) :
    (dilatedBott A hlinear hcocycle s).val (Φ k) =
      Φ (bottTimes id continuous_id (s:ℝ)⁻¹ k) := by
  change (globalBottAdjointable H).val (Φ k)+Φ (bottDilationDefect s)*Φ k = _
  rw [globalBottAdjointable_dualDirac,← map_mul,← map_add]
  congr 1
  ext x
  change ((bottBoundedScalar (1*x) : ℝ) : ℂ)*k x+
    ((bottBoundedScalar ((s:ℝ)⁻¹*x)-bottBoundedScalar x : ℝ) : ℂ)*k x =
    ((bottBoundedScalar ((s:ℝ)⁻¹*x) : ℝ) : ℂ)*k x
  rw [one_mul,Complex.ofReal_sub]
  ring

omit [CompleteSpace H] [SeparableSpace H] in
theorem adjointable_map_mul (T : (M).adjointable) (x y : HilbertAlgebra H) :
    T.val (x*y) = T.val x*y := by
  have h (z : HilbertAlgebra H) : star z*T.val (x*y) = star z*(T.val x*y) := by
    have ha := (M).isAdjoint_star (star T)
    rw [star_star] at ha
    have h₁ : star z*T.val (x*y) = star ((star T).val z)*(x*y) := (ha z (x*y)).symm
    have h₂ : star z*T.val x = star ((star T).val z)*x := (ha z x).symm
    rw [h₁,← mul_assoc,← mul_assoc (star z),h₂]
  have h₀ := h (T.val (x*y)-T.val x*y)
  rw [← sub_eq_zero,← mul_sub] at h₀
  exact sub_eq_zero.mp (star_mul_self_eq_zero.mp h₀)

omit [CompleteSpace H] in
theorem eq_hilbertLeft (T : (M).adjointable) (d : HilbertAlgebra H)
    (h : ∀ k, T.val (Φ k) = d*Φ k) : T = hilbertLeft A hlinear hcocycle d := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change T.val x = d*x
  have h₁ := (T.val.continuous.tendsto x).comp (tendsto_globalBottUnit H x)
  have h₂ := (tendsto_globalBottUnit H x).const_mul d
  refine tendsto_nhds_unique h₁ (h₂.congr fun n => ?_)
  have hu : globalBottUnitApproximant H n = Φ (bottUnitApproximant n) :=
    (dualDirac_unitTime_apply _).symm
  change _ = T.val (globalBottUnitApproximant H n*x)
  rw [adjointable_map_mul,hu,h,mul_assoc]

omit [CompleteSpace H] in
theorem dilatedBott_selfAdjoint (s : Ici (1:ℝ)) :
    IsSelfAdjoint (dilatedBott A hlinear hcocycle s) := by
  change star (globalBottAdjointable H+hilbertLeft A hlinear hcocycle (Φ (bottDilationDefect s))) = _
  rw [star_add,globalBottAdjointable_star,← map_star,← map_star,star_bottDilationDefect]
  rfl

omit [CompleteSpace H] in
theorem norm_dilatedBott_le (s : Ici (1:ℝ)) : ‖dilatedBott A hlinear hcocycle s‖ ≤ 3 := by
  have h₁ : ‖globalBottAdjointable H‖ ≤ 1 := by
    change ‖(globalBottTransform H).fst‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have h : Tendsto (fun n => globalBottApproximant H n*x) atTop
        (𝓝 ((globalBottTransform H).fst x)) :=
      StrictLimit.tendsto_left (globalBottApproximant H) 1 zero_le_one
        (norm_globalBottApproximant H) _ _ x
    rw [one_mul]
    exact le_of_tendsto' h.norm fun n => (norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_globalBottApproximant H n))
  have h₂ : ‖hilbertLeft A hlinear hcocycle (Φ (bottDilationDefect s))‖ ≤ 2 :=
    (NonUnitalStarAlgHom.norm_apply_le (hilbertLeft A hlinear hcocycle) _).trans
      ((norm_dualDiracMorphism_le H unitTime _).trans (norm_bottDilationDefect_le s))
  exact (norm_add_le _ _).trans (by linarith)

end Multiplier

end Bost.Amenable.HigsonKasparov
