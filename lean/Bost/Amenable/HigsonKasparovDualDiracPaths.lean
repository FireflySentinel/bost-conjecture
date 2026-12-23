module

public import Bost.Amenable.HigsonKasparovDualDiracUnit
public import Bost.Amenable.HigsonKasparovCubePath

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factPaths : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance PathsCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance PathsPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

def slowPath (s : Ici (1:ℝ) → Ici (1:ℝ)) (r : I) (t : Ici (1:ℝ)) : Ici (1:ℝ) :=
  ⟨(1-(r:ℝ))*(s t:ℝ)+(r:ℝ)*(t:ℝ),by
    have h₁ : (1:ℝ) ≤ s t := (s t).property
    have h₂ : (1:ℝ) ≤ t := t.property
    show (1:ℝ) ≤ (1-(r:ℝ))*(s t:ℝ)+(r:ℝ)*(t:ℝ)
    nlinarith [mul_nonneg (sub_nonneg.mpr r.property.2) (sub_nonneg.mpr h₁),
      mul_nonneg r.property.1 (sub_nonneg.mpr h₂)]⟩

omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] in
theorem suspensionAction_dualUnit (g : G) (x : C₀(openCube 1,ULift.{u} ℂ)) :
    suspensionAction (dualUnit.{u,v} G).alg.action 1 g x = x :=
  ZeroAtInftyContinuousMap.ext fun _ => rfl

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem translateStar_mul (g h : G) (b : (M).adjointable) :
    translateStar A (g*h) b = translateStar A g (translateStar A h b) := by
  change (multiplierAction (Bost.Analytic.selfEquivariantModule
    (hilbertAlgebraAction A))).toMonoidHom (g*h) b = _
  rw [map_mul]
  rfl

include hcocycle in
omit [CompleteSpace H] [SeparableSpace H] [IsTopologicalGroup G] in
theorem eventually_norm_cocycle_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1:G), ‖A.cocycle g‖ ≤ ε := by
  have h := (hcocycle.tendsto 1).norm
  rw [cocycle_one,norm_zero] at h
  exact (h.eventually (gt_mem_nhds hε)).mono fun g hg => hg.le

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem norm_cocycle_div_le (g : G) (θ : Ici (1:ℝ)) : ‖A.cocycle g‖/(θ:ℝ) ≤ ‖A.cocycle g‖ :=
  div_le_self (norm_nonneg _) θ.property

omit [CompleteSpace H] [SeparableSpace H] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem eventually_norm_cocycle_div_le {s : Ici (1:ℝ) → Ici (1:ℝ)} (hst : Tendsto s atTop atTop)
    (g : G) (ε : ℝ) (hε : 0 < ε) : ∀ᶠ t : Ici (1:ℝ) in atTop,
      ∀ θ : Ici (1:ℝ), min (s t) t ≤ θ → ‖A.cocycle g‖/(θ:ℝ) ≤ ε := by
  let T : Ici (1:ℝ) := ⟨max 1 (‖A.cocycle g‖/ε),le_max_left _ _⟩
  filter_upwards [hst.eventually (eventually_ge_atTop T),eventually_ge_atTop T] with t h₁ h₂
  intro θ hθ
  have h : (‖A.cocycle g‖/ε) ≤ (θ:ℝ) := (le_max_right 1 _).trans ((le_min h₁ h₂).trans hθ)
  have hθ₀ : (0:ℝ) < θ := zero_lt_one.trans_le θ.property
  rw [div_le_iff₀ hθ₀,mul_comm]
  exact (div_le_iff₀ hε).mp h

def compressionElement (V : Ici (1:ℝ) → (M).adjointable) (s : Ici (1:ℝ) → Ici (1:ℝ)) (r : I)
    (t : Ici (1:ℝ)) : (M).adjointable :=
  1-compressionRoot V r t*dilatedProjection A hlinear hcocycle (s t)*compressionRoot V r t

omit [CompleteSpace H] in
theorem compressionElement_selfAdjoint (V : Ici (1:ℝ) → (M).adjointable)
    (s : Ici (1:ℝ) → Ici (1:ℝ)) (r : I) (t : Ici (1:ℝ)) :
    IsSelfAdjoint (compressionElement A hlinear hcocycle V s r t) := by
  refine (IsSelfAdjoint.one _).sub ?_
  have hS : IsSelfAdjoint (compressionRoot V r t) := isSelfAdjoint_cfc_complementRoot _
  change star (compressionRoot V r t*dilatedProjection A hlinear hcocycle (s t)*
    compressionRoot V r t) = _
  rw [star_mul,star_mul,hS.star_eq,
    (dilatedProjection_selfAdjoint A hlinear hcocycle (s t)).star_eq,mul_assoc]

omit [CompleteSpace H] in
theorem norm_compressionElement_le (V : Ici (1:ℝ) → (M).adjointable)
    (hVs : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1) (s : Ici (1:ℝ) → Ici (1:ℝ)) (r : I)
    (t : Ici (1:ℝ)) : ‖compressionElement A hlinear hcocycle V s r t‖ ≤ 9 :=
  (norm_one_sub_compression_le (norm_compressionRoot_le hVs hVn r t)
    (norm_dilatedProjection_le A hlinear hcocycle (s t))).trans_eq (by norm_num)

omit [CompleteSpace H] in
theorem continuous_compressionElement (V : Ici (1:ℝ) → (M).adjointable)
    (hVs : ∀ t, IsSelfAdjoint (V t)) (hVn : ∀ t, ‖V t‖ ≤ 1) (hVc : Continuous V)
    (s : Ici (1:ℝ) → Ici (1:ℝ)) (hsc : Continuous s) :
    Continuous fun p : I × Ici (1:ℝ) => compressionElement A hlinear hcocycle V s p.1 p.2 := by
  have hSc : Continuous fun p : I × Ici (1:ℝ) => compressionRoot V p.1 p.2 :=
    continuous_cfc_family
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (hVc.comp continuous_snd))
      (fun p => isSelfAdjoint_scaledUnit hVs p.1 p.2) zero_le_one
      (fun p => norm_scaledUnit_le hVn p.1 p.2) continuous_complementRoot
  have hQ : Continuous fun p : I × Ici (1:ℝ) => dilatedProjection A hlinear hcocycle (s p.2) :=
    (continuous_dilatedProjection A hlinear hcocycle id continuous_bottDilationDefect).comp
      (hsc.comp continuous_snd)
  exact continuous_const.sub ((hSc.mul hQ).mul hSc)

end Bost.Amenable.HigsonKasparov
