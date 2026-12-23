module

public import Bost.Analytic.HilbertModuleComplete
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

@[expose] public section

noncomputable section
open ContinuousLinearMap Filter
open scoped Topology
open scoped ComplexOrder CStarAlgebra

namespace Bost.Analytic

variable {D : Type*} [CStarAlgebra D] [PartialOrder D] [StarOrderedRing D]

local instance : ContinuousFunctionalCalculus ℝ D IsSelfAdjoint := IsSelfAdjoint.instContinuousFunctionalCalculus
local instance : NonnegSpectrumClass ℝ D := CStarAlgebra.instNonnegSpectrumClass

def coefficientCorner (q : D) (hq : IsSelfAdjoint q) : NonUnitalStarSubalgebra ℂ D where
  carrier := {x | q*x = x ∧ x*q = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' {x y} hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' r x hx := ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩
  mul_mem' {x y} hx hy := ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩
  star_mem' {x} hx := by
    constructor
    · simpa only [star_mul, hq.star_eq] using congrArg star hx.2
    · simpa only [star_mul, hq.star_eq] using congrArg star hx.1

omit [PartialOrder D] [StarOrderedRing D] in
theorem isClosed_coefficientCorner (q : D) (hq : IsSelfAdjoint q) : IsClosed (coefficientCorner q hq : Set D) :=
  (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance (q : D) (hq : IsSelfAdjoint q) : CompleteSpace (coefficientCorner q hq) :=
  (isClosed_coefficientCorner q hq).completeSpace_coe

instance (q : D) (hq : IsSelfAdjoint q) : CStarRing (coefficientCorner q hq) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

def rectangularCorner (p q : D) : Submodule ℂ D where
  carrier := {x | p*x = x ∧ x*q = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' {x y} hx hy := ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩
  smul_mem' r x hx := ⟨by rw [mul_smul_comm, hx.1], by rw [smul_mul_assoc, hx.2]⟩

omit [PartialOrder D] [StarOrderedRing D] in
theorem isClosed_rectangularCorner (p q : D) : IsClosed (rectangularCorner p q : Set D) :=
  (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

instance (p q : D) : CompleteSpace (rectangularCorner p q) := (isClosed_rectangularCorner p q).completeSpace_coe

variable (p q : D) (hq : IsSelfAdjoint q)

local notation "E" => rectangularCorner p q
local notation "B" => coefficientCorner q hq

def cornerRightLinear : B →ₗ[ℂ] E →ₗ[ℂ] E :=
  LinearMap.mk₂ ℂ (fun b x => ⟨x.val * b.val, by
    change p*(x.val*b.val) = x.val*b.val ∧ (x.val*b.val)*q = x.val*b.val
    exact ⟨by rw [← mul_assoc, x.property.1], by rw [mul_assoc, b.property.2]⟩⟩)
    (fun b c x => Subtype.ext (mul_add x.val b.val c.val))
    (fun r b x => Subtype.ext (by change x.val * (r • b.val) = r • (x.val * b.val); rw [mul_smul_comm]))
    (fun b x y => Subtype.ext (add_mul x.val y.val b.val))
    (fun r b x => Subtype.ext (by change (r • x.val) * b.val = r • (x.val * b.val); rw [smul_mul_assoc]))

def cornerInner (x y : E) : B :=
  ⟨star x.val * y.val, by
    have hx : q * star x.val = star x.val := by
      simpa only [star_mul, hq.star_eq] using congrArg star x.property.2
    exact ⟨by rw [← mul_assoc, hx], by rw [mul_assoc, y.property.2]⟩⟩

def rectangularHilbertModule : HilbertModule ℂ B where
  V := E
  right := (cornerRightLinear p q hq).mkContinuous₂ 1 (fun b x => by
    change ‖x.val*b.val‖ ≤ 1 * ‖b.val‖ * ‖x.val‖
    rw [one_mul, mul_comm ‖b.val‖]
    exact norm_mul_le _ _)
  right_mul b c x := Subtype.ext (mul_assoc x.val b.val c.val).symm
  right_bound b x := (norm_mul_le x.val b.val).trans_eq (mul_comm _ _)
  inner := cornerInner p q hq
  inner_add x y z := Subtype.ext (mul_add (star x.val) y.val z.val)
  inner_smul r x y := Subtype.ext (by change star x.val * (r • y.val) = r • (star x.val * y.val); rw [mul_smul_comm])
  inner_right x y b := Subtype.ext (mul_assoc (star x.val) y.val b.val).symm
  inner_star x y := Subtype.ext (by change star (star x.val * y.val) = star y.val * x.val; rw [star_mul, star_star])
  inner_positive x := by
    let a := cornerInner p q hq x x
    have ha : 0 ≤ (a : D) := star_mul_self_nonneg x.val
    have : IsClosed (B : Set D) := isClosed_coefficientCorner q hq
    have hb : CFC.sqrt (a : D) ∈ B := by
      rw [CFC.sqrt_eq_real_sqrt (a : D) ha]
      exact cfcₙ_mem Real.sqrt a.property
    refine ⟨⟨CFC.sqrt (a : D), hb⟩, Subtype.ext ?_⟩
    change (a : D) = star (CFC.sqrt (a : D)) * CFC.sqrt (a : D)
    rw [(CFC.sqrt_nonneg (a : D)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (a : D) ha]
  inner_norm x := by change ‖star x.val * x.val‖ = ‖x.val‖ ^ 2; rw [CStarRing.norm_star_mul_self, pow_two]
  inner_bound x y := (norm_mul_le (star x.val) y.val).trans_eq (congrArg (· * ‖y.val‖) (norm_star x.val))

theorem rectangularHilbertModule_rankOne_apply (x y z : E) :
    (show E from (rectangularHilbertModule p q hq).rankOne x y z).val = (x.val * star y.val) * z.val :=
  (mul_assoc x.val (star y.val) z.val).symm

section RestrictedCorner

variable (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))

abbrev restrictedCoefficientCorner : NonUnitalStarSubalgebra ℂ D := S ⊓ coefficientCorner q hq

abbrev restrictedRectangularCorner : Submodule ℂ D := S.toSubmodule ⊓ rectangularCorner p q

local notation "B₀" => restrictedCoefficientCorner q hq S
local notation "E₀" => restrictedRectangularCorner p q S

include hS in
omit [PartialOrder D] [StarOrderedRing D] in
theorem isClosed_restrictedCoefficientCorner : IsClosed (B₀ : Set D) :=
  hS.inter (isClosed_coefficientCorner q hq)

include hS in
omit [PartialOrder D] [StarOrderedRing D] in
theorem isClosed_restrictedRectangularCorner : IsClosed (E₀ : Set D) :=
  hS.inter (isClosed_rectangularCorner p q)

instance : CStarRing B₀ where
  norm_mul_self_le x := CStarRing.norm_mul_self_le x.val

def restrictedCornerRightLinear : B₀ →ₗ[ℂ] E₀ →ₗ[ℂ] E₀ :=
  LinearMap.mk₂ ℂ (fun b x => ⟨x.val * b.val,
    S.mul_mem x.property.1 b.property.1,
    ((cornerRightLinear p q hq ⟨b.val,b.property.2⟩) ⟨x.val,x.property.2⟩).property⟩)
    (fun b c x => Subtype.ext (mul_add x.val b.val c.val))
    (fun r b x => Subtype.ext (by change x.val * (r • b.val) = r • (x.val * b.val); rw [mul_smul_comm]))
    (fun b x y => Subtype.ext (add_mul x.val y.val b.val))
    (fun r b x => Subtype.ext (by change (r • x.val) * b.val = r • (x.val * b.val); rw [smul_mul_assoc]))

def restrictedCornerInner (x y : E₀) : B₀ :=
  ⟨star x.val * y.val, S.mul_mem (S.star_mem' x.property.1) y.property.1,
    (cornerInner p q hq ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩).property⟩

def restrictedRectangularHilbertModule : HilbertModule ℂ B₀ where
  V := E₀
  complete := (isClosed_restrictedRectangularCorner p q S hS).completeSpace_coe
  right := (restrictedCornerRightLinear p q hq S).mkContinuous₂ 1 (fun b x => by
    change ‖x.val*b.val‖ ≤ 1 * ‖b.val‖ * ‖x.val‖
    rw [one_mul, mul_comm ‖b.val‖]
    exact norm_mul_le _ _)
  right_mul b c x := Subtype.ext (mul_assoc x.val b.val c.val).symm
  right_bound b x := (norm_mul_le x.val b.val).trans_eq (mul_comm _ _)
  inner := restrictedCornerInner p q hq S
  inner_add x y z := Subtype.ext (mul_add (star x.val) y.val z.val)
  inner_smul r x y := Subtype.ext (by change star x.val * (r • y.val) = r • (star x.val * y.val); rw [mul_smul_comm])
  inner_right x y b := Subtype.ext (mul_assoc (star x.val) y.val b.val).symm
  inner_star x y := Subtype.ext (by change star (star x.val * y.val) = star y.val * x.val; rw [star_mul, star_star])
  inner_positive x := by
    let a := restrictedCornerInner p q hq S x x
    have ha : 0 ≤ (a : D) := star_mul_self_nonneg x.val
    have : IsClosed (B₀ : Set D) := isClosed_restrictedCoefficientCorner q hq S hS
    have hb : CFC.sqrt (a : D) ∈ B₀ := by
      rw [CFC.sqrt_eq_real_sqrt (a : D) ha]
      exact cfcₙ_mem Real.sqrt a.property
    refine ⟨⟨CFC.sqrt (a : D), hb⟩, Subtype.ext ?_⟩
    change (a : D) = star (CFC.sqrt (a : D)) * CFC.sqrt (a : D)
    rw [(CFC.sqrt_nonneg (a : D)).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self (a : D) ha]
  inner_norm x := by change ‖star x.val * x.val‖ = ‖x.val‖ ^ 2; rw [CStarRing.norm_star_mul_self, pow_two]
  inner_bound x y := (norm_mul_le (star x.val) y.val).trans_eq (congrArg (· * ‖y.val‖) (norm_star x.val))

end RestrictedCorner

section CornerOperators

variable (hp : IsSelfAdjoint p) (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))

local notation "E₀" => restrictedRectangularCorner p q S
local notation "D₀" => restrictedCoefficientCorner p hp S

def leftOnCorner (a : D₀) : E₀ →ₗ[ℂ] E₀ where
  toFun x := ⟨a.val*x.val, S.mul_mem a.property.1 x.property.1,
    by rw [← mul_assoc, a.property.2.1], by rw [mul_assoc, x.property.2.2]⟩
  map_add' x y := Subtype.ext (mul_add a.val x.val y.val)
  map_smul' r x := Subtype.ext (by change a.val * (r • x.val) = r • (a.val*x.val); rw [mul_smul_comm])

def leftOnCornerCLM (a : D₀) : E₀ →L[ℂ] E₀ :=
  (leftOnCorner p q hp S a).mkContinuous ‖a‖ (fun x => norm_mul_le a.val x.val)

omit [PartialOrder D] [StarOrderedRing D] in
theorem norm_leftOnCornerCLM_le (a : D₀) : ‖leftOnCornerCLM p q hp S a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => norm_mul_le a.val x.val)

theorem leftOnCornerCLM_isAdjoint (a : D₀) :
    (restrictedRectangularHilbertModule p q hq S hS).IsAdjoint
      (leftOnCornerCLM p q hp S a) (leftOnCornerCLM p q hp S (star a)) := by
  intro x y
  apply Subtype.ext
  let x₀ : E₀ := x
  let y₀ : E₀ := y
  change star (a.val*x₀.val) * y₀.val = star x₀.val * (star a.val*y₀.val)
  rw [star_mul, mul_assoc]

def leftCornerCoefficient (x y : E₀) : D₀ :=
  ⟨x.val*star y.val, S.mul_mem x.property.1 (S.star_mem' y.property.1),
    by rw [← mul_assoc, x.property.2.1], by
      have hy : star y.val * p = star y.val := by
        simpa only [star_mul, hp.star_eq] using congrArg star y.property.2.1
      rw [mul_assoc, hy]⟩

include hS in
theorem leftCornerCoefficient_rankOne (x y : E₀) :
    leftOnCornerCLM p q hp S (leftCornerCoefficient p q hp S x y) =
      (restrictedRectangularHilbertModule p q hq S hS).rankOne x y := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  change (x.val*star y.val)*z.val = x.val*(star y.val*z.val)
  exact mul_assoc _ _ _

local notation "K₀" => restrictedRectangularCorner p p S

def leftCoefficientInSubmodule (x y : E₀) : K₀ :=
  ⟨(leftCornerCoefficient p q hp S x y).val, (leftCornerCoefficient p q hp S x y).property⟩

private def leftCornerRepresentationLinear : K₀ →ₗ[ℂ] (E₀ →L[ℂ] E₀) where
  toFun a := leftOnCornerCLM p q hp S ⟨a.val,a.property⟩
  map_add' a b := ContinuousLinearMap.ext fun z => Subtype.ext (add_mul a.val b.val z.val)
  map_smul' r a := ContinuousLinearMap.ext fun z => Subtype.ext (by
    change (r • a.val)*z.val = r • (a.val*z.val)
    rw [smul_mul_assoc])

include hp in
private def leftCornerRepresentationCLM : K₀ →L[ℂ] (E₀ →L[ℂ] E₀) := by
  let F : K₀ →ₗ[ℂ] (E₀ →L[ℂ] E₀) := leftCornerRepresentationLinear p q hp S
  refine ⟨F, (LipschitzWith.of_dist_le_mul (K := 1) (f := F) (fun a b => ?_)).continuous⟩
  rw [dist_eq_norm (F a) (F b), ← map_sub, NNReal.coe_one, one_mul]
  change ‖leftOnCornerCLM p q hp S ⟨(a-b).val,(a-b).property⟩‖ ≤ dist a.val b.val
  rw [dist_eq_norm]
  exact norm_leftOnCornerCLM_le p q hp S ⟨(a-b).val,(a-b).property⟩

omit [PartialOrder D] [StarOrderedRing D] in
private theorem leftCornerRepresentationCLM_apply (a : K₀) :
    leftCornerRepresentationCLM p q hp S a = leftOnCornerCLM p q hp S ⟨a.val,a.property⟩ := rfl

include hS in
theorem leftCornerClosedSpan_compact {a : K₀}
    (ha : a ∈ closure (Submodule.span ℂ (Set.range fun z : E₀ × E₀ =>
      leftCoefficientInSubmodule p q hp S z.1 z.2) : Set K₀)) :
    leftOnCornerCLM p q hp S ⟨a.val,a.property⟩ ∈ (restrictedRectangularHilbertModule p q hq S hS).compactOperators := by
  let N := restrictedRectangularHilbertModule p q hq S hS
  let F : K₀ →L[ℂ] (E₀ →L[ℂ] E₀) := leftCornerRepresentationCLM p q hp S
  have hspan : Submodule.span ℂ (Set.range fun z : E₀ × E₀ =>
      leftCoefficientInSubmodule p q hp S z.1 z.2) ≤
        N.compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    change F (leftCoefficientInSubmodule p q hp S x y) ∈ N.compactOperators
    rw [leftCornerRepresentationCLM_apply]
    exact (leftCornerCoefficient_rankOne p q hq hp S hS x y).symm ▸ N.rankOne_mem_compact x y
  have hclosed := N.isClosed_compactOperators.preimage F.continuous
  have hm : F a ∈ N.compactOperators := closure_minimal hspan hclosed ha
  rw [leftCornerRepresentationCLM_apply] at hm
  exact hm

include hS in
theorem leftCornerClosedSpan_compact_of_val {a : K₀}
    (ha : a.val ∈ closure (Submodule.span ℂ
      (Set.range fun z : E₀ × E₀ => z.1.val * star z.2.val) : Set D)) :
    leftOnCornerCLM p q hp S ⟨a.val,a.property⟩ ∈ (restrictedRectangularHilbertModule p q hq S hS).compactOperators := by
  apply leftCornerClosedSpan_compact p q hq hp S hS
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change a.val ∈ closure ((K₀).subtype '' (Submodule.span ℂ
    (Set.range fun z : E₀ × E₀ => leftCoefficientInSubmodule p q hp S z.1 z.2) : Set K₀))
  rw [← Submodule.map_coe, Submodule.map_span, ← Set.range_comp]
  exact ha

include hp hS in
theorem exists_compactOperator_of_rankOneClosure {a : D}
    (ha : a ∈ closure (Submodule.span ℂ
      (Set.range fun z : E₀ × E₀ => z.1.val * star z.2.val) : Set D)) :
    ∃ T : E₀ →L[ℂ] E₀, T ∈ (restrictedRectangularHilbertModule p q hq S hS).compactOperators ∧
      ∀ x : E₀, (T x).val = a * x.val := by
  have hK : IsClosed (K₀ : Set D) := isClosed_restrictedRectangularCorner p p S hS
  have hsubset : Submodule.span ℂ (Set.range fun z : E₀ × E₀ => z.1.val * star z.2.val) ≤ K₀ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (leftCoefficientInSubmodule p q hp S x y).property
  let a₀ : K₀ := ⟨a, closure_minimal hsubset hK ha⟩
  exact ⟨leftOnCornerCLM p q hp S ⟨a₀.val,a₀.property⟩,
    leftCornerClosedSpan_compact_of_val p q hq hp S hS ha, fun _ => rfl⟩

include hp hS in
theorem exists_compactOperator_of_image_rankOneClosure {I : Type*} (x : I → E₀) (f : I → D)
    (hx : ∀ i, (x i).val = f i) {a : D}
    (ha : a ∈ (Submodule.span ℂ (Set.range fun z : I × I => f z.1 * star (f z.2))).topologicalClosure) :
    ∃ T : E₀ →L[ℂ] E₀, T ∈ (restrictedRectangularHilbertModule p q hq S hS).compactOperators ∧
      ∀ z : E₀, (T z).val = a * z.val := by
  apply exists_compactOperator_of_rankOneClosure p q hq hp S hS
  refine closure_mono (Submodule.span_mono ?_) ha
  rintro _ ⟨⟨i,j⟩,rfl⟩
  refine ⟨(x i,x j), ?_⟩
  change (x i).val * star (x j).val = f i * star (f j)
  rw [hx i,hx j]

end CornerOperators

section CornerMultipliers

variable (S : NonUnitalStarSubalgebra ℂ D) (hS : IsClosed (S : Set D))

local notation "U₀" => restrictedRectangularCorner p q S

def leftMultiplierLinear (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S) : U₀ →ₗ[ℂ] U₀ where
  toFun x := ⟨T*x.val, hT x.val x.property.1,
    by rw [← mul_assoc,hpT], by rw [mul_assoc,x.property.2.2]⟩
  map_add' x y := Subtype.ext (mul_add T x.val y.val)
  map_smul' r x := Subtype.ext (mul_smul_comm r T x.val)

def leftMultiplierCLM (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S) : U₀ →L[ℂ] U₀ :=
  (leftMultiplierLinear p q S T hpT hT).mkContinuous ‖T‖ (fun x => norm_mul_le T x.val)

omit [PartialOrder D] [StarOrderedRing D] in
theorem norm_leftMultiplierCLM_le (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S) :
    ‖leftMultiplierCLM p q S T hpT hT‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => norm_mul_le T x.val)

def leftMultiplierAdjointable (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S)
    (hpTstar : p*star T = star T) (hTstar : ∀ x ∈ S, star T*x ∈ S) :
    (restrictedRectangularHilbertModule p q hq S hS).adjointable :=
  ⟨leftMultiplierCLM p q S T hpT hT, leftMultiplierCLM p q S (star T) hpTstar hTstar, fun x y => by
    apply Subtype.ext
    let x₀ : U₀ := x
    let y₀ : U₀ := y
    change star (T*x₀.val) * y₀.val = star x₀.val * (star T*y₀.val)
    rw [star_mul,mul_assoc]⟩

theorem leftMultiplierAdjointable_val (T : D) (hpT : p*T = T) (hT : ∀ x ∈ S, T*x ∈ S)
    (hpTstar : p*star T = star T) (hTstar : ∀ x ∈ S, star T*x ∈ S) (x : U₀) :
    ((show U₀ →L[ℂ] U₀ from (leftMultiplierAdjointable p q hq S hS T hpT hT hpTstar hTstar).val) x).val =
      T*x.val := rfl

variable {A : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [StarRing A]

def leftMultiplierRepresentation (φ : A →⋆ₙₐ[ℂ] D) (hpφ : ∀ a, p*φ a = φ a)
    (hφ : ∀ a x, x ∈ S → φ a*x ∈ S) :
    A →⋆ₙₐ[ℂ] (restrictedRectangularHilbertModule p q hq S hS).adjointable := by
  let O (a : A) := leftMultiplierAdjointable p q hq S hS (φ a) (hpφ a) (hφ a)
    (by rw [← map_star]; exact hpφ (star a)) (by rw [← map_star]; exact hφ (star a))
  have hzero : O 0 = 0 := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change φ 0 * (show U₀ from x).val = 0
    rw [map_zero,zero_mul]
  have hadd (a b : A) : O (a+b) = O a + O b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change φ (a+b)*(show U₀ from x).val = φ a*(show U₀ from x).val + φ b*(show U₀ from x).val
    rw [map_add,add_mul]
  have hmul (a b : A) : O (a*b) = O a * O b := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change φ (a*b)*(show U₀ from x).val = φ a*(φ b*(show U₀ from x).val)
    rw [map_mul,mul_assoc]
  have hsmul (r : ℂ) (a : A) : O (r • a) = r • O a := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change φ (r • a)*(show U₀ from x).val = r • (φ a*(show U₀ from x).val)
    rw [map_smul,smul_mul_assoc]
  have hstar (a : A) : O (star a) = star (O a) := by
    apply Subtype.ext
    let N := restrictedRectangularHilbertModule p q hq S hS
    have h : N.IsAdjoint (O a).val (O (star a)).val := by
      intro x y
      apply Subtype.ext
      let x₀ : U₀ := x
      let y₀ : U₀ := y
      change star (φ a*x₀.val)*y₀.val = star x₀.val*(φ (star a)*y₀.val)
      rw [map_star,star_mul,mul_assoc]
    exact h.unique (N.isAdjoint_star (O a))
  exact
    { toFun := O
      map_zero' := hzero, map_add' := hadd, map_mul' := hmul, map_smul' := hsmul, map_star' := hstar }

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
theorem leftMultiplierRepresentation_apply_eq_one (φ : A →⋆ₙₐ[ℂ] D) (hpφ : ∀ a, p*φ a = φ a)
    (hφ : ∀ a x, x ∈ S → φ a*x ∈ S) (a : A) (ha : φ a = p) :
    leftMultiplierRepresentation p q hq S hS φ hpφ hφ a = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  let x₀ : U₀ := x
  change φ a*x₀.val = x₀.val
  rw [ha]
  exact x₀.property.2.1

end CornerMultipliers

end Bost.Analytic
