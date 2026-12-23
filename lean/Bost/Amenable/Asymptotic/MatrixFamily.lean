module

public import Bost.Amenable.Asymptotic.EvenKK
public import Bost.KK.SuspensionSections

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "M" => E.module.hilbert
local notation "D" => sumModule E.module.hilbert E.module.hilbert
local notation "U" => sumEquivariant E.module E.module

abbrev HilbertObj.double : HilbertObj B where
  module := U
  continuous := sum_stronglyContinuous E
  separable := by
    have : SeparableSpace (M).V := E.separable
    exact (show DenseRange (sumCoordL M M).symm from
      (sumCoordL M M).symm.surjective.denseRange).separableSpace (sumCoordL M M).symm.continuous

def diagonalCLM : ((M).adjointable × (M).adjointable) →L[ℂ] (D).adjointable :=
  LinearMap.mkContinuous (E := (M).adjointable × (M).adjointable) (F := (D).adjointable)
    (diagAdj M M).toLinearMap 2 fun x => by
      refine (norm_diagAdj_le_add M M x).trans ?_
      rw [two_mul]
      exact add_le_add (norm_fst_le x) (norm_snd_le x)

def cornerOne : (M).adjointable →L[ℂ] (D).adjointable :=
  (diagonalCLM E).comp (ContinuousLinearMap.inl ℂ _ _)

def cornerTwo : (M).adjointable →L[ℂ] (D).adjointable :=
  ((ContinuousLinearMap.mul ℂ (D).adjointable).flip (swapAdj M)).comp (cornerOne E)

def cornerThree : (M).adjointable →L[ℂ] (D).adjointable :=
  ((ContinuousLinearMap.mul ℂ (D).adjointable).flip (swapAdj M)).comp
    ((diagonalCLM E).comp (ContinuousLinearMap.inr ℂ _ _))

def cornerFour : (M).adjointable →L[ℂ] (D).adjointable :=
  (diagonalCLM E).comp (ContinuousLinearMap.inr ℂ _ _)

def matrixOp (a b c d : (M).adjointable) : (D).adjointable :=
  cornerOne E a + cornerTwo E b + cornerThree E c + cornerFour E d

theorem matrixOp_apply (a b c d : (M).adjointable) (z : (D).V) :
    (matrixOp E a b c d).val z =
      sumMk M M (a.val z.1 + b.val z.2) (c.val z.1 + d.val z.2) := by
  apply SumSpace.ext
  · change a.val z.1 + b.val z.2 + (0 : (M).adjointable).val z.2 +
      (0 : (M).adjointable).val z.1 = a.val z.1 + b.val z.2
    change a.val z.1 + b.val z.2 + 0 + 0 = _
    rw [add_zero, add_zero]
  · change (0 : (M).adjointable).val z.2 + (0 : (M).adjointable).val z.1 + c.val z.1 + d.val z.2 =
      c.val z.1 + d.val z.2
    change 0 + 0 + c.val z.1 + d.val z.2 = _
    rw [zero_add, zero_add]

theorem matrixOp_mul (a b c d a' b' c' d' : (M).adjointable) :
    matrixOp E a b c d * matrixOp E a' b' c' d' =
      matrixOp E (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  change (matrixOp E a b c d).val ((matrixOp E a' b' c' d').val z) =
    (matrixOp E (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')).val z
  rw [matrixOp_apply, matrixOp_apply, matrixOp_apply]
  apply SumSpace.ext
  · change a.val (a'.val z.1 + b'.val z.2) + b.val (c'.val z.1 + d'.val z.2) =
      (a.val (a'.val z.1) + b.val (c'.val z.1)) + (a.val (b'.val z.2) + b.val (d'.val z.2))
    rw [map_add, map_add]
    abel
  · change c.val (a'.val z.1 + b'.val z.2) + d.val (c'.val z.1 + d'.val z.2) =
      (c.val (a'.val z.1) + d.val (c'.val z.1)) + (c.val (b'.val z.2) + d.val (d'.val z.2))
    rw [map_add, map_add]
    abel

theorem matrixOp_sub (a b c d a' b' c' d' : (M).adjointable) :
    matrixOp E a b c d - matrixOp E a' b' c' d' =
      matrixOp E (a - a') (b - b') (c - c') (d - d') := by
  simp only [matrixOp, map_sub]
  abel

theorem matrixOp_star (a b c d : (M).adjointable) :
    star (matrixOp E a b c d) = matrixOp E (star a) (star c) (star b) (star d) := by
  refine Subtype.ext (((D).isAdjoint_star (matrixOp E a b c d)).unique fun z w => ?_)
  rw [matrixOp_apply, matrixOp_apply]
  change (M).inner (a.val z.1 + b.val z.2) w.1 + (M).inner (c.val z.1 + d.val z.2) w.2 =
    (M).inner z.1 ((star a).val w.1 + (star c).val w.2) +
      (M).inner z.2 ((star b).val w.1 + (star d).val w.2)
  have hl (x y z : (M).V) : (M).inner (x + y) z = (M).inner x z + (M).inner y z := by
    rw [← (M).inner_star z (x + y), (M).inner_add, star_add, (M).inner_star, (M).inner_star]
  rw [hl, hl, (M).inner_add, (M).inner_add, (M).isAdjoint_star a, (M).isAdjoint_star b,
    (M).isAdjoint_star c, (M).isAdjoint_star d]
  abel

theorem matrixOp_mem {a b c d : (M).adjointable} (ha : a.val ∈ (M).compactOperators)
    (hb : b.val ∈ (M).compactOperators) (hc : c.val ∈ (M).compactOperators)
    (hd : d.val ∈ (M).compactOperators) : (matrixOp E a b c d).val ∈ (D).compactOperators := by
  have h0 := (M).compactOperators.zero_mem
  have h1 : (cornerOne E a).val ∈ (D).compactOperators := diagOp_mem_compact M M ha h0
  have h2 : (cornerTwo E b).val ∈ (D).compactOperators :=
    (D).mul_adjointable_mem_compact (swapAdj M) (S := cornerOne E b)
      (diagOp_mem_compact M M hb h0)
  have h3 : (cornerThree E c).val ∈ (D).compactOperators :=
    (D).mul_adjointable_mem_compact (swapAdj M) (S := cornerFour E c)
      (diagOp_mem_compact M M h0 hc)
  have h4 : (cornerFour E d).val ∈ (D).compactOperators := diagOp_mem_compact M M h0 hd
  exact (D).compactOperators.add_mem
    ((D).compactOperators.add_mem ((D).compactOperators.add_mem h1 h2) h3) h4

theorem tendsto_matrixOp {X : Type*} {l : Filter X} {a b c d : X → (M).adjointable}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (hc : Tendsto c l (𝓝 0))
    (hd : Tendsto d l (𝓝 0)) : Tendsto (fun x => matrixOp E (a x) (b x) (c x) (d x)) l (𝓝 0) := by
  have h (L : (M).adjointable →L[ℂ] (D).adjointable) {f : X → (M).adjointable}
      (hf : Tendsto f l (𝓝 0)) : Tendsto (fun x => L (f x)) l (𝓝 0) :=
    (show Tendsto L (𝓝 0) (𝓝 0) by simpa only [map_zero] using L.continuous.tendsto 0).comp hf
  have hs := ((h (cornerOne E) ha).add (h (cornerTwo E) hb)).add (h (cornerThree E) hc) |>.add
    (h (cornerFour E) hd)
  unfold matrixOp
  simpa only [add_zero] using hs

theorem matrixOp_translate (g : G) (a b c d : (M).adjointable) :
    (U).translate g (matrixOp E a b c d) =
      matrixOp E (E.module.translate g a) (E.module.translate g b) (E.module.translate g c)
        (E.module.translate g d) := by
  refine Subtype.ext (ContinuousLinearMap.ext fun z => ?_)
  change (U).act g ((matrixOp E a b c d).val ((U).act g⁻¹ z)) = _
  rw [matrixOp_apply, matrixOp_apply]
  apply SumSpace.ext
  · change E.module.act g (a.val (E.module.act g⁻¹ z.1) + b.val (E.module.act g⁻¹ z.2)) = _
    rw [map_add]
    rfl
  · change E.module.act g (c.val (E.module.act g⁻¹ z.1) + d.val (E.module.act g⁻¹ z.2)) = _
    rw [map_add]
    rfl

def matrixFamily (a b c d : openCube 1 →ᵇ (M).adjointable) : openCube 1 →ᵇ (D).adjointable :=
  (cornerOne E).compLeftContinuousBounded (openCube 1) a +
    (cornerTwo E).compLeftContinuousBounded (openCube 1) b +
    (cornerThree E).compLeftContinuousBounded (openCube 1) c +
    (cornerFour E).compLeftContinuousBounded (openCube 1) d

theorem continuous_matrixFamily {X : Type*} [TopologicalSpace X]
    {a b c d : X → openCube 1 →ᵇ (M).adjointable} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => matrixFamily E (a x) (b x) (c x) (d x) :=
  (((((cornerOne E).compLeftContinuousBounded (openCube 1)).continuous.comp ha).add
    (((cornerTwo E).compLeftContinuousBounded (openCube 1)).continuous.comp hb)).add
    (((cornerThree E).compLeftContinuousBounded (openCube 1)).continuous.comp hc)).add
    (((cornerFour E).compLeftContinuousBounded (openCube 1)).continuous.comp hd)

end Bost.Asymptotic
