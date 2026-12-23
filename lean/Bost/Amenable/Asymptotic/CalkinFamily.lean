module

public import Bost.Amenable.Asymptotic.ProjectionPair
public import Bost.Amenable.Asymptotic.Equivalence

@[expose] public section

noncomputable section
open Set Filter Topology BoundedContinuousFunction
open scoped unitInterval

namespace Bost.Asymptotic

local notation "T" => Set.Ici (1 : ℝ)

variable {E : Type*} [CStarAlgebra E]

def segmentWeight (h : E) (k : T → E) (t : T) : C(I, E) :=
  ⟨fun ρ => ((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t,
    ((Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
        continuous_const)⟩

structure PairFamily (h p q : E) (k : T → E) : Prop where
  selfAdjoint_left : IsSelfAdjoint h
  selfAdjoint_right (t : T) : IsSelfAdjoint (k t)
  norm_left : ‖h‖ ≤ 1
  norm_right (t : T) : ‖k t‖ ≤ 1
  continuous : Continuous k
  commute_first : Commute h p
  commute_second : Commute h q
  square_first : (1 - h) * (p * p - p) = 0
  adjoint_first : (1 - h) * (star p - p) = 0
  square_second : h * (q * q - q) = 0
  adjoint_second : h * (star q - q) = 0
  commutator : h * (p * q - q * p) = 0
  asymptotic_commute_first : Tendsto (fun t => k t * p - p * k t) atTop (𝓝 0)
  asymptotic_commute_second (t : T) : Commute (k t) q
  asymptotic_square_first : Tendsto (fun t => (1 - k t) * (p * p - p)) atTop (𝓝 0)
  asymptotic_adjoint_first : Tendsto (fun t => (1 - k t) * (star p - p)) atTop (𝓝 0)
  right_square_second (t : T) : k t * (q * q - q) = 0
  right_adjoint_second (t : T) : k t * (star q - q) = 0
  right_commutator (t : T) : k t * (p * q - q * p) = 0

theorem tendsto_segment_zero (a : E) (b : T → E) (ha : a = 0) (hb : Tendsto b atTop (𝓝 0))
    (F : T → C(I, E)) (hF : ∀ t ρ, F t ρ = ((ρ : ℝ) : ℂ) • a + ((1 - (ρ : ℝ) : ℝ) : ℂ) • b t) :
    Tendsto F atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun t => ?_) (by simpa only [norm_zero] using hb.norm)
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ρ => ?_
  rw [hF, ha, smul_zero, zero_add, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr ρ.property.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ρ.property.1)

theorem isSelfAdjoint_segmentWeight (h : E) (k : T → E) (hh : IsSelfAdjoint h)
    (hk : ∀ t, IsSelfAdjoint (k t)) (t : T) : IsSelfAdjoint (segmentWeight h k t) := by
  refine ContinuousMap.ext fun ρ => ?_
  change star (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) = _
  rw [star_add, star_smul, star_smul, hh.star_eq, (hk t).star_eq, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal]
  rfl

theorem norm_segmentWeight_le (h : E) (k : T → E) (hh : ‖h‖ ≤ 1) (hk : ∀ t, ‖k t‖ ≤ 1) (t : T) :
    ‖segmentWeight h k t‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun ρ => ?_
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ρ.property.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ρ.property.2)]
  refine (add_le_add (mul_le_of_le_one_right ρ.property.1 hh)
    (mul_le_of_le_one_right (sub_nonneg.mpr ρ.property.2) (hk t))).trans_eq ?_
  ring

theorem continuous_segmentWeight (h : E) (k : T → E) (hk : Continuous k) :
    Continuous (segmentWeight h k) := by
  let A : C(I, E) := ⟨fun ρ => ((ρ : ℝ) : ℂ) • h,
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩
  let B (x : E) : C(I, E) := ⟨fun ρ => ((1 - (ρ : ℝ) : ℝ) : ℂ) • x,
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const⟩
  have hB : Continuous B := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
    rw [NNReal.coe_one, one_mul]
    refine (ContinuousMap.dist_le dist_nonneg).mpr fun ρ => ?_
    change dist (((1 - (ρ : ℝ) : ℝ) : ℂ) • x) (((1 - (ρ : ℝ) : ℝ) : ℂ) • y) ≤ _
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ρ.property.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ρ.property.1)
  exact (continuous_const (y := A)).add (hB.comp hk)

namespace PairFamily

variable {h p q : E} {k : T → E} (F : PairFamily h p q k)
include F

theorem isSelfAdjoint_segmentWeight (t : T) : IsSelfAdjoint (segmentWeight h k t) :=
  Asymptotic.isSelfAdjoint_segmentWeight h k F.selfAdjoint_left F.selfAdjoint_right t

def weight : T →ᵇ C(I, E) :=
  BoundedContinuousFunction.ofNormedAddCommGroup (segmentWeight h k)
    (continuous_segmentWeight h k F.continuous) 1
    (norm_segmentWeight_le h k F.norm_left F.norm_right)

def weightElement : contFns (trivialUnitAction C(I, E)) :=
  ⟨F.weight, show Continuous fun g : PUnit.{1} => translateFun (trivialUnitAction C(I, E)) g
    F.weight from continuous_of_discreteTopology⟩

def constElement (x : E) : contFns (trivialUnitAction C(I, E)) :=
  constFns (trivialUnitAction C(I, E)) (ContinuousMap.const I x) continuous_of_discreteTopology

theorem projectionPair_quotient :
    ProjectionPair ((vanishing (trivialUnitAction C(I, E))).quotientStarHom F.weightElement)
      ((vanishing (trivialUnitAction C(I, E))).quotientStarHom (constElement p))
      ((vanishing (trivialUnitAction C(I, E))).quotientStarHom (constElement q)) := by
  set J := vanishing (trivialUnitAction C(I, E)) with hJ
  have hz (X : contFns (trivialUnitAction C(I, E)))
      (hX : Tendsto (fun t => X.val t) atTop (𝓝 0)) : J.quotientStarHom X = 0 :=
    J.quotientStarHom_eq_zero.mpr ((mem_vanishing _ X).mpr hX)
  have hsa : IsSelfAdjoint F.weightElement :=
    Subtype.ext (BoundedContinuousFunction.ext F.isSelfAdjoint_segmentWeight)
  have hone (x : E) (t : T) (ρ : I) : (1 - segmentWeight h k t ρ) * x =
      ((ρ : ℝ) : ℂ) • ((1 - h) * x) + ((1 - (ρ : ℝ) : ℝ) : ℂ) • ((1 - k t) * x) := by
    change (1 - (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t)) * x = _
    rw [sub_mul, sub_mul, sub_mul, one_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub,
      smul_sub]
    push_cast
    module
  have hw (x : E) (t : T) (ρ : I) : segmentWeight h k t ρ * x =
      ((ρ : ℝ) : ℂ) • (h * x) + ((1 - (ρ : ℝ) : ℝ) : ℂ) • (k t * x) := by
    change (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) * x = _
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
  have hcomm (x : E) (hx : Commute h x)
      (hk : Tendsto (fun t => k t * x - x * k t) atTop (𝓝 0)) :
      Commute (J.quotientStarHom F.weightElement) (J.quotientStarHom (constElement x)) := by
    change J.quotientStarHom _ * J.quotientStarHom _ = J.quotientStarHom _ * J.quotientStarHom _
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    refine hz _ (tendsto_segment_zero (h * x - x * h) (fun t => k t * x - x * k t)
      (sub_eq_zero.mpr hx.eq) hk _ fun t ρ => ?_)
    change segmentWeight h k t ρ * x - x * segmentWeight h k t ρ = _
    rw [hw]
    change _ - x * (((ρ : ℝ) : ℂ) • h + ((1 - (ρ : ℝ) : ℝ) : ℂ) • k t) = _
    rw [mul_add, mul_smul_comm, mul_smul_comm, smul_sub, smul_sub]
    abel
  have hfirst (x : E) (ha : (1 - h) * x = 0)
      (hb : Tendsto (fun t => (1 - k t) * x) atTop (𝓝 0)) (X : contFns (trivialUnitAction C(I, E)))
      (hX : ∀ t ρ, X.val t ρ = x) :
      (1 - J.quotientStarHom F.weightElement) * J.quotientStarHom X = 0 := by
    rw [← map_one J.quotientStarHom, ← map_sub, ← map_mul]
    refine hz _ (tendsto_segment_zero _ _ ha hb _ fun t ρ => ?_)
    change (1 - segmentWeight h k t ρ) * X.val t ρ = _
    rw [hX, hone]
  have hsecond (x : E) (ha : h * x = 0) (hb : ∀ t, k t * x = 0)
      (X : contFns (trivialUnitAction C(I, E))) (hX : ∀ t ρ, X.val t ρ = x) :
      J.quotientStarHom F.weightElement * J.quotientStarHom X = 0 := by
    rw [← map_mul]
    refine hz _ (tendsto_segment_zero _ (fun _ => 0) ha tendsto_const_nhds _ fun t ρ => ?_)
    change segmentWeight h k t ρ * X.val t ρ = _
    rw [hX, hw, hb]
  exact
    { selfAdjoint := hsa.map J.quotientStarHom
      commute_first := hcomm p F.commute_first F.asymptotic_commute_first
      commute_second := hcomm q F.commute_second (tendsto_const_nhds.congr fun t =>
        (sub_eq_zero.mpr (F.asymptotic_commute_second t).eq).symm)
      square_first := by
        rw [← map_mul J.quotientStarHom, ← map_sub J.quotientStarHom]
        exact hfirst _ F.square_first F.asymptotic_square_first _ fun t ρ => rfl
      adjoint_first := by
        rw [← map_star J.quotientStarHom, ← map_sub J.quotientStarHom]
        exact hfirst _ F.adjoint_first F.asymptotic_adjoint_first _ fun t ρ => rfl
      square_second := by
        rw [← map_mul J.quotientStarHom, ← map_sub J.quotientStarHom]
        exact hsecond _ F.square_second F.right_square_second _ fun t ρ => rfl
      adjoint_second := by
        rw [← map_star J.quotientStarHom, ← map_sub J.quotientStarHom]
        exact hsecond _ F.adjoint_second F.right_adjoint_second _ fun t ρ => rfl
      commutator := by
        rw [← map_mul J.quotientStarHom, ← map_mul J.quotientStarHom,
          ← map_sub J.quotientStarHom]
        exact hsecond _ F.commutator F.right_commutator _ fun t ρ => rfl }

end PairFamily

end Bost.Asymptotic
