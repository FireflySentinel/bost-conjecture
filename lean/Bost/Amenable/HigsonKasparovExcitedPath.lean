module

public import Bost.Amenable.HigsonKasparovExcitedSymbol
public import Bost.Amenable.HigsonKasparovDiracPathSection
public import Bost.Amenable.HigsonKasparovVacuumMain

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace ContinuousLinearMap InnerProductSpace
open scoped unitInterval ZeroAtInfty BoundedContinuousFunction InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic ContinuousField FockSpace
open Deformation (Time zeroFilter)

attribute [local irreducible] excitedSymbol

universe u v

theorem continuous_c0_section {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] (f : C₀(X × Y, V)) (x : X) :
    Tendsto (fun y => f (x, y)) (cocompact Y) (𝓝 0) := by
  refine (zero_at_infty f).comp (Filter.tendsto_def.mpr fun s hs => ?_)
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
  refine mem_cocompact.mpr ⟨Prod.snd '' K, hK.image continuous_snd, fun y hy => ?_⟩
  exact hKs fun hm => hy ⟨(x, y), hm, rfl⟩

def c0Slice {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
    (f : C₀(X × Y, V)) (x : X) : C₀(Y, V) :=
  ⟨⟨fun y => f (x, y), f.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    continuous_c0_section f x⟩

theorem continuous_c0Slice {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] (f : C₀(X × Y, V)) : Continuous (c0Slice f) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ p in cocompact (X × Y), ‖f p‖ < ε / 4 := by
    have h := (zero_at_infty f).norm
    rw [norm_zero] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hsmall
  have h : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Prod.snd '' K, ‖f (x, y) - f (x₀, y)‖ < ε / 2 := by
    refine (hK.image continuous_snd).eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun p : X × Y => ‖f p - f (x₀, p.2)‖ :=
      (f.continuous.sub (f.continuous.comp (continuous_const.prodMk continuous_snd))).norm
    refine (hc.tendsto (x₀, y)).eventually (gt_mem_nhds ?_)
    rw [sub_self, norm_zero]
    positivity
  filter_upwards [h] with x hx
  rw [dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine ((BoundedContinuousFunction.norm_le (show (0 : ℝ) ≤ ε / 2 by positivity)).mpr
    fun y => ?_).trans_lt (half_lt_self hε)
  change ‖f (x, y) - f (x₀, y)‖ ≤ ε / 2
  by_cases hy : y ∈ Prod.snd '' K
  · exact (hx y hy).le
  have h₁ (z : X) : ‖f (z, y)‖ < ε / 4 := hKs fun hm => hy ⟨(z, y), hm, rfl⟩
  refine (norm_sub_le _ _).trans ?_
  linarith [h₁ x, h₁ x₀]

def c0Curry {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup V]
    (f : C₀(X × Y, V)) : C₀(X, C₀(Y, V)) :=
  ⟨⟨c0Slice f, continuous_c0Slice f⟩, by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hsmall : ∀ᶠ p in cocompact (X × Y), ‖f p‖ < ε / 2 := by
      have h := (zero_at_infty f).norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hsmall
    refine mem_cocompact.mpr ⟨Prod.fst '' K, hK.image continuous_fst, fun x hx => ?_⟩
    change dist (c0Slice f x) 0 < ε
    rw [dist_zero_right, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine ((BoundedContinuousFunction.norm_le (show (0 : ℝ) ≤ ε / 2 by positivity)).mpr
      fun y => ?_).trans_lt (half_lt_self hε)
    have h₁ : ‖f (x, y)‖ < ε / 2 := hKs fun hm => hx ⟨(x, y), hm, rfl⟩
    exact h₁.le⟩

theorem c0Curry_apply {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] (f : C₀(X × Y, V)) (x : X) (y : Y) : c0Curry f x y = f (x, y) := rfl

theorem lipschitz_c0Curry {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup V] :
    LipschitzWith 1 (c0Curry : C₀(X × Y, V) → C₀(X, C₀(Y, V))) :=
  LipschitzWith.of_dist_le_mul fun f g => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f - g)]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
    change ‖c0Curry f x - c0Curry g x‖ ≤ _
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun y => ?_
    exact (f - g).toBCF.norm_coe_le_norm (x, y)

theorem isCompact_openTime_box {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    IsCompact ({s : OpenTime | δ ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 - δ} ×ˢ Icc (-R) R) := by
  refine IsCompact.prod ?_ isCompact_Icc
  have h : {s : OpenTime | δ ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 - δ} =
      Subtype.val ⁻¹' Icc δ (1 - δ) := rfl
  rw [h]
  refine IsEmbedding.subtypeVal.isInducing.isCompact_preimage' isCompact_Icc fun r hr => ?_
  exact ⟨⟨r, hδ.trans_le hr.1, hr.2.trans_lt (by linarith)⟩, rfl⟩

local instance excitedPathOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance excitedPathDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance excitedPathCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local instance excitedPathBaseCStar : Fact (IsCStar ℂ C₀(DiracBase.{u}, ℂ)) :=
  ⟨Bost.KK.Suspension.isCStar_c0 (Bost.Criterion.Haar.scalar_isCStar ℂ)⟩

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] (h : CompactWeight H)

def excitedFamily (l : I) (g : C₀(ℝ, ℂ)) : DiracBase.{u} →ᵇ (Fock H →L[ℂ] Fock H) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ((1 - (y.down.1 : ℝ) : ℝ) : ℂ) • excitedSymbol h l y.down.1 g y.down.2)
    (by
      have hs : Continuous fun y : DiracBase.{u} => y.down.1 :=
        continuous_fst.comp continuous_uliftDown
      refine (Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_subtype_val.comp hs))).smul ?_
      exact (continuous_excitedSymbol h g).comp
        (continuous_const.prodMk (hs.prodMk (continuous_snd.comp continuous_uliftDown))))
    (2 * ‖g‖)
    (fun y => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
        (norm_excitedSymbol_le h l _ g _)
      rw [abs_le]
      constructor <;> linarith [y.down.1.property.1, y.down.1.property.2])

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedFamily_apply (l : I) (g : C₀(ℝ, ℂ)) (y : DiracBase.{u}) :
    excitedFamily h l g y =
      ((1 - (y.down.1 : ℝ) : ℝ) : ℂ) • excitedSymbol h l y.down.1 g y.down.2 := rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedFamily_star (l : I) (g : C₀(ℝ, ℂ)) (y : DiracBase.{u}) :
    excitedFamily h l (star g) y = star (excitedFamily h l g y) := by
  rw [excitedFamily_apply, excitedFamily_apply, excitedSymbol_star, star_smul,
    Complex.star_def, Complex.conj_ofReal]

omit [TopologicalSpace.SeparableSpace H] in
theorem isAdjoint_excitedFamily (l : I) (g : C₀(ℝ, ℂ)) (y : DiracBase.{u}) :
    (Bost.Amenable.hmod (Fock H)).IsAdjoint (excitedFamily h l g y)
      (excitedFamily h l (star g) y) := by
  rw [excitedFamily_star, ContinuousLinearMap.star_eq_adjoint]
  exact Bost.Amenable.isAdjoint_adjoint _

def excitedOperator (l : I) (g : C₀(ℝ, ℂ)) : (diracHilbert.{u} H).adjointable :=
  ⟨Bost.KK.Suspension.field (excitedFamily h l g),
    Bost.KK.Suspension.field (excitedFamily h l (star g)),
    Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ)
      fun y => isAdjoint_excitedFamily h l g y⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedOperator_apply (l : I) (g : C₀(ℝ, ℂ)) (ξ : C₀(DiracBase.{u}, Fock H))
    (y : DiracBase.{u}) :
    (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val ξ) y =
      excitedFamily h l g y (ξ y) := rfl

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedOperator_le (l : I) (g : C₀(ℝ, ℂ)) :
    ‖(excitedOperator.{u} h l g).val‖ ≤ 2 * ‖g‖ := by
  refine (Bost.KK.Suspension.norm_field_le _).trans
    ((BoundedContinuousFunction.norm_le (by positivity)).mpr fun y => ?_)
  rw [excitedFamily_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_excitedSymbol_le h l _ g _)
  rw [abs_le]
  constructor <;> linarith [y.down.1.property.1, y.down.1.property.2]

omit [TopologicalSpace.SeparableSpace H] in
theorem continuous_excitedOperator_apply (g : C₀(ℝ, ℂ)) (ξ : C₀(DiracBase.{u}, Fock H)) :
    Continuous fun l : I =>
      (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val ξ) := by
  have hs : Continuous fun p : I × DiracBase.{u} => p.2.down.1 :=
    continuous_fst.comp (continuous_uliftDown.comp continuous_snd)
  have hF : Continuous fun p : I × DiracBase.{u} => excitedFamily h p.1 g p.2 := by
    refine (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_subtype_val.comp hs))).smul ?_
    exact (continuous_excitedSymbol h g).comp (continuous_fst.prodMk
      (hs.prodMk (continuous_snd.comp (continuous_uliftDown.comp continuous_snd))))
  refine continuous_c0_of_uniform _ (hF.clm_apply (ξ.continuous.comp continuous_snd))
    (fun y => (2 * ‖g‖) * ‖ξ y‖) ?_ fun l y => ?_
  · have h₁ := (zero_at_infty ξ).norm.const_mul (2 * ‖g‖)
    rwa [norm_zero, mul_zero] at h₁
  · rw [excitedOperator_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [excitedFamily_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_excitedSymbol_le h l _ g _)
    rw [abs_le]
    constructor <;> linarith [y.down.1.property.1, y.down.1.property.2]

def excitedSectionValue (g : C₀(ℝ, ℂ)) (x : C(I, C₀(DiracBase.{u}, Fock H))) :
    C(I, C₀(DiracBase.{u}, Fock H)) :=
  ⟨fun l => (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val (x l)), by
    refine continuous_iff_continuousAt.mpr fun m => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h₁ := (tendsto_iff_norm_sub_tendsto_zero.mp (x.continuous.tendsto m)).const_mul (2 * ‖g‖)
    have h₂ := tendsto_iff_norm_sub_tendsto_zero.mp
      ((continuous_excitedOperator_apply h g (x m)).tendsto m)
    have h₃ := h₁.add h₂
    rw [mul_zero, add_zero] at h₃
    refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_) h₃
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val (x m)) _).trans
      (add_le_add ?_ le_rfl)
    have e : (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val (x l)) -
        (show C₀(DiracBase.{u}, Fock H) from (excitedOperator h l g).val (x m)) =
          (excitedOperator h l g).val (x l - x m) :=
      (map_sub (excitedOperator h l g).val (x l) (x m)).symm
    rw [e]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_excitedOperator_le h l g) (norm_nonneg _))⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedSectionValue_le (g : C₀(ℝ, ℂ)) (x : C(I, C₀(DiracBase.{u}, Fock H))) :
    ‖excitedSectionValue h g x‖ ≤ 2 * ‖g‖ * ‖x‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun l => ?_
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (norm_excitedOperator_le h l g) (x.norm_coe_le_norm l) (norm_nonneg _)
      (by positivity))

def excitedSectionMap (g : C₀(ℝ, ℂ)) :
    C(I, C₀(DiracBase.{u}, Fock H)) →L[ℂ] C(I, C₀(DiracBase.{u}, Fock H)) :=
  LinearMap.mkContinuous
    { toFun := excitedSectionValue h g
      map_add' := fun x y => ContinuousMap.ext fun l =>
        map_add (excitedOperator h l g).val (x l) (y l)
      map_smul' := fun c x => ContinuousMap.ext fun l =>
        map_smul (excitedOperator h l g).val c (x l) }
    (2 * ‖g‖) (norm_excitedSectionValue_le h g)

def excitedPathOperator (g : C₀(ℝ, ℂ)) : (diracPathHilbert.{u} H).adjointable :=
  ⟨excitedSectionMap h g, excitedSectionMap h (star g),
    fun x y => ContinuousMap.ext fun l =>
      Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ)
        (fun z => isAdjoint_excitedFamily h l g z)
        ((show C(I, C₀(DiracBase.{u}, Fock H)) from x) l)
        ((show C(I, C₀(DiracBase.{u}, Fock H)) from y) l)⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_apply (g : C₀(ℝ, ℂ)) (x : C(I, C₀(DiracBase.{u}, Fock H)))
    (l : I) (y : DiracBase.{u}) :
    (show C(I, C₀(DiracBase.{u}, Fock H)) from (excitedPathOperator h g).val x) l y =
      excitedFamily h l g y (x l y) := rfl

omit [CompleteSpace H] [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_ext {T S : (diracPathHilbert.{u} H).adjointable}
    (e : ∀ (x : C(I, C₀(DiracBase.{u}, Fock H))) (l : I) (y : DiracBase.{u}),
      (show C(I, C₀(DiracBase.{u}, Fock H)) from T.val x) l y =
        (show C(I, C₀(DiracBase.{u}, Fock H)) from S.val x) l y) : T = S :=
  Subtype.ext (ContinuousLinearMap.ext fun x => ContinuousMap.ext fun l =>
    ZeroAtInftyContinuousMap.ext fun y => e x l y)

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_add (g g' : C₀(ℝ, ℂ)) :
    excitedPathOperator.{u} h (g + g') = excitedPathOperator h g + excitedPathOperator h g' :=
  excitedPathOperator_ext fun x l y => by
    change excitedFamily h l (g + g') y (x l y) =
      excitedFamily h l g y (x l y) + excitedFamily h l g' y (x l y)
    rw [excitedFamily_apply, excitedFamily_apply, excitedFamily_apply, excitedSymbol_add,
      smul_add, _root_.add_apply]

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_smul (c : ℂ) (g : C₀(ℝ, ℂ)) :
    excitedPathOperator.{u} h (c • g) = c • excitedPathOperator h g :=
  excitedPathOperator_ext fun x l y => by
    change excitedFamily h l (c • g) y (x l y) = c • excitedFamily h l g y (x l y)
    rw [excitedFamily_apply, excitedFamily_apply, excitedSymbol_smul, smul_comm,
      _root_.smul_apply]

omit [TopologicalSpace.SeparableSpace H] in
theorem norm_excitedPathOperator_le (g : C₀(ℝ, ℂ)) :
    ‖(excitedPathOperator.{u} h g).val‖ ≤ 2 * ‖g‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) (norm_excitedSectionValue_le h g)

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_star (g : C₀(ℝ, ℂ)) :
    excitedPathOperator.{u} h (star g) = star (excitedPathOperator h g) := by
  have e : (diracPathHilbert.{u} H).IsAdjoint (excitedPathOperator h g).val
      (excitedPathOperator h (star g)).val := fun x y => ContinuousMap.ext fun l =>
    Bost.KK.Suspension.isAdjoint_field (Bost.Criterion.Haar.scalar_isCStar ℂ)
      (fun z => isAdjoint_excitedFamily h l g z)
      ((show C(I, C₀(DiracBase.{u}, Fock H)) from x) l)
      ((show C(I, C₀(DiracBase.{u}, Fock H)) from y) l)
  exact Subtype.ext (((diracPathHilbert.{u} H).isAdjoint_star (excitedPathOperator h g)).unique
    e).symm

omit [TopologicalSpace.SeparableSpace H] in
theorem excitedPathOperator_mul_defect (g g' : C₀(ℝ, ℂ))
    (x : C(I, C₀(DiracBase.{u}, Fock H))) (l : I) (y : DiracBase.{u}) :
    (show C(I, C₀(DiracBase.{u}, Fock H)) from (excitedPathOperator h (g * g') -
      excitedPathOperator h g * excitedPathOperator h g').val x) l y =
      ((((1 - (y.down.1 : ℝ)) * (y.down.1 : ℝ) : ℝ) : ℂ) •
        excitedSymbol h l y.down.1 (g * g') y.down.2) (x l y) := by
  change excitedFamily h l (g * g') y (x l y) -
      excitedFamily h l g y (excitedFamily h l g' y (x l y)) = _
  simp only [excitedFamily_apply, _root_.smul_apply, map_smul, smul_smul]
  rw [excitedSymbol_mul, mul_apply_eq_comp, ← sub_smul]
  refine congrArg (fun c : ℂ => c • _) ?_
  push_cast
  ring

end Bost.Amenable.HigsonKasparov
