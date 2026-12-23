module

public import Bost.Criterion.GammaLift.Restricted

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ZeroAtInfty

namespace Bost.Criterion.GammaLift

open KK Analytic Statement LocallyCompact Criterion.Haar Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] {Z : CocompactSubspace G S}
  (P : ProperSupportedObject.{u,v} G) (c : (Obj.unit : Obj.{u} ℂ G).Cycle P.obj)
  (κ : Weight (Y := Z) μ) (hess : Essential c) (hsa : star c.operator = c.operator)
  (hn : ‖c.operator‖ ≤ 1) (W : CocompactSubspace G (Z × P.space))
  (hW : ∀ (y : Z) (h : C₀(P.space, ℂ)), FiberVanishes P W y h →
    (sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) * central P c.E.hilbert h = 0)

local notation "H₀" => c.E.hilbert.V
local notation "H₁" => C₀(Z, H₀)

def sharpField : H₁ →L[ℂ] H₁ := (sharpClass μ c κ hess hsa hn).operator.val

omit [T2Space G] in
theorem sharpField_apply (v : H₁) (y : Z) :
    sharpField μ P c κ hess hsa hn v y = (sharp μ c κ hess hsa y).val (v y) :=
  sharpClass_operator_apply μ c κ hess hsa hn v y

def multiplierField (K : C₀(Z × P.space, ℂ)) : H₁ →L[ℂ] H₁ := (multiplier P c.E.hilbert K).val

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace S]
  [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] in
theorem multiplierField_apply (K : C₀(Z × P.space, ℂ)) (v : H₁) (y : Z) :
    multiplierField P c K v y = c.E.hilbert.right (P.centerHom (slice y K)) (v y) := rfl

omit [T2Space G] in
theorem isAdjoint_sharpOperator :
    (liftModule (Z := Z) c).hilbert.IsAdjoint (sharpClass μ c κ hess hsa hn).operator.val
      (sharpClass μ c κ hess hsa hn).operator.val := fun x z => by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  have h := c.E.hilbert.isAdjoint_star (sharp μ c κ hess hsa y)
  rw [(isSelfAdjoint_sharp μ c κ hess hsa y).star_eq] at h
  have h1 := sharpField_apply μ P c κ hess hsa hn x y
  have h2 := sharpField_apply μ P c κ hess hsa hn z y
  exact (congrArg (fun w => c.E.hilbert.inner w ((show H₁ from z) y)) h1).trans
    ((h _ _).trans (congrArg (c.E.hilbert.inner ((show H₁ from x) y)) h2.symm))

omit [T2Space G] in
theorem sharpField_multiplierField (K : C₀(Z × P.space, ℂ)) (v : H₁) :
    sharpField μ P c κ hess hsa hn (multiplierField P c K v) =
      multiplierField P c K (sharpField μ P c κ hess hsa hn v) := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  rw [sharpField_apply, multiplierField_apply, multiplierField_apply, sharpField_apply]
  exact (DFunLike.congr_fun (congrArg Subtype.val
    (central_commute P c.E.hilbert (slice y K) (sharp μ c κ hess hsa y))) (v y)).symm

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] in
theorem sharp_square_mem_compact (y : Z) :
    (sharp μ c κ hess hsa y).val * (sharp μ c κ hess hsa y).val - 1 ∈
      c.E.hilbert.compactOperators := by
  have h1 := sharp_sub_mem_compact μ c κ hess hsa y
  have h2 := averaged_square_mem_compact μ c κ hess hsa y
  let a : c.E.hilbert.adjointable := pointOperator μ c κ hess hsa y
  have he : (sharp μ c κ hess hsa y).val * (sharp μ c κ hess hsa y).val - 1 =
      (averaged μ c κ y * averaged μ c κ y - 1) +
        (sharp μ c κ hess hsa y).val *
          ((sharp μ c κ hess hsa y).val - averaged μ c κ y) +
        ((sharp μ c κ hess hsa y).val - averaged μ c κ y) * a.val := by
    change _ = _ + _ + _ * averaged μ c κ y
    noncomm_ring
  rw [he]
  exact add_mem (add_mem h2 (c.E.hilbert.adjointable_mul_mem_compact _ h1))
    (c.E.hilbert.mul_adjointable_mem_compact a h1)

omit [T2Space G] in
include hW in
theorem exists_compactDefect (K : C₀(Z × P.space, ℂ)) (hK : star K = K) :
    ∃ T : (liftModule (Z := Z) c).hilbert.adjointable, star T = T ∧
      T.val ∈ (liftModule (Z := Z) c).hilbert.compactOperators ∧
      (∀ v, T.val v ∈ supportedVectors P W c.E) ∧
      ∀ v : H₁, (show H₁ from T.val v) =
        sharpField μ P c κ hess hsa hn (sharpField μ P c κ hess hsa hn
          (multiplierField P c K v)) - multiplierField P c K v := by
  let F : (liftModule (Z := Z) c).hilbert.adjointable := (sharpClass μ c κ hess hsa hn).operator
  let M : (liftModule (Z := Z) c).hilbert.adjointable := multiplier P c.E.hilbert K
  let T : (liftModule (Z := Z) c).hilbert.adjointable := (F * F - 1) * M
  have hF : star F = F := Subtype.ext
    (((liftModule (Z := Z) c).hilbert.isAdjoint_star F).unique
      (isAdjoint_sharpOperator μ P c κ hess hsa hn))
  have hM : star M = M := by
    refine Subtype.ext (((liftModule (Z := Z) c).hilbert.isAdjoint_star M).unique ?_)
    have h := Suspension.isAdjoint_field P.obj.admissible.2.1
      (T := centralFamily P c.E.hilbert K) (S := centralFamily P c.E.hilbert (star K)) fun y => by
        change c.E.hilbert.IsAdjoint (central P c.E.hilbert (slice y K)).val
          (central P c.E.hilbert (slice y (star K))).val
        rw [slice_star]
        exact isAdjoint_central P c.E.hilbert (slice y K)
    rw [hK] at h
    exact h
  have hc : Commute F M := Subtype.ext (ContinuousLinearMap.ext fun v =>
    sharpField_multiplierField μ P c κ hess hsa hn K v)
  have hc2 : Commute (F * F - 1) M :=
    (Commute.mul_left hc hc).sub_left (Commute.one_left M)
  have hval (v : H₁) (y : Z) : (show H₁ from T.val v) y =
      ((sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) *
        central P c.E.hilbert (slice y K)).val (v y) := by
    change sharpField μ P c κ hess hsa hn (sharpField μ P c κ hess hsa hn
        (multiplierField P c K v)) y - multiplierField P c K v y = _
    rw [sharpField_apply, sharpField_apply, multiplierField_apply]
    rfl
  refine ⟨T, ?_, ?_, fun v => ?_, fun v => rfl⟩
  · change star ((F * F - 1) * M) = (F * F - 1) * M
    rw [star_mul, star_sub, star_mul, star_one, hF, hM]
    exact hc2.eq.symm
  · let Φ : C₀(Z, H₀ →L[ℂ] H₀) := Suspension.ofBound
      (fun y => ((sharp μ c κ hess hsa y).val * (sharp μ c κ hess hsa y).val - 1) *
        (central P c.E.hilbert (slice y K)).val)
      (((continuous_subtype_val.comp (continuous_sharp μ c κ hess hsa hn)).mul
          (continuous_subtype_val.comp (continuous_sharp μ c κ hess hsa hn))).sub
        continuous_const |>.mul (centralFamily P c.E.hilbert K).continuous)
      (⟨⟨fun y => ((‖slice y K‖ : ℝ) : ℂ),
          Complex.continuous_ofReal.comp (continuous_slice K).norm⟩, by
        have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_slice K)
        rwa [Complex.ofReal_zero] at h⟩ : C₀(Z, ℂ)) 2 fun y => by
        change _ ≤ 2 * ‖((‖slice y K‖ : ℝ) : ℂ)‖
        rw [Complex.norm_real, norm_norm]
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_sub_le _ _).trans ?_)
          (norm_central_le P c.E.hilbert _) (norm_nonneg _) zero_le_two)
        have h1 : ‖(sharp μ c κ hess hsa y).val‖ ≤ 1 := norm_sharp_le μ c κ hess hsa y
        have h2 : ‖(sharp μ c κ hess hsa y).val * (sharp μ c κ hess hsa y).val‖ ≤ 1 :=
          (norm_mul_le _ _).trans ((mul_le_mul h1 h1 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
        have h3 : ‖(1 : H₀ →L[ℂ] H₀)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        linarith
    have he : T.val = Suspension.field (Suspension.toBCFCLM (𝕜 := ℂ) Φ) :=
      ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun y => hval v y
    rw [he]
    refine Suspension.field_mem_compact P.obj.admissible.2.1 Φ fun y => ?_
    exact c.E.hilbert.mul_adjointable_mem_compact (central P c.E.hilbert (slice y K))
      (sharp_square_mem_compact μ P c κ hess hsa y)
  · intro y h hh
    have h0 := hW y h hh
    have h1 : central P c.E.hilbert h *
        ((sharp μ c κ hess hsa y * sharp μ c κ hess hsa y - 1) *
          central P c.E.hilbert (slice y K)) = 0 := by
      rw [← mul_assoc, central_commute, h0, zero_mul]
    exact (congrArg (central P c.E.hilbert h).val (hval v y)).trans
      (DFunLike.congr_fun (congrArg Subtype.val h1) ((show H₁ from v) y))

variable {C : Type u} [NonUnitalCStarAlgebra C] [TopologicalSpace.SeparableSpace C]
  (N : CoeffSubmodule (Suspension.c0Module P.obj.admissible.2.1 c.E.hilbert Z) C)
  (β : IsometricAction ℂ G C)
  (hβ : ∀ (g : G) (x : C), N.coeff (β g x) = sectionAction P.obj g (N.coeff x))
  (hN : N.vectors = supportedVectors P W c.E)

omit [TopologicalSpace.SeparableSpace C] [T2Space G] in
include hW in
theorem restricted_compact_selfAdjoint (k : C₀(W, ℂ)) (hk : star k = k) :
    ((restrictedOperator μ P c κ hess hsa hn W N hN).val *
        (restrictedOperator μ P c κ hess hsa hn W N hN).val - 1) *
      representation P c W N hN k ∈ N.module.compactOperators := by
  obtain ⟨K₀, hK₀, -⟩ := exists_bounded_extension P W k
  let K : C₀(Z × P.space, ℂ) := (2 : ℂ)⁻¹ • (K₀ + star K₀)
  have hKs : star K = K := by
    change star ((2 : ℂ)⁻¹ • (K₀ + star K₀)) = (2 : ℂ)⁻¹ • (K₀ + star K₀)
    rw [star_smul, star_add, star_star, add_comm, star_inv₀, star_ofNat]
  have hKk (x : W) : K (x : Z × P.space) = k x := by
    have h1 : star (k x) = k x := by
      rw [← ZeroAtInftyContinuousMap.star_apply, hk]
    change (2 : ℂ)⁻¹ * (K₀ (x : Z × P.space) + star (K₀ (x : Z × P.space))) = k x
    rw [hK₀, h1]
    ring
  obtain ⟨T, hTs, hTc, hTN, hTv⟩ := exists_compactDefect μ P c κ hess hsa hn W hW K hKs
  have hTN' (v) : T.val v ∈ N.vectors := hN ▸ hTN v
  have h := N.restrictCLM_mem_compact T hTs hTN' hTc
  refine Eq.subst (motive := fun X => X ∈ N.module.compactOperators) ?_ h
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  have h1 : (representation P c W N hN k v).1 = (multiplier P c.E.hilbert K).val v.1 :=
    action_eq P c W N hN k K hKk v
  change (show H₁ from T.val v.1) =
    sharpField μ P c κ hess hsa hn (sharpField μ P c κ hess hsa hn
        (representation P c W N hN k v).1) - (representation P c W N hN k v).1
  rw [show (representation P c W N hN k v).1 = multiplierField P c K v.1 from h1]
  exact hTv v.1

omit [TopologicalSpace.SeparableSpace C] [T2Space G] in
include hW in
theorem restricted_compact_square (k : C₀(W, ℂ)) :
    ((restrictedOperator μ P c κ hess hsa hn W N hN).val *
        (restrictedOperator μ P c κ hess hsa hn W N hN).val - 1) *
      representation P c W N hN k ∈ N.module.compactOperators := by
  obtain ⟨a, ha, b, hb, hk⟩ : ∃ a : C₀(W, ℂ), star a = a ∧ ∃ b : C₀(W, ℂ), star b = b ∧
      k = a + Complex.I • b := by
    refine ⟨(2 : ℂ)⁻¹ • (k + star k), ?_, (-Complex.I * (2 : ℂ)⁻¹) • (k - star k), ?_, ?_⟩
    · rw [star_smul, star_add, star_star, add_comm, star_inv₀, star_ofNat]
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      change starRingEnd ℂ ((-Complex.I * (2 : ℂ)⁻¹) * (k x - starRingEnd ℂ (k x))) =
        (-Complex.I * (2 : ℂ)⁻¹) * (k x - starRingEnd ℂ (k x))
      rw [map_mul, map_mul, map_neg, Complex.conj_I, map_inv₀, map_sub, Complex.conj_conj,
        map_ofNat]
      ring
    · refine ZeroAtInftyContinuousMap.ext fun x => ?_
      change k x = (2 : ℂ)⁻¹ * (k x + star (k x)) +
        Complex.I * ((-Complex.I * (2 : ℂ)⁻¹) * (k x - star (k x)))
      have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [← mul_assoc, ← mul_assoc, hI]
      ring
  rw [hk, map_add, map_smul, mul_add, mul_smul_comm]
  exact add_mem (restricted_compact_selfAdjoint μ P c κ hess hsa hn W hW N hN a ha)
    (N.module.compactOperators.smul_mem _
      (restricted_compact_selfAdjoint μ P c κ hess hsa hn W hW N hN b hb))

def restrictedCycle : KasparovCycle (spaceObj ℂ W).alg.action β where
  E := restrictedModule P c W N β hβ hN
  countablyGenerated := countablyGenerated_restricted P c N
  grading := restrictedGrading P c W N hN
  grading_star := Subtype.ext ((N.module.isAdjoint_star (restrictedGrading P c W N hN)).unique
    (N.isAdjoint_restrictCLM (Suspension.isAdjoint_field P.obj.admissible.2.1
      (T := BoundedContinuousFunction.const Z c.grading.val)
      (S := BoundedContinuousFunction.const Z c.grading.val) fun _ => by
        have h := c.E.hilbert.isAdjoint_star c.grading
        rwa [c.grading_star] at h) (grading_mem P c W N hN) (grading_mem P c W N hN)))
  grading_square := Subtype.ext (ContinuousLinearMap.ext fun v => Subtype.ext
    (ZeroAtInftyContinuousMap.ext fun y => by
      change c.grading.val (c.grading.val ((show H₁ from v.1) y)) = (show H₁ from v.1) y
      exact DFunLike.congr_fun (congrArg Subtype.val c.grading_square) ((show H₁ from v.1) y)))
  grading_equivariant g := Subtype.ext (ContinuousLinearMap.ext fun v => Subtype.ext
    (ZeroAtInftyContinuousMap.ext fun y => by
      change c.E.act g (c.grading.val (c.E.act g⁻¹ ((show H₁ from v.1) (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.grading.val ((show H₁ from v.1) y)
      rw [inv_inv, smul_inv_smul]
      exact congrArg (fun T : c.E.hilbert.adjointable => T.val ((show H₁ from v.1) y))
        (c.grading_equivariant g)))
  representation := representation P c W N hN
  representation_star k := representation_isAdjoint P c W N hN k
  representation_bound k := norm_representation_le P c W N hN k
  representation_even k := ContinuousLinearMap.ext fun v => Subtype.ext
    (ZeroAtInftyContinuousMap.ext fun y => by
      change c.grading.val ((central P c.E.hilbert (slice y (extension P W k))).val
          ((show H₁ from v.1) y)) =
        (central P c.E.hilbert (slice y (extension P W k))).val
          (c.grading.val ((show H₁ from v.1) y))
      exact (DFunLike.congr_fun (congrArg Subtype.val (central_commute P c.E.hilbert
        (slice y (extension P W k)) c.grading)) ((show H₁ from v.1) y)).symm)
  representation_equivariant g k := ContinuousLinearMap.ext fun v => Subtype.ext (by
    let K : C₀(Z × P.space, ℂ) := zeroAtInftyAction (𝕜 := ℂ) (G := G) (X := Z × P.space)
      (A := ℂ) g (extension P W k)
    have hK (x : W) : K (x : Z × P.space) =
        (show C₀(W, ℂ) from (spaceObj ℂ W).alg.action g k) x := by
      change extension P W k (((g⁻¹ • x : W) : Z × P.space)) = (show C₀(W, ℂ) from k) (g⁻¹ • x)
      exact extension_apply P W k (g⁻¹ • x)
    refine Eq.trans ?_ (action_eq P c W N hN ((spaceObj ℂ W).alg.action g k) K hK v).symm
    refine ZeroAtInftyContinuousMap.ext fun y => ?_
    change c.E.act g (c.E.hilbert.right
        (P.centerHom (slice (g⁻¹ • y) (extension P W k)))
        (c.E.act g⁻¹ ((show H₁ from v.1) (g⁻¹⁻¹ • g⁻¹ • y)))) =
      c.E.hilbert.right (P.centerHom (slice y K)) ((show H₁ from v.1) y)
    have h1 : P.obj.alg.action g (P.centerHom (slice (g⁻¹ • y) (extension P W k))) =
        P.centerHom (slice y K) := P.equivariant g _ _ fun _ => rfl
    rw [inv_inv, smul_inv_smul, c.E.act_right, h1, ← c.E.act_mul, mul_inv_cancel, c.E.act_one])
  operator := restrictedOperator μ P c κ hess hsa hn W N hN
  operator_odd := Subtype.ext (ContinuousLinearMap.ext fun v => Subtype.ext
    (DFunLike.congr_fun (congrArg Subtype.val
      (sharpClass μ c κ hess hsa hn).operator_odd) v.1))
  compact_commutator k := by
    have h : (restrictedOperator μ P c κ hess hsa hn W N hN).val *
        representation P c W N hN k - representation P c W N hN k *
          (restrictedOperator μ P c κ hess hsa hn W N hN).val = 0 := by
      refine sub_eq_zero.mpr (ContinuousLinearMap.ext fun v => Subtype.ext ?_)
      exact sharpField_multiplierField μ P c κ hess hsa hn (extension P W k) v.1
    exact Eq.subst (motive := fun X => X ∈ N.module.compactOperators) h.symm (zero_mem _)
  compact_square k := restricted_compact_square μ P c κ hess hsa hn W hW N hN k
  compact_adjoint k := by
    have h : (star (restrictedOperator μ P c κ hess hsa hn W N hN)).val =
        (restrictedOperator μ P c κ hess hsa hn W N hN).val :=
      (N.module.isAdjoint_star (restrictedOperator μ P c κ hess hsa hn W N hN)).unique
        (N.isAdjoint_restrictCLM (isAdjoint_sharpOperator μ P c κ hess hsa hn)
          (operator_mem μ P c κ hess hsa hn W N hN) (operator_mem μ P c κ hess hsa hn W N hN))
    have h' : ((restrictedOperator μ P c κ hess hsa hn W N hN).val -
        (star (restrictedOperator μ P c κ hess hsa hn W N hN)).val) *
        representation P c W N hN k = 0 :=
      (congrArg (fun T : N.module.V →L[ℂ] N.module.V =>
        ((restrictedOperator μ P c κ hess hsa hn W N hN).val - T) *
        representation P c W N hN k) h).trans
          ((congrArg (· * representation P c W N hN k) (sub_self _)).trans (zero_mul _))
    exact Eq.subst (motive := fun X => X ∈ N.module.compactOperators) h'.symm (zero_mem _)
  compact_equivariance g k := by
    have h : (restrictedModule P c W N β hβ hN).translateMap g
        (restrictedOperator μ P c κ hess hsa hn W N hN).val =
        (restrictedOperator μ P c κ hess hsa hn W N hN).val := by
      refine ContinuousLinearMap.ext fun v => Subtype.ext (ZeroAtInftyContinuousMap.ext fun y => ?_)
      change c.E.act g (sharpField μ P c κ hess hsa hn
          (sectionModuleMap c.E g⁻¹ v.1) (g⁻¹ • y)) = sharpField μ P c κ hess hsa hn v.1 y
      rw [sharpField_apply, sharpField_apply, ← translate_sharp μ c κ hess hsa g y]
      change c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val
          (c.E.act g⁻¹ (v.1 (g⁻¹⁻¹ • g⁻¹ • y)))) =
        c.E.act g ((sharp μ c κ hess hsa (g⁻¹ • y)).val (c.E.act g⁻¹ (v.1 y)))
      rw [inv_inv, smul_inv_smul]
    let τ : N.module.V →L[ℂ] N.module.V := (restrictedModule P c W N β hβ hN).translateMap g
      (restrictedOperator μ P c κ hess hsa hn W N hN).val
    have h' : (τ - (restrictedOperator μ P c κ hess hsa hn W N hN).val) *
        representation P c W N hN k = 0 :=
      (congrArg (fun T : N.module.V →L[ℂ] N.module.V =>
        (T - (restrictedOperator μ P c κ hess hsa hn W N hN).val) *
          representation P c W N hN k) h).trans
          ((congrArg (· * representation P c W N hN k) (sub_self _)).trans (zero_mul _))
    change (τ - (restrictedOperator μ P c κ hess hsa hn W N hN).val) *
      representation P c W N hN k ∈ N.module.compactOperators
    exact Eq.subst (motive := fun X => X ∈ N.module.compactOperators) h'.symm (zero_mem _)

end Bost.Criterion.GammaLift
