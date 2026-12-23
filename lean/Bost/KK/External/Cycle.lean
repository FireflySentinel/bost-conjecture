module

public import Bost.KK.External.Scalar
public import Bost.KK.Relations
public import Bost.LocallyCompact.KasparovGroupRestriction
public import Bost.Analytic.HilbertModuleSeparable

@[expose] public section

noncomputable section
open TopologicalSpace
open scoped TensorProduct


namespace Bost

namespace Analytic.ContinuousKasparovCycle

open KK.External

universe v w

variable {H : Type*} [Group H] [TopologicalSpace H] {N : Type v} [NonUnitalCStarAlgebra N]
  [SeparableSpace N] {α β : IsometricAction ℂ H ℂ}

omit [TopologicalSpace H] in
theorem complex_apply (γ : IsometricAction ℂ H ℂ) (g : H) (z : ℂ) : γ g z = z := by
  simpa using γ.map_smul g z 1

local instance : PartialOrder N := CStarAlgebra.spectralOrder N

local instance : StarOrderedRing N := CStarAlgebra.spectralOrderedRing N

section Construction

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [StarRing A] [CStarRing A]
  {α₀ : IsometricAction ℂ H A}
  (c : ContinuousKasparovCycle.{_, _, _, _, w} α₀ β) (ν : IsometricAction ℂ H N)

def tensorLin (g : H) : N →ₗ[ℂ] N where
  toFun := ν g
  map_add' := map_add (ν g)
  map_smul' := ν.map_smul g

omit [TopologicalSpace H] [SeparableSpace N] in
theorem tensorLin_star [ν.PreservesStar] (g : H) (a b : N) :
    tensorLin ν g (star a * b) = star (tensorLin ν g a) * tensorLin ν g b := by
  change ν g (star a * b) = star (ν g a) * ν g b
  rw [map_mul, IsometricAction.PreservesStar.map_star]

omit [CStarRing A] in
theorem inner_act (g : H) (x y : c.E.hilbert.V) :
    c.E.hilbert.inner (c.E.act g x) (c.E.act g y) = c.E.hilbert.inner x y := by
  rw [c.E.act_inner, complex_apply]

variable [ν.PreservesStar]

def tensorActMap (g : H) :
    (Scalar.hilb N c.E.hilbert).V →L[ℂ] (Scalar.hilb N c.E.hilbert).V :=
  Scalar.twist (c.E.act g).toLinearEquiv.toLinearMap (tensorLin ν g) (c.inner_act g)
    (tensorLin_star ν g) (ν.norm_apply g)

omit [SeparableSpace N] [CStarRing A] in
@[simp] theorem tensorActMap_tmul (g : H) (v : c.E.hilbert.V) (n : N) :
    c.tensorActMap ν g (Scalar.tmul N c.E.hilbert v n) =
      Scalar.tmul N c.E.hilbert (c.E.act g v) (ν g n) :=
  Scalar.twist_tmul _ _ _ _ _ v n

omit [SeparableSpace N] [CStarRing A] in
theorem inner_tensorActMap (g : H) (x y : (Scalar.hilb N c.E.hilbert).V) :
    (Scalar.hilb N c.E.hilbert).inner (c.tensorActMap ν g x) (c.tensorActMap ν g y) =
      ν g ((Scalar.hilb N c.E.hilbert).inner x y) :=
  Scalar.inner_twist _ _ _ _ _ x y

omit [SeparableSpace N] [CStarRing A] in
theorem tensorActMap_mul (g h : H) :
    c.tensorActMap ν (g * h) = (c.tensorActMap ν g).comp (c.tensorActMap ν h) :=
  Scalar.ext_tmul N c.E.hilbert fun v n => by
    rw [ContinuousLinearMap.comp_apply, tensorActMap_tmul, tensorActMap_tmul, tensorActMap_tmul,
      c.E.act_mul, ν.mul_apply]

omit [SeparableSpace N] [CStarRing A] in
theorem tensorActMap_one : c.tensorActMap ν 1 = ContinuousLinearMap.id ℂ _ :=
  Scalar.ext_tmul N c.E.hilbert fun v n => by
    rw [tensorActMap_tmul, c.E.act_one, ν.one_apply, ContinuousLinearMap.id_apply]

omit [SeparableSpace N] [CStarRing A] in
theorem norm_tensorActMap (g : H) (x : (Scalar.hilb N c.E.hilbert).V) :
    ‖c.tensorActMap ν g x‖ = ‖x‖ := by
  have h : ‖c.tensorActMap ν g x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← (Scalar.hilb N c.E.hilbert).inner_norm, ← (Scalar.hilb N c.E.hilbert).inner_norm,
      inner_tensorActMap, ν.norm_apply]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

omit [SeparableSpace N] [CStarRing A] in
theorem tensorActMap_inv_apply (g : H) (x : (Scalar.hilb N c.E.hilbert).V) :
    c.tensorActMap ν g (c.tensorActMap ν g⁻¹ x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← tensorActMap_mul, mul_inv_cancel, tensorActMap_one,
    ContinuousLinearMap.id_apply]

omit [SeparableSpace N] [CStarRing A] in
theorem tensorActMap_apply_inv (g : H) (x : (Scalar.hilb N c.E.hilbert).V) :
    c.tensorActMap ν g⁻¹ (c.tensorActMap ν g x) = x := by
  rw [← ContinuousLinearMap.comp_apply, ← tensorActMap_mul, inv_mul_cancel, tensorActMap_one,
    ContinuousLinearMap.id_apply]

def tensorAct (g : H) : (Scalar.hilb N c.E.hilbert).V ≃ₗᵢ[ℂ] (Scalar.hilb N c.E.hilbert).V where
  toLinearEquiv := LinearEquiv.ofLinearMap (c.tensorActMap ν g).toLinearMap
    (c.tensorActMap ν g⁻¹).toLinearMap (LinearMap.ext (c.tensorActMap_inv_apply ν g))
    (LinearMap.ext (c.tensorActMap_apply_inv ν g))
  norm_map' := c.norm_tensorActMap ν g

omit [SeparableSpace N] [CStarRing A] in
theorem tensorAct_apply (g : H) (x : (Scalar.hilb N c.E.hilbert).V) :
    c.tensorAct ν g x = c.tensorActMap ν g x := rfl

abbrev tensorModule : EquivariantHilbertModule.{max w v} ν where
  hilbert := Scalar.hilb N c.E.hilbert
  act := c.tensorAct ν
  act_one x := by rw [tensorAct_apply, tensorActMap_one, ContinuousLinearMap.id_apply]
  act_mul g h x := by
    rw [tensorAct_apply, tensorAct_apply, tensorAct_apply, tensorActMap_mul,
      ContinuousLinearMap.comp_apply]
  act_right g x b := by
    rw [tensorAct_apply, tensorAct_apply]
    have h : (c.tensorActMap ν g).comp ((Scalar.hilb N c.E.hilbert).right b) =
        ((Scalar.hilb N c.E.hilbert).right (ν g b)).comp (c.tensorActMap ν g) :=
      Scalar.ext_tmul N c.E.hilbert fun v n => by
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Scalar.right_tmul_eq,
          tensorActMap_tmul, tensorActMap_tmul, Scalar.right_tmul_eq, map_mul]
    exact DFunLike.congr_fun h x
  act_inner g x y := c.inner_tensorActMap ν g x y

omit [SeparableSpace N] [CStarRing A] in
theorem tensor_translateMap_amp (g : H) (T : c.E.hilbert.adjointable) :
    (c.tensorModule ν).translateMap g (Scalar.amp N c.E.hilbert T).val =
      (Scalar.amp N c.E.hilbert (c.E.translate g T)).val :=
  Scalar.ext_tmul N c.E.hilbert fun v n => by
    change c.tensorActMap ν g ((Scalar.amp N c.E.hilbert T).val
      (c.tensorActMap ν g⁻¹ (Scalar.tmul N c.E.hilbert v n))) = _
    rw [tensorActMap_tmul, Scalar.amp_tmul, tensorActMap_tmul, Scalar.amp_tmul,
      EquivariantHilbertModule.translate_val, EquivariantHilbertModule.translateMap_apply,
      ← ν.mul_apply, mul_inv_cancel, ν.one_apply]

omit [SeparableSpace N] [CStarRing A] in
theorem continuous_tensorActMapElementary [ν.StronglyContinuous]
    (v : c.E.hilbert.V) (n : N) : Continuous (fun g : H => c.tensorActMap ν g (Scalar.tmul N c.E.hilbert v n)) := by
  have hv : Continuous fun g : H => c.E.act g v := c.continuous_module.continuous_orbit v
  have hn : Continuous fun g : H => ν g n := IsometricAction.StronglyContinuous.continuous_orbit n
  have h := (Scalar.tmul N c.E.hilbert).continuous₂.comp (hv.prodMk hn)
  refine h.congr ?_
  intro g
  exact (c.tensorActMap_tmul ν g v n).symm

omit [SeparableSpace N] [CStarRing A] in
theorem continuous_tensorActMap [ν.StronglyContinuous]
    (x : (Scalar.hilb N c.E.hilbert).V) : Continuous (fun g : H => c.tensorActMap ν g x) := by
  have hi : ∀ g : H, Isometry (c.tensorActMap ν g) := fun g => (c.tensorAct ν g).isometry
  have hs := Scalar.dense_span_tmul N c.E.hilbert
  have hc : ∀ y ∈ Set.range (fun p : c.E.hilbert.V × N => Scalar.tmul N c.E.hilbert p.1 p.2),
      Continuous fun g : H => c.tensorActMap ν g y := by
    rintro _ ⟨⟨v,n⟩,rfl⟩
    exact c.continuous_tensorActMapElementary ν v n
  have hh := @continuous_of_dense_linear_span H (Scalar.hilb N c.E.hilbert).V _ _ _
    (fun g => c.tensorActMap ν g) hi _ hs hc x
  exact hh

end Construction

section Construction

variable (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (ν : IsometricAction ℂ H N) [ν.PreservesStar]

def tensorUnitRep : c.E.hilbert.adjointable :=
  ⟨c.representation 1, c.representation 1, by simpa using c.representation_star 1⟩

theorem tensorUnitRep_mul : c.tensorUnitRep * c.tensorUnitRep = c.tensorUnitRep :=
  Subtype.ext (by
    change c.representation 1 * c.representation 1 = c.representation 1
    rw [← map_mul, mul_one])

theorem star_tensorUnitRep : star c.tensorUnitRep = c.tensorUnitRep :=
  Subtype.ext ((c.E.hilbert.isAdjoint_star c.tensorUnitRep).unique
    (by change c.E.hilbert.IsAdjoint (c.representation 1) (c.representation 1)
        simpa using c.representation_star 1))

omit [SeparableSpace N] in
theorem lmul_mul_amp (T : c.E.hilbert.adjointable) (a : N) :
    Scalar.lmul N c.E.hilbert a * Scalar.amp N c.E.hilbert T =
      Scalar.amp N c.E.hilbert T * Scalar.lmul N c.E.hilbert a :=
  Subtype.ext (Scalar.amp_lmul_comm N c.E.hilbert T a).symm

def tensorRepAdj (a : N) : (Scalar.hilb N c.E.hilbert).adjointable :=
  Scalar.amp N c.E.hilbert c.tensorUnitRep * Scalar.lmul N c.E.hilbert a

omit [SeparableSpace N] in
theorem amp_mul_tensorRepAdj (T : c.E.hilbert.adjointable) (a : N) :
    Scalar.amp N c.E.hilbert T * c.tensorRepAdj a =
      Scalar.amp N c.E.hilbert (T * c.tensorUnitRep) * Scalar.lmul N c.E.hilbert a := by
  rw [tensorRepAdj, ← mul_assoc, ← map_mul]

omit [SeparableSpace N] in
theorem tensorRepAdj_mul_amp (T : c.E.hilbert.adjointable) (a : N) :
    c.tensorRepAdj a * Scalar.amp N c.E.hilbert T =
      Scalar.amp N c.E.hilbert (c.tensorUnitRep * T) * Scalar.lmul N c.E.hilbert a := by
  let f := Scalar.amp N c.E.hilbert
  let p := f c.tensorUnitRep
  let b := Scalar.lmul N c.E.hilbert a
  change (p*b)*f T = f (c.tensorUnitRep*T)*b
  calc
    _ = p*(b*f T) := mul_assoc _ _ _
    _ = p*(f T*b) := congrArg (p*·) (c.lmul_mul_amp T a)
    _ = (p*f T)*b := (mul_assoc _ _ _).symm
    _ = _ := congrArg (·*b) (map_mul f c.tensorUnitRep T).symm

omit [SeparableSpace N] in
theorem star_tensorRepAdj (a : N) : star (c.tensorRepAdj a) = c.tensorRepAdj (star a) := by
  rw [tensorRepAdj, tensorRepAdj, star_mul, ← map_star, ← map_star, star_tensorUnitRep,
    lmul_mul_amp]

omit [SeparableSpace N] in
theorem tensorRepAdj_def (a : N) :
    c.tensorRepAdj a = Scalar.amp N c.E.hilbert c.tensorUnitRep * Scalar.lmul N c.E.hilbert a := rfl

omit [SeparableSpace N] in
theorem tensorRepAdj_mul (a b : N) :
    c.tensorRepAdj (a * b) = c.tensorRepAdj a * c.tensorRepAdj b := by
  rw [c.tensorRepAdj_def b, ← mul_assoc, tensorRepAdj_mul_amp, tensorUnitRep_mul, mul_assoc,
    ← map_mul]
  rfl

def tensorRep : N →ₙₐ[ℂ] ((Scalar.hilb N c.E.hilbert).V →L[ℂ] (Scalar.hilb N c.E.hilbert).V) where
  toFun a := (c.tensorRepAdj a).val
  map_smul' r a := by
    change (Scalar.amp N c.E.hilbert c.tensorUnitRep * Scalar.lmul N c.E.hilbert (r • a)).val = _
    rw [map_smul, mul_smul_comm]
    rfl
  map_zero' := by
    change (Scalar.amp N c.E.hilbert c.tensorUnitRep * Scalar.lmul N c.E.hilbert 0).val = 0
    rw [map_zero, mul_zero]
    rfl
  map_add' a b := by
    change (Scalar.amp N c.E.hilbert c.tensorUnitRep * Scalar.lmul N c.E.hilbert (a + b)).val = _
    rw [map_add, mul_add]
    rfl
  map_mul' a b := by
    change (c.tensorRepAdj (a * b)).val = (c.tensorRepAdj a * c.tensorRepAdj b).val
    rw [c.tensorRepAdj_mul]

omit [SeparableSpace N] in
theorem tensorRep_apply (a : N) : c.tensorRep a = (c.tensorRepAdj a).val := rfl

omit [SeparableSpace N] in
@[simp] theorem tensorRep_tmul (a : N) (v : c.E.hilbert.V) (n : N) :
    c.tensorRep a (Scalar.tmul N c.E.hilbert v n) =
      Scalar.tmul N c.E.hilbert (c.representation 1 v) (a * n) := by
  rw [tensorRep_apply, tensorRepAdj, Subalgebra.coe_mul, mul_apply_eq_comp,
    Scalar.lmul_tmul, Scalar.amp_tmul]
  rfl

omit [SeparableSpace N] in
theorem tensor_translateMap_rep (g : H) (a : N) :
    (c.tensorModule ν).translateMap g (c.tensorRep a) = c.tensorRep (ν g a) :=
  Scalar.ext_tmul N c.E.hilbert fun v n => by
    change c.tensorActMap ν g (c.tensorRep a
      (c.tensorActMap ν g⁻¹ (Scalar.tmul N c.E.hilbert v n))) = _
    rw [tensorActMap_tmul, tensorRep_tmul, tensorActMap_tmul, tensorRep_tmul, map_mul,
      ← ν.mul_apply, mul_inv_cancel, ν.one_apply]
    have h := DFunLike.congr_fun (c.representation_equivariant g 1) v
    rw [EquivariantHilbertModule.translateMap_apply, complex_apply] at h
    rw [h]

omit [SeparableSpace N] in
theorem tensorGrading_equivariant (g : H) :
    (c.tensorModule ν).translate g (Scalar.amp N c.E.hilbert c.grading) =
      Scalar.amp N c.E.hilbert c.grading := by
  apply Subtype.ext
  exact (c.tensor_translateMap_amp ν g c.grading).trans
    (congrArg (fun T : c.E.hilbert.adjointable => (Scalar.amp N c.E.hilbert T).val)
      (c.grading_equivariant g))

omit [SeparableSpace N] in
theorem tensorDefect_eq (g : H) (a : N) :
    (Scalar.amp N c.E.hilbert ((c.E.translate g c.operator-c.operator)*c.tensorUnitRep)*
      Scalar.lmul N c.E.hilbert a).val =
    ((c.tensorModule ν).translateMap g (Scalar.amp N c.E.hilbert c.operator).val -
      (Scalar.amp N c.E.hilbert c.operator).val) * (c.tensorRepAdj a).val := by
  let f := Scalar.amp N c.E.hilbert
  let b := Scalar.lmul N c.E.hilbert a
  let delta := c.E.translate g c.operator-c.operator
  have h : f (delta*c.tensorUnitRep)*b = (f (c.E.translate g c.operator)-f c.operator)*c.tensorRepAdj a :=
    (c.amp_mul_tensorRepAdj (c.E.translate g c.operator-c.operator) a).symm.trans
      (congrArg (·*c.tensorRepAdj a) (map_sub f _ _))
  exact (congrArg Subtype.val h).trans
    (congrArg (fun T => (T-(f c.operator).val)*(c.tensorRepAdj a).val)
      (c.tensor_translateMap_amp ν g c.operator).symm)

omit [SeparableSpace N] in
theorem tensorDefect_continuous (a : N) :
    Continuous fun g : H =>
      ((c.tensorModule ν).translateMap g (Scalar.amp N c.E.hilbert c.operator).val -
        (Scalar.amp N c.E.hilbert c.operator).val) * (c.tensorRepAdj a).val := by
  let b := Scalar.lmul N c.E.hilbert a
  let delta (g : H) : c.E.hilbert.adjointable :=
    (c.E.translate g c.operator-c.operator)*c.tensorUnitRep
  have hDelta : Continuous delta := continuous_induced_rng.2 (c.continuous_equivariance_defect 1)
  let L := (ContinuousLinearMap.mul ℂ ((Scalar.hilb N c.E.hilbert).V →L[ℂ]
    (Scalar.hilb N c.E.hilbert).V)).flip b.val
  exact (L.continuous.comp ((Scalar.ampCLM N c.E.hilbert).continuous.comp hDelta)).congr
    (fun g => c.tensorDefect_eq ν g a)

omit [SeparableSpace N] in
theorem tensorDefect_compact (g : H) (a : N) :
    ((c.tensorModule ν).translateMap g (Scalar.amp N c.E.hilbert c.operator).val -
      (Scalar.amp N c.E.hilbert c.operator).val) * (c.tensorRepAdj a).val ∈
        (Scalar.hilb N c.E.hilbert).compactOperators := by
  let T : c.E.hilbert.adjointable := (c.E.translate g c.operator-c.operator)*c.tensorUnitRep
  have h : T.val ∈ c.E.hilbert.compactOperators := c.compact_equivariance g 1
  exact c.tensorDefect_eq ν g a ▸ Scalar.amp_mul_lmul_mem_compact N c.E.hilbert h a

omit [SeparableSpace N] in
theorem tensorOperator_odd : Scalar.amp N c.E.hilbert c.grading*Scalar.amp N c.E.hilbert c.operator =
    -(Scalar.amp N c.E.hilbert c.operator*Scalar.amp N c.E.hilbert c.grading) := by
  let f := Scalar.amp N c.E.hilbert
  let J := c.grading
  let T := c.operator
  exact (map_mul f J T).symm.trans ((congrArg f c.operator_odd).trans
    ((map_neg f (T*J)).trans (congrArg Neg.neg (map_mul f T J))))

omit [SeparableSpace N] in
theorem tensorCompact_commutator (a : N) :
    (Scalar.amp N c.E.hilbert c.operator*c.tensorRepAdj a-c.tensorRepAdj a*Scalar.amp N c.E.hilbert c.operator).val ∈
      (Scalar.hilb N c.E.hilbert).compactOperators := by
  let f := Scalar.amp N c.E.hilbert
  let T := c.operator
  let p := c.tensorUnitRep
  let b := Scalar.lmul N c.E.hilbert a
  let S : c.E.hilbert.adjointable := T*p-p*T
  have h : f T*c.tensorRepAdj a-c.tensorRepAdj a*f T=f S*b := by
    calc
      _ = f (T*p)*b-f (p*T)*b := congrArg₂ Sub.sub (c.amp_mul_tensorRepAdj T a) (c.tensorRepAdj_mul_amp T a)
      _ = (f (T*p)-f (p*T))*b := (sub_mul _ _ _).symm
      _ = _ := congrArg (·*b) (map_sub f _ _).symm
  have hk : S.val ∈ c.E.hilbert.compactOperators := c.compact_commutator 1
  exact congrArg (fun U : (Scalar.hilb N c.E.hilbert).adjointable => U.val) h.symm ▸
    Scalar.amp_mul_lmul_mem_compact N c.E.hilbert hk a

omit [SeparableSpace N] in
theorem tensorCompact_square (a : N) :
    ((Scalar.amp N c.E.hilbert c.operator*Scalar.amp N c.E.hilbert c.operator-1)*c.tensorRepAdj a).val ∈
      (Scalar.hilb N c.E.hilbert).compactOperators := by
  let f := Scalar.amp N c.E.hilbert
  let T := c.operator
  let S : c.E.hilbert.adjointable := T*T-1
  let b := c.tensorRepAdj a
  have hs : f S=f T*f T-1 :=
    (map_sub f (T*T) 1).trans (congrArg₂ Sub.sub (map_mul f T T) (map_one f))
  have he := (c.amp_mul_tensorRepAdj S a).symm.trans
    (congrArg (fun U : (Scalar.hilb N c.E.hilbert).adjointable => U*b) hs)
  have hk : (S*c.tensorUnitRep).val ∈ c.E.hilbert.compactOperators := c.compact_square 1
  exact congrArg (fun U : (Scalar.hilb N c.E.hilbert).adjointable => U.val) he ▸
    Scalar.amp_mul_lmul_mem_compact N c.E.hilbert hk a

omit [SeparableSpace N] in
theorem tensorCompact_adjoint (a : N) :
    ((Scalar.amp N c.E.hilbert c.operator-star (Scalar.amp N c.E.hilbert c.operator))*c.tensorRepAdj a).val ∈
      (Scalar.hilb N c.E.hilbert).compactOperators := by
  let f := Scalar.amp N c.E.hilbert
  let T := c.operator
  let S : c.E.hilbert.adjointable := T-star T
  let b := c.tensorRepAdj a
  have hS : f S=f T-star (f T) := (map_sub f T (star T)).trans (congrArg (f T-·) (map_star f T))
  have hEq := (c.amp_mul_tensorRepAdj S a).symm.trans
    (congrArg (fun U : (Scalar.hilb N c.E.hilbert).adjointable => U*b) hS)
  have hK : (S*c.tensorUnitRep).val ∈ c.E.hilbert.compactOperators := c.compact_adjoint 1
  exact congrArg (fun U : (Scalar.hilb N c.E.hilbert).adjointable => U.val) hEq ▸
    Scalar.amp_mul_lmul_mem_compact N c.E.hilbert hK a

omit [SeparableSpace N] in
theorem tensorRep_even (a : N) :
    (Scalar.amp N c.E.hilbert c.grading * c.tensorRepAdj a).val =
      (c.tensorRepAdj a * Scalar.amp N c.E.hilbert c.grading).val := by
  let f := Scalar.amp N c.E.hilbert
  let b := Scalar.lmul N c.E.hilbert a
  have h : c.grading*c.tensorUnitRep = c.tensorUnitRep*c.grading := Subtype.ext (c.representation_even 1)
  exact congrArg Subtype.val ((c.amp_mul_tensorRepAdj c.grading a).trans
    ((congrArg (fun T => f T*b) h).trans (c.tensorRepAdj_mul_amp c.grading a).symm))

end Construction

def tensor (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (ν : IsometricAction ℂ H N)
    [ν.PreservesStar] [ν.StronglyContinuous] : ContinuousKasparovCycle.{_, _, _, _, max w v} ν ν where
  E := c.tensorModule ν
  countablyGenerated := by
    have : SeparableSpace c.E.hilbert.V := c.E.hilbert.separableSpace_of_countablyGenerated c.countablyGenerated
    have : SeparableSpace (Scalar.hilb N c.E.hilbert).V := Scalar.separableSpace N c.E.hilbert
    exact (Scalar.hilb N c.E.hilbert).countablyGenerated_of_separableSpace
  grading := Scalar.amp N c.E.hilbert c.grading
  grading_star := by rw [← map_star, c.grading_star]
  grading_square := by rw [← map_mul, c.grading_square, map_one]
  grading_equivariant := c.tensorGrading_equivariant ν
  representation := c.tensorRep
  representation_star a := by
    have h := (Scalar.hilb N c.E.hilbert).isAdjoint_star (c.tensorRepAdj a)
    rwa [c.star_tensorRepAdj] at h
  representation_bound a := by
    have h1 : ‖(Scalar.amp N c.E.hilbert c.tensorUnitRep).val‖ ≤ 1 :=
      (Scalar.norm_amp_le N c.E.hilbert _).trans ((c.representation_bound 1).trans_eq norm_one)
    calc ‖c.tensorRep a‖
        ≤ ‖(Scalar.amp N c.E.hilbert c.tensorUnitRep).val‖ * ‖(Scalar.lmul N c.E.hilbert a).val‖ :=
          norm_mul_le _ _
      _ ≤ 1 * ‖a‖ := mul_le_mul h1 (Scalar.norm_lmul_le N c.E.hilbert a) (norm_nonneg _) zero_le_one
      _ = ‖a‖ := one_mul _
  representation_even := c.tensorRep_even
  representation_equivariant g a := c.tensor_translateMap_rep ν g a
  operator := Scalar.amp N c.E.hilbert c.operator
  operator_odd := c.tensorOperator_odd
  compact_commutator := c.tensorCompact_commutator
  compact_square := c.tensorCompact_square
  compact_adjoint := c.tensorCompact_adjoint
  compact_equivariance := c.tensorDefect_compact ν
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨c.continuous_tensorActMap ν⟩
  continuous_equivariance_defect := c.tensorDefect_continuous ν

variable (c : ContinuousKasparovCycle.{_, _, _, _, w} α β) (ν : IsometricAction ℂ H N)
  [ν.PreservesStar] [ν.StronglyContinuous]

def tensorTmul : c.E.hilbert.V →L[ℂ] N →L[ℂ] (c.tensor ν).E.hilbert.V :=
  Scalar.tmul N c.E.hilbert

theorem norm_tensorTmul_le (v : c.E.hilbert.V) (n : N) : ‖c.tensorTmul ν v n‖ ≤ ‖v‖ * ‖n‖ :=
  (Scalar.norm_tmul N c.E.hilbert v n).le

theorem dense_span_tensorTmul :
    Dense (Submodule.span ℂ (Set.range fun p : c.E.hilbert.V × N => c.tensorTmul ν p.1 p.2) :
      Set (c.tensor ν).E.hilbert.V) :=
  Scalar.dense_span_tmul N c.E.hilbert

@[simp] theorem tensor_inner_tmul (v v' : c.E.hilbert.V) (n n' : N) :
    (c.tensor ν).E.hilbert.inner (c.tensorTmul ν v n) (c.tensorTmul ν v' n') =
      c.E.hilbert.inner v v' • (star n * n') :=
  Scalar.inner_tmul N c.E.hilbert v v' n n'

@[simp] theorem tensor_right_tmul (b : N) (v : c.E.hilbert.V) (n : N) :
    (c.tensor ν).E.hilbert.right b (c.tensorTmul ν v n) = c.tensorTmul ν v (n * b) :=
  Scalar.right_tmul_eq N c.E.hilbert b v n

@[simp] theorem tensor_act_tmul (g : H) (v : c.E.hilbert.V) (n : N) :
    (c.tensor ν).E.act g (c.tensorTmul ν v n) = c.tensorTmul ν (c.E.act g v) (ν g n) :=
  c.tensorActMap_tmul ν g v n

@[simp] theorem tensor_representation_tmul (a : N) (v : c.E.hilbert.V) (n : N) :
    (c.tensor ν).representation a (c.tensorTmul ν v n) =
      c.tensorTmul ν (c.representation 1 v) (a * n) :=
  c.tensorRep_tmul a v n

@[simp] theorem tensor_grading_tmul (v : c.E.hilbert.V) (n : N) :
    (c.tensor ν).grading.val (c.tensorTmul ν v n) = c.tensorTmul ν (c.grading.val v) n :=
  Scalar.amp_tmul N c.E.hilbert c.grading v n

@[simp] theorem tensor_operator_tmul (v : c.E.hilbert.V) (n : N) :
    (c.tensor ν).operator.val (c.tensorTmul ν v n) = c.tensorTmul ν (c.operator.val v) n :=
  Scalar.amp_tmul N c.E.hilbert c.operator v n

@[simp] theorem tensor_star_operator_tmul (v : c.E.hilbert.V) (n : N) :
    (star (c.tensor ν).operator).val (c.tensorTmul ν v n) =
      c.tensorTmul ν ((star c.operator).val v) n := by
  change (star (Scalar.amp N c.E.hilbert c.operator)).val (Scalar.tmul N c.E.hilbert v n) = _
  rw [← map_star]
  exact Scalar.amp_tmul N c.E.hilbert _ v n


end Analytic.ContinuousKasparovCycle

end Bost
