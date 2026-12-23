module

public import Bost.Amenable.Asymptotic.OddProductSlots
public import Bost.Amenable.Asymptotic.OddProductFields
public import Bost.Amenable.Asymptotic.OddProductSource
public import Bost.Amenable.Asymptotic.WeightCycle

@[expose] public section

noncomputable section
open TopologicalSpace ContinuousLinearMap Matrix
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group KK.Suspension Criterion.Universal
  Amenable.HigsonKasparov.OddSuspension

universe u v

set_option Elab.async false
set_option quotPrecheck false

section Generic

variable {C : Type*} [NonUnitalCStarAlgebra C] {W Z N : HilbertModule ℂ C} {ι : Type*} [Fintype ι]
  (s : Slots W Z ι)

def slotBilinear (U : ι → ι → ℂ) {V1 V2 : Type*} [NormedAddCommGroup V1] [NormedSpace ℂ V1]
    [NormedAddCommGroup V2] [NormedSpace ℂ V2] (Φ : ι → V1 →L[ℂ] (W.V →L[ℂ] W.V))
    (Ψ : ι → V2 →L[ℂ] W.V) : V1 →L[ℂ] (V2 →L[ℂ] Z.V) :=
  ∑ p, ∑ q, U p q • (ContinuousLinearMap.compL ℂ V2 W.V Z.V (s.ins p)).comp
    (((ContinuousLinearMap.compL ℂ V2 W.V W.V).flip (Ψ q)).comp (Φ q))

theorem slotBilinear_apply (U : ι → ι → ℂ) {V1 V2 : Type*} [NormedAddCommGroup V1]
    [NormedSpace ℂ V1] [NormedAddCommGroup V2] [NormedSpace ℂ V2]
    (Φ : ι → V1 →L[ℂ] (W.V →L[ℂ] W.V)) (Ψ : ι → V2 →L[ℂ] W.V) (e : V1) (η : V2) :
    slotBilinear s U Φ Ψ e η = ∑ p, ∑ q, U p q • s.ins p (Φ q e (Ψ q η)) := by
  simp only [slotBilinear, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]

omit [Fintype ι] in
theorem slot_mem_mixedCompact (p : ι) (P : N.V →L[ℂ] W.V) (J : W.V → N.V)
    (hJ : ∀ w η, N.inner (J w) η = W.inner w (P η)) {k : W.V →L[ℂ] W.V}
    (hk : k ∈ W.compactOperators) : (s.ins p).comp (k.comp P) ∈ N.mixedCompactOperators Z := by
  let L : (W.V →L[ℂ] W.V) →L[ℂ] (N.V →L[ℂ] Z.V) :=
    (ContinuousLinearMap.compL ℂ N.V W.V Z.V (s.ins p)).comp
      ((ContinuousLinearMap.compL ℂ N.V W.V W.V).flip P)
  have h : Submodule.span ℂ (Set.range fun a : W.V × W.V => W.rankOne a.1 a.2) ≤
      Submodule.comap L.toLinearMap (N.mixedCompactOperators Z) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u, w⟩, rfl⟩
    have e : L (W.rankOne u w) = N.mixedRankOne Z (s.ins p u) (J w) := by
      refine ContinuousLinearMap.ext fun η => ?_
      change s.ins p (W.right (W.inner w (P η)) u) = Z.right (N.inner (J w) η) (s.ins p u)
      rw [s.right, hJ]
    change L (W.rankOne u w) ∈ N.mixedCompactOperators Z
    rw [e]
    exact N.mixedRankOne_mem_compact Z _ _
  exact Submodule.topologicalClosure_minimal _ h
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hk

def slotSum (U : ι → ι → ℂ) (D : ι → N.V →L[ℂ] W.V) : N.V →L[ℂ] Z.V :=
  ∑ p, ∑ q, U p q • (s.ins p).comp (D q)

theorem slotSum_apply (U : ι → ι → ℂ) (D : ι → N.V →L[ℂ] W.V) (η : N.V) :
    slotSum s U D η = ∑ p, ∑ q, U p q • s.ins p (D q η) := by
  simp only [slotSum, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply]

theorem comp_sum_ins [DecidableEq ι] (U : ι → ι → ℂ) (f : ι → W.V) (p : ι) :
    s.comp p (∑ p', ∑ q, U p' q • s.ins p' (f q)) = ∑ q, U p q • f q := by
  have h (p' q : ι) : s.comp p (s.ins p' (f q)) = if p = p' then f q else 0 := s.comp_ins p p' _
  simp only [map_sum, map_smul, h]
  rw [Finset.sum_eq_single p]
  · simp only [ite_eq_left]
  · intro p' _ hp'
    simp only [ite_eq_right (Ne.symm hp'), smul_zero, Finset.sum_const_zero]
  · exact fun hp => absurd (Finset.mem_univ p) hp

theorem slotSum_mem (U : ι → ι → ℂ) (D : ι → N.V →L[ℂ] W.V)
    (h : ∀ p q, (s.ins p).comp (D q) ∈ N.mixedCompactOperators Z) :
    slotSum s U D ∈ N.mixedCompactOperators Z :=
  Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (h p q)

theorem odd_slot_identity {V : Type*} [AddCommGroup V] [Module ℂ V]
    (lhs P Q A0 A1 B2 B3 : V) (sa sr ta tb : ℂ) (hs : sa * sa = 1) (h : lhs = P + tb • Q) :
    lhs - (sr • A0 + ta • (sr • A1) + sa • (sa • B2) + (sa * tb) • (sa • B3)) =
      (P - B2) + tb • (Q - B3) - sr • (A0 + ta • A1) := by
  have e2 : sa • (sa • B2) = B2 := by rw [smul_smul, hs, one_smul]
  have e3 : (sa * tb) • (sa • B3) = tb • B3 := by rw [smul_smul, mul_right_comm, hs, one_mul]
  rw [h, e2, e3]
  module

end Generic

variable {G : Type v} [Group G] [TopologicalSpace G] {A B : Obj.{u} ℂ G}
  (x : OddCycle (Obj.unit (G := G) : Obj.{u} ℂ G) A) (y : OddCycle A B)
  (κ : x.target.module.hilbert.V ≃L[ℂ] A.alg.carrier)

local instance oddCoefficientABase : Fact (IsCStar ℂ A.alg.carrier) := ⟨A.admissible.2.1⟩
local instance oddCoefficientBBase : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local notation "E" => y.target
local notation "π" => y.representation
local notation "M" => y.target.module.hilbert
local notation "Mx" => x.target.module.hilbert
local notation "W" => squareModule y.target
local notation "Z" => cliffordModule y.target
local notation "Vx" => C₀(openCube 1, (sumModule x.target.module.hilbert x.target.module.hilbert).V)
local notation "Vy" => C₀(openCube 1, C₀(openCube 1,
  (sumModule y.target.module.hilbert y.target.module.hilbert).V))
local notation "Uc" => oddUnitary

def oddUnitary (p q : CliffordIndex) : ℂ := cliffordBasis p q

def oddSource (k : Fin 4) (q q' : CliffordIndex) : ℂ := cliffordSource k q q'

def oddGamma (k : Fin 4) (p q : CliffordIndex) : ℂ := cliffordGamma k p q

theorem oddGamma_unitary (k : Fin 4) (p q : CliffordIndex) :
    ∑ r, oddGamma k p r * oddUnitary r q = ∑ r, oddUnitary p r * oddSource k r q :=
  congrFun (congrFun (cliffordGamma_mul_basis k) p) q

theorem sum_exchange {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (g S : Fin 4 → ι → ι → ℂ) (R : ι → ι → ℂ)
    (h : ∀ k p q, ∑ t, g k p t * R t q = ∑ t, R p t * S k t q) (T : Fin 4 → V →ₗ[ℂ] V)
    (m : ι → V) (p : ι) :
    ∑ k, T k (∑ q, g k p q • ∑ q', R q q' • m q') =
      ∑ q, R p q • ∑ k, ∑ q', S k q q' • T k (m q') := by
  have hk (k : Fin 4) : T k (∑ q, g k p q • ∑ q', R q q' • m q') =
      ∑ q, R p q • ∑ q', S k q q' • T k (m q') := by
    have e1 : (∑ q, g k p q • ∑ q', R q q' • m q') = ∑ q', (∑ q, g k p q * R q q') • m q' := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    have e2 : (∑ q, R p q • ∑ q', S k q q' • T k (m q')) =
        ∑ q', (∑ q, R p q * S k q q') • T k (m q') := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [e1, e2, map_sum]
    simp only [map_smul, h]
  simp only [hk]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun q _ => (Finset.smul_sum).symm

def cliffordSign : Fin 2 → ℂ := ![1, -1]

def cliffordPhase : Fin 2 → ℂ := ![Complex.I, -Complex.I]

theorem sumProjection_sumInjection {C : Type*} [NonUnitalCStarAlgebra C] [Fact (IsCStar ℂ C)]
    (N : HilbertModule ℂ C) (i j : Fin 2) (m : N.V) :
    sumProjection N i (sumInjection N j m) = if i = j then m else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem sum_inner_projections {C : Type*} [NonUnitalCStarAlgebra C] [Fact (IsCStar ℂ C)]
    (N : HilbertModule ℂ C) (v w : (sumModule N N).V) :
    (sumModule N N).inner v w = ∑ i : Fin 2, N.inner (sumProjection N i v) (sumProjection N i w) := by
  rw [Fin.sum_univ_two]
  rfl

theorem unitary_inner {C : Type*} [NonUnitalCStarAlgebra C] (N : HilbertModule ℂ C)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (m m' : ι → N.V) :
    ∑ p, N.inner (∑ q, U p q • m q) (∑ q, U p q • m' q) = ∑ q, N.inner (m q) (m' q) := by
  have hr (v : N.V) (f : ι → N.V) : N.inner v (∑ q, f q) = ∑ q, N.inner v (f q) :=
    map_sum (N.innerLinear v) f Finset.univ
  have hl (f : ι → N.V) (w : N.V) : N.inner (∑ q, f q) w = ∑ q, N.inner (f q) w := by
    rw [← N.inner_star, hr, star_sum]
    exact Finset.sum_congr rfl fun q _ => N.inner_star _ _
  have h (p : ι) : N.inner (∑ q, U p q • m q) (∑ q, U p q • m' q) =
      ∑ q, ∑ q', (star (U p q) * U p q') • N.inner (m q) (m' q') := by
    rw [hl]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hr]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [N.inner_smul_left, N.inner_smul, smul_smul]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  have e (q' : ι) : ∑ p, (star (U p q) * U p q') • N.inner (m q) (m' q') =
      (1 : Matrix ι ι ℂ) q q' • N.inner (m q) (m' q') := by
    rw [← Finset.sum_smul, ← hU]
    rfl
  simp only [e]
  rw [Finset.sum_eq_single q]
  · rw [one_apply_eq, one_smul]
  · intro q' _ hq'
    rw [one_apply_ne (Ne.symm hq'), zero_smul]
  · exact fun hq => absurd (Finset.mem_univ q) hq

def phiField (f : C₀(openCube 1, A.alg.carrier)) : SquareField E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => BoundedContinuousFunction.const (openCube 1) (π (f s)))
    (by
      have h : Continuous fun T : (M).adjointable => BoundedContinuousFunction.const (openCube 1) T :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun a b =>
          (BoundedContinuousFunction.dist_le (mul_nonneg zero_le_one dist_nonneg)).mpr fun _ => by
            simp).continuous
      have hπ : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun b =>
        (NonUnitalStarAlgHom.norm_apply_le π b).trans_eq (one_mul _).symm
      exact h.comp (hπ.comp f.continuous))
    ‖f‖ fun s => (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun _ =>
      (NonUnitalStarAlgHom.norm_apply_le π (f s)).trans (f.toBCF.norm_coe_le_norm s)

def oddPhi (f : C₀(openCube 1, A.alg.carrier)) : (W).adjointable := biHom E (phiField y f)

theorem squareValue_biHom (V : SquareField E) (w : (W).V) (s r : openCube 1) :
    squareValue E ((biHom E V).val w) s r = (V s r).val (squareValue E w s r) := rfl

theorem squareValue_oddPhi (f : C₀(openCube 1, A.alg.carrier)) (w : (W).V) (s r : openCube 1) :
    squareValue E ((oddPhi y f).val w) s r = (π (f s)).val (squareValue E w s r) := rfl

theorem squareValue_add (v w : (W).V) (s r : openCube 1) :
    squareValue E (v + w) s r = squareValue E v s r + squareValue E w s r := rfl

theorem squareValue_sub (v w : (W).V) (s r : openCube 1) :
    squareValue E (v - w) s r = squareValue E v s r - squareValue E w s r := rfl

theorem squareValue_smul (c : ℂ) (w : (W).V) (s r : openCube 1) :
    squareValue E (c • w) s r = c • squareValue E w s r := rfl

theorem squareValue_sum {ι : Type*} (t : Finset ι) (w : ι → (W).V) (s r : openCube 1) :
    squareValue E (∑ i ∈ t, w i) s r = ∑ i ∈ t, squareValue E (w i) s r := by
  let ev : (W).V →+ (M).V :=
    { toFun := fun w => squareValue E w s r
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev w t

def oddPhiCLM : C₀(openCube 1, A.alg.carrier) →L[ℂ] ((W).V →L[ℂ] (W).V) :=
  LinearMap.mkContinuous
    { toFun := fun f => (oddPhi y f).val
      map_add' := fun f g => ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
        change (π (f s + g s)).val (squareValue E w s r) =
          (π (f s)).val (squareValue E w s r) + (π (g s)).val (squareValue E w s r)
        rw [map_add π]
        rfl
      map_smul' := fun c f => ContinuousLinearMap.ext fun w => squareValue_ext E fun s r => by
        change (π (c • f s)).val (squareValue E w s r) = c • (π (f s)).val (squareValue E w s r)
        rw [map_smul π]
        rfl } 1 fun f => by
    rw [one_mul]
    refine opNorm_le_bound _ (norm_nonneg f) fun w => ?_
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun s => ?_
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun r => ?_
    change ‖(π (f s)).val (squareValue E w s r)‖ ≤ ‖f‖ * ‖w‖
    refine ((π (f s)).val.le_opNorm _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
    · exact (NonUnitalStarAlgHom.norm_apply_le π (f s)).trans (f.toBCF.norm_coe_le_norm s)
    · let w1 : C₀(openCube 1, C₀(openCube 1, (M).V)) := w
      exact ((w1 s).toBCF.norm_coe_le_norm r).trans (w1.toBCF.norm_coe_le_norm s)

theorem oddPhiCLM_apply (f : C₀(openCube 1, A.alg.carrier)) (w : (W).V) :
    oddPhiCLM y f w = (oddPhi y f).val w := rfl

def kappaPr (a : Fin 2) : Vx →L[ℂ] C₀(openCube 1, A.alg.carrier) :=
  (constField (Y := openCube 1) (κ : (Mx).V →L[ℂ] A.alg.carrier)).comp
    (constField (Y := openCube 1) (sumProjection Mx a))

theorem kappaPr_apply (a : Fin 2) (e : Vx) (s : openCube 1) :
    kappaPr x κ a e s = κ (sumProjection Mx a (e s)) := rfl

def targetPr (b : Fin 2) : Vy →L[ℂ] (W).V :=
  constField (Y := openCube 1) (constField (Y := openCube 1) (sumProjection M b))

def targetIns (b : Fin 2) : (W).V →L[ℂ] Vy :=
  constField (Y := openCube 1) (constField (Y := openCube 1) (sumInjection M b))

theorem squareValue_targetPr (b : Fin 2) (η : Vy) (s r : openCube 1) :
    squareValue E (targetPr y b η) s r = sumProjection M b (η s r) := rfl

theorem targetPr_targetIns (b b' : Fin 2) (w : (W).V) :
    targetPr y b (targetIns y b' w) = if b = b' then w else 0 := by
  refine squareValue_ext E fun s r => ?_
  change sumProjection M b (sumInjection M b' (squareValue E w s r)) = _
  rw [sumProjection_sumInjection]
  split <;> rfl

end Bost.Asymptotic
