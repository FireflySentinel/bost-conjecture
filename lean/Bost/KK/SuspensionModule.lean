module

public import Bost.KK.SuspensionAlgebra
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Analytic.HilbertModuleMixedCompact
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.KK.Suspension

open Bost.Analytic Statement

section ToBCF

variable {𝕜 Y X : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace Y] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

def toBCFCLM : C₀(Y, X) →L[𝕜] (Y →ᵇ X) := by
  let F : C₀(Y, X) →ₗ[𝕜] (Y →ᵇ X) :=
    { toFun := ZeroAtInftyContinuousMap.toBCF
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact LinearMap.mkContinuous (E := C₀(Y, X)) (F := Y →ᵇ X) F 1 fun f => by
    rw [one_mul]
    exact ZeroAtInftyContinuousMap.norm_toBCF_eq_norm.le

@[simp] theorem toBCFCLM_apply (f : C₀(Y, X)) (t : Y) : toBCFCLM (𝕜 := 𝕜) f t = f t := rfl

end ToBCF

section Closure

variable {𝕜 : Type} [RCLike 𝕜] {Y V : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y]
  [T2Space Y] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

theorem mem_closure_span_weighted (R : Submodule 𝕜 V) (v : C₀(Y, V))
    (hv : ∀ t, v t ∈ R.topologicalClosure) :
    v ∈ closure (Submodule.span 𝕜 {p : C₀(Y, V) | ∃ w ∈ R, ∃ g h : C₀(Y, 𝕜),
      weighted (g * star h) w = p} : Set C₀(Y, V)) := by
  let K := R.topologicalClosure
  let ι : C₀(Y, K) →L[𝕜] C₀(Y, V) := constField K.subtypeL
  let D : Set K := {k | k.val ∈ R}
  have hD : Dense D := fun k => Metric.mem_closure_iff.mpr fun ε hε => by
    obtain ⟨y, hy, hky⟩ := Metric.mem_closure_iff.mp k.property ε hε
    exact ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hy, hky⟩
  let v' : C₀(Y, K) := ofBound (fun t => ⟨v t, hv t⟩) (v.continuous.subtype_mk _) v 1 fun t => by
    rw [one_mul]
    exact le_rfl
  have hv' : ι v' = v := ZeroAtInftyContinuousMap.ext fun _ => rfl
  have hle : Submodule.span 𝕜 {p : C₀(Y, K) | ∃ w ∈ D, ∃ g h : C₀(Y, 𝕜), weighted (g * star h) w = p}
      ≤ (Submodule.span 𝕜 {p : C₀(Y, V) | ∃ w ∈ R, ∃ g h : C₀(Y, 𝕜),
        weighted (g * star h) w = p}).comap ι.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, g, h, rfl⟩
    exact Submodule.mem_comap.mpr
      (Submodule.subset_span ⟨w.val, hw, g, h, ZeroAtInftyContinuousMap.ext fun _ => rfl⟩)
  rw [← hv']
  exact map_mem_closure ι.continuous (dense_weighted hD v') fun p hp => hle hp

end Closure

section Module

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  (hB : IsCStar 𝕜 B) (M : HilbertModule 𝕜 B) (Y : Type*) [TopologicalSpace Y] [T2Space Y]

def inner0 (v w : C₀(Y, M.V)) : C₀(Y, B) :=
  ofBound (fun t => M.inner (v t) (w t)) (M.continuous_pairing.comp (v.continuous.prodMk w.continuous))
    w ‖v‖ fun t => (M.inner_bound _ _).trans (mul_le_mul_of_nonneg_right (norm_apply_le v t) (norm_nonneg _))

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
@[simp] theorem inner0_apply (v w : C₀(Y, M.V)) (t : Y) : inner0 M Y v w t = M.inner (v t) (w t) := rfl

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
theorem inner0_norm_le (v w : C₀(Y, M.V)) : ‖inner0 M Y v w‖ ≤ ‖v‖ * ‖w‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg v) (norm_nonneg w))).mpr fun t =>
    (M.inner_bound (v t) (w t)).trans
      (mul_le_mul (norm_apply_le v t) (norm_apply_le w t) (norm_nonneg _) (norm_nonneg v))

omit [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
theorem inner0_norm_self (v : C₀(Y, M.V)) : ‖inner0 M Y v v‖ = ‖v‖ ^ 2 := by
  refine le_antisymm ((inner0_norm_le M Y v v).trans_eq (pow_two _).symm) ?_
  have h : ‖v‖ ≤ Real.sqrt ‖inner0 M Y v v‖ :=
    (BoundedContinuousFunction.norm_le (Real.sqrt_nonneg _)).mpr fun t => by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (norm_nonneg _)]
      change ‖v t‖ ^ 2 ≤ _
      rw [← M.inner_norm]
      exact norm_apply_le (inner0 M Y v v) t
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq (Real.sq_sqrt (norm_nonneg _))

def rightCLM : C₀(Y, B) →L[𝕜] (C₀(Y, M.V) →L[𝕜] C₀(Y, M.V)) :=
  fieldCLM.comp (toBCFCLM.comp (constField M.right))

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
@[simp] theorem rightCLM_apply (b : C₀(Y, B)) (v : C₀(Y, M.V)) (t : Y) :
    rightCLM M Y b v t = M.right (b t) (v t) := rfl

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
theorem rightCLM_norm_le (b : C₀(Y, B)) (v : C₀(Y, M.V)) : ‖rightCLM M Y b v‖ ≤ ‖b‖ * ‖v‖ :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg b) (norm_nonneg v))).mpr fun t =>
    (M.right_bound _ _).trans (mul_le_mul (norm_apply_le b t) (norm_apply_le v t) (norm_nonneg _)
      (norm_nonneg b))

abbrev c0Module : HilbertModule 𝕜 C₀(Y, B) where
  V := C₀(Y, M.V)
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := rightCLM M Y
  right_mul b c x := ZeroAtInftyContinuousMap.ext fun t => M.right_mul (b t) (c t) (x t)
  right_bound := rightCLM_norm_le M Y
  inner := inner0 M Y
  inner_add x y z := ZeroAtInftyContinuousMap.ext fun t => M.inner_add (x t) (y t) (z t)
  inner_smul r x y := ZeroAtInftyContinuousMap.ext fun t => M.inner_smul r (x t) (y t)
  inner_right x y b := ZeroAtInftyContinuousMap.ext fun t => M.inner_right (x t) (y t) (b t)
  inner_star x y := ZeroAtInftyContinuousMap.ext fun t => M.inner_star (x t) (y t)
  inner_positive x := isPos_of_forall hB _ fun t => M.inner_positive (x t)
  inner_norm := inner0_norm_self M Y
  inner_bound := inner0_norm_le M Y

abbrev adjointableStarRing {B' : Type*} [NonUnitalNormedRing B'] [StarRing B'] [CStarRing B']
    [NormedSpace 𝕜 B'] [StarModule 𝕜 B'] (N : HilbertModule 𝕜 B') : StarRing N.adjointable :=
  inferInstance

abbrev adjointableCStarRing {B' : Type*} [NonUnitalNormedRing B'] [StarRing B'] [CStarRing B']
    [NormedSpace 𝕜 B'] [StarModule 𝕜 B'] (N : HilbertModule 𝕜 B') : CStarRing N.adjointable :=
  inferInstance

instance c0Module_starRing : StarRing (c0Module hB M Y).adjointable :=
  adjointableStarRing (c0Module hB M Y)

instance c0Module_cstarRing : CStarRing (c0Module hB M Y).adjointable :=
  adjointableCStarRing (c0Module hB M Y)

local instance c0Module_star : Star (c0Module hB M Y).adjointable :=
  (c0Module_starRing hB M Y).toStarMul.toInvolutiveStar.toStar

variable {M Y}

theorem isAdjoint_field {T S : Y →ᵇ (M.V →L[𝕜] M.V)} (h : ∀ t, M.IsAdjoint (T t) (S t)) :
    (c0Module hB M Y).IsAdjoint (field T) (field S) :=
  fun x y => ZeroAtInftyContinuousMap.ext fun t => h t (x t) (y t)

def constAdjointable (T : M.adjointable) : (c0Module hB M Y).adjointable :=
  ⟨constField T.val, constField (star T).val, isAdjoint_field hB fun _ => M.isAdjoint_star T⟩

variable (M Y) in
def constHom : M.adjointable →⋆ₐ[𝕜] (c0Module hB M Y).adjointable where
  toFun := constAdjointable hB
  map_zero' := Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_add' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_mul' _ _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)
  map_star' T := Subtype.ext (((c0Module hB M Y).isAdjoint_star (constAdjointable hB T)).unique
    (isAdjoint_field hB (T := BoundedContinuousFunction.const Y T.val)
      (S := BoundedContinuousFunction.const Y (star T).val) fun _ => M.isAdjoint_star T)).symm
  commutes' _ := Subtype.ext (ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl)

@[simp] theorem constHom_apply (T : M.adjointable) (v : C₀(Y, M.V)) (t : Y) :
    (constHom hB M Y T).val v t = T.val (v t) := rfl

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem compact_eq_mixed (N : HilbertModule 𝕜 B) : N.compactOperators = N.mixedCompactOperators N := by
  have h : (fun p : N.V × N.V => N.rankOne p.1 p.2) = fun p => N.mixedRankOne N p.1 p.2 :=
    funext fun _ => ContinuousLinearMap.ext fun _ => rfl
  simp only [HilbertModule.compactOperators, HilbertModule.mixedCompactOperators, h]

variable [LocallyCompactSpace Y]

theorem field_mem_mixedCompact (N : HilbertModule 𝕜 B) (T : C₀(Y, M.V →L[𝕜] N.V))
    (hT : ∀ t, T t ∈ M.mixedCompactOperators N) :
    field (toBCFCLM (𝕜 := 𝕜) T) ∈ (c0Module hB M Y).mixedCompactOperators (c0Module hB N Y) := by
  let R := Submodule.span 𝕜 (range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2)
  let L : C₀(Y, M.V →L[𝕜] N.V) →L[𝕜] (C₀(Y, M.V) →L[𝕜] C₀(Y, N.V)) := fieldCLM.comp toBCFCLM
  have hR (g h : C₀(Y, 𝕜)) : ∀ Q ∈ R, L (weighted (g * star h) Q) ∈
      (c0Module hB M Y).mixedCompactOperators (c0Module hB N Y) := by
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem Q hQ =>
      obtain ⟨⟨x, y⟩, rfl⟩ := hQ
      have he : L (weighted (g * star h) (M.mixedRankOne N x y)) =
          (c0Module hB M Y).mixedRankOne (c0Module hB N Y) (weighted g x) (weighted h y) :=
        ContinuousLinearMap.ext fun v => ZeroAtInftyContinuousMap.ext fun t => by
          change (g t * star (h t)) • N.right (M.inner y (v t)) x =
            N.right (M.inner (h t • y) (v t)) (g t • x)
          rw [M.inner_smul_left, map_smul N.right (star (h t)) (M.inner y (v t)),
            smul_apply, map_smul (N.right (M.inner y (v t))) (g t) x, smul_smul,
            mul_comm]
      rw [he]
      exact (c0Module hB M Y).mixedRankOne_mem_compact (c0Module hB N Y) _ _
    | zero =>
      have he : weighted (g * star h) (0 : M.V →L[𝕜] N.V) = 0 :=
        ZeroAtInftyContinuousMap.ext fun _ => smul_zero _
      rw [he, map_zero]
      exact Submodule.zero_mem _
    | add Q Q' _ _ hQ hQ' =>
      have he : weighted (g * star h) (Q + Q') = weighted (g * star h) Q + weighted (g * star h) Q' :=
        ZeroAtInftyContinuousMap.ext fun _ => smul_add _ _ _
      rw [he, map_add]
      exact Submodule.add_mem _ hQ hQ'
    | smul r Q _ hQ =>
      have he : weighted (g * star h) (r • Q) = r • weighted (g * star h) Q :=
        ZeroAtInftyContinuousMap.ext fun _ => smul_comm _ _ _
      rw [he, map_smul]
      exact Submodule.smul_mem _ r hQ
  have hle : Submodule.span 𝕜 {p : C₀(Y, M.V →L[𝕜] N.V) | ∃ w ∈ R, ∃ g h : C₀(Y, 𝕜),
      weighted (g * star h) w = p} ≤
      ((c0Module hB M Y).mixedCompactOperators (c0Module hB N Y)).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, g, h, rfl⟩
    exact hR g h w hw
  have hS : IsClosed ((((c0Module hB M Y).mixedCompactOperators (c0Module hB N Y)).comap
      L.toLinearMap : Submodule 𝕜 C₀(Y, M.V →L[𝕜] N.V)) : Set C₀(Y, M.V →L[𝕜] N.V)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  exact closure_minimal (fun p hp => hle hp) hS (mem_closure_span_weighted R T hT)

theorem field_mem_compact (T : C₀(Y, M.V →L[𝕜] M.V)) (hT : ∀ t, T t ∈ M.compactOperators) :
    field (toBCFCLM (𝕜 := 𝕜) T) ∈ (c0Module hB M Y).compactOperators := by
  rw [compact_eq_mixed]
  exact field_mem_mixedCompact hB M T fun t => by rw [← compact_eq_mixed]; exact hT t

theorem countablyGenerated [SecondCountableTopology Y] (hM : M.CountablyGenerated) :
    (c0Module hB M Y).CountablyGenerated := by
  obtain ⟨x, hx⟩ := hM
  obtain ⟨φ, hφ⟩ := TopologicalSpace.exists_dense_seq C₀(Y, 𝕜)
  let X : ℕ → C₀(Y, M.V) := fun n => weighted (φ (Nat.unpair n).2) (x (Nat.unpair n).1)
  refine ⟨X, ?_⟩
  let T := Submodule.span 𝕜 {z : C₀(Y, M.V) | ∃ n b, (c0Module hB M Y).right b (X n) = z}
  let K := Submodule.span 𝕜 {z : M.V | ∃ n b, M.right b (x n) = z}
  have hgen (g h : C₀(Y, 𝕜)) : ∀ v ∈ K, weighted (g * star h) v ∈ T.topologicalClosure := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨n, b, rfl⟩ := hv
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
      intro ε hε
      have hC : 0 < (‖g‖ + 1) * (‖M.right b (x n)‖ + 1) := by positivity
      obtain ⟨k, hk⟩ := hφ.exists_dist_lt (star h) (div_pos hε hC)
      let gb : C₀(Y, B) := weighted g b
      refine ⟨(c0Module hB M Y).right gb (X (Nat.pair n k)), Submodule.subset_span ⟨_, gb, rfl⟩, ?_⟩
      have hle : dist (weighted (g * star h) (M.right b (x n)))
          ((c0Module hB M Y).right gb (X (Nat.pair n k))) ≤
          ‖g‖ * dist (star h) (φ k) * ‖M.right b (x n)‖ := by
        refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t => ?_
        change dist ((g t * star (h t)) • M.right b (x n))
          (M.right (g t • b) (φ (Nat.unpair (Nat.pair n k)).2 t • x (Nat.unpair (Nat.pair n k)).1)) ≤ _
        simp only [Nat.unpair_pair]
        have e : M.right (g t • b) (φ k t • x n) = (g t * φ k t) • M.right b (x n) := by
          rw [map_smul M.right (g t) b, smul_apply, map_smul, smul_smul]
        have h₁ : ‖star (h t) - φ k t‖ ≤ dist (star h) (φ k) := by
          rw [dist_eq_norm]
          exact norm_apply_le (star h - φ k) t
        rw [e, dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, norm_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (norm_apply_le g t) h₁ (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      calc _ ≤ ‖g‖ * dist (star h) (φ k) * ‖M.right b (x n)‖ := hle
        _ ≤ (‖g‖ + 1) * dist (star h) (φ k) * (‖M.right b (x n)‖ + 1) := by
          gcongr <;> linarith
        _ < (‖g‖ + 1) * (ε / ((‖g‖ + 1) * (‖M.right b (x n)‖ + 1))) * (‖M.right b (x n)‖ + 1) := by
          gcongr
        _ = ε := by
          rw [show (‖g‖ + 1) * (ε / ((‖g‖ + 1) * (‖M.right b (x n)‖ + 1))) * (‖M.right b (x n)‖ + 1) =
            ε / ((‖g‖ + 1) * (‖M.right b (x n)‖ + 1)) * ((‖g‖ + 1) * (‖M.right b (x n)‖ + 1)) by ring]
          exact div_mul_cancel₀ ε hC.ne'
    | zero =>
      have he : weighted (g * star h) (0 : M.V) = 0 := ZeroAtInftyContinuousMap.ext fun _ => smul_zero _
      rw [he]
      exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      have he : weighted (g * star h) (v + w) = weighted (g * star h) v + weighted (g * star h) w :=
        ZeroAtInftyContinuousMap.ext fun _ => smul_add _ _ _
      rw [he]
      exact Submodule.add_mem _ hv hw
    | smul r v _ hv =>
      have he : weighted (g * star h) (r • v) = r • weighted (g * star h) v :=
        ZeroAtInftyContinuousMap.ext fun _ => smul_comm _ _ _
      rw [he]
      exact Submodule.smul_mem _ r hv
  have hspan : Submodule.span 𝕜 {p : C₀(Y, M.V) | ∃ v ∈ (K : Set M.V), ∃ g h : C₀(Y, 𝕜),
      weighted (g * star h) v = p} ≤ T.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, g, h, rfl⟩
    exact hgen g h v hv
  have hF := dense_weighted (𝕜 := 𝕜) (Y := Y) hx
  refine dense_closure.mp (Dense.mono ?_ hF)
  intro z hz
  have := hspan hz
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this

end Module

section Equivariant

variable {𝕜 : Type} [RCLike 𝕜] {G B : Type*} [Group G] [NonUnitalNormedRing B] [StarRing B]
  [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] (hB : IsCStar 𝕜 B)
  {β : IsometricAction 𝕜 G B} (E : EquivariantHilbertModule β) (Y : Type*) [TopologicalSpace Y] [T2Space Y]
  (β' : IsometricAction 𝕜 G C₀(Y, B)) (hβ : ∀ g b t, β' g b t = β g (b t))

def actEquiv (g : G) : C₀(Y, E.hilbert.V) ≃ₗᵢ[𝕜] C₀(Y, E.hilbert.V) where
  toFun := constField (E.act g).toLinearIsometry.toContinuousLinearMap
  invFun := constField (E.act g⁻¹).toLinearIsometry.toContinuousLinearMap
  left_inv v := ZeroAtInftyContinuousMap.ext fun t => by
    change E.act g⁻¹ (E.act g (v t)) = v t
    rw [← E.act_mul, inv_mul_cancel, E.act_one]
  right_inv v := ZeroAtInftyContinuousMap.ext fun t => E.act_inv g (v t)
  map_add' v w := ZeroAtInftyContinuousMap.ext fun t => map_add (E.act g) (v t) (w t)
  map_smul' r v := ZeroAtInftyContinuousMap.ext fun t => map_smul (E.act g) r (v t)
  norm_map' v := by
    apply le_antisymm
    · exact (BoundedContinuousFunction.norm_le (norm_nonneg v)).mpr fun t =>
        ((E.act g).norm_map (v t)).trans_le (norm_apply_le v t)
    · refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun t => ?_
      change ‖v t‖ ≤ _
      rw [← (E.act g).norm_map (v t)]
      exact norm_apply_le (constField (E.act g).toLinearIsometry.toContinuousLinearMap v) t

omit [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [T2Space Y] in
@[simp] theorem actEquiv_apply (g : G) (v : C₀(Y, E.hilbert.V)) (t : Y) :
    actEquiv E Y g v t = E.act g (v t) := rfl

abbrev c0Equivariant : EquivariantHilbertModule β' where
  hilbert := c0Module hB E.hilbert Y
  act := actEquiv E Y
  act_one v := ZeroAtInftyContinuousMap.ext fun t => E.act_one (v t)
  act_mul g h v := ZeroAtInftyContinuousMap.ext fun t => E.act_mul g h (v t)
  act_right g v b := ZeroAtInftyContinuousMap.ext fun t => by
    change E.act g (E.hilbert.right (b t) (v t)) = E.hilbert.right (β' g b t) (E.act g (v t))
    rw [hβ, E.act_right]
  act_inner g v w := ZeroAtInftyContinuousMap.ext fun t => by
    change E.hilbert.inner (E.act g (v t)) (E.act g (w t)) = β' g (inner0 E.hilbert Y v w) t
    rw [hβ, E.act_inner]
    rfl

theorem c0Equivariant_translateMap_apply (g : G) (T : C₀(Y, E.hilbert.V) →L[𝕜] C₀(Y, E.hilbert.V))
    (v : C₀(Y, E.hilbert.V)) (t : Y) :
    (c0Equivariant hB E Y β' hβ).translateMap g T v t = E.act g (T (actEquiv E Y g⁻¹ v) t) := rfl

theorem c0Equivariant_translate_const (g : G) (T : E.hilbert.V →L[𝕜] E.hilbert.V) :
    (c0Equivariant hB E Y β' hβ).translateMap g (constField T) = constField (E.translateMap g T) :=
  ContinuousLinearMap.ext fun _ => ZeroAtInftyContinuousMap.ext fun _ => rfl

variable [TopologicalSpace G]

theorem c0Equivariant_stronglyContinuous [E.StronglyContinuous] :
    (c0Equivariant hB E Y β' hβ).StronglyContinuous where
  continuous_orbit v := continuous_of_lipschitz_family (fun g x => E.act g x) 1 zero_le_one
    (fun g x y => by rw [one_mul, ← map_sub, (E.act g).norm_map])
    (fun x => EquivariantHilbertModule.StronglyContinuous.continuous_orbit x) v _ fun _ _ => rfl

end Equivariant

end Bost.KK.Suspension
