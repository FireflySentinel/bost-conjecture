module

public import Bost.KK.Relations
public import Bost.KK.Group.CycleEquiv
public import Bost.Analytic.KasparovOperatorHomotopy
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Operator.Extend

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Uniqueness

open Bost.Analytic

section Span

variable {𝕜 : Type} [RCLike 𝕜] {B P : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] (M N : HilbertModule 𝕜 B) (u : P → M.V) (v : P → N.V)
  (hu : Dense (Submodule.span 𝕜 (Set.range u) : Set M.V))
  (hv : Dense (Submodule.span 𝕜 (Set.range v) : Set N.V))
  (h : ∀ i j, N.inner (v i) (v j) = M.inner (u i) (u j))

omit [StarModule 𝕜 B] in
include hu in
theorem denseRange_combination : DenseRange (Finsupp.linearCombination 𝕜 u) := by
  have he : Set.range (Finsupp.linearCombination 𝕜 u) = (Submodule.span 𝕜 (Set.range u) : Set M.V) :=
    congrArg (fun Q : Submodule 𝕜 M.V => (Q : Set M.V)) (Finsupp.range_linearCombination 𝕜 (v := u))
  change Dense (Set.range (Finsupp.linearCombination 𝕜 u))
  rw [he]
  exact hu

include h in
theorem combination_inner (a b : P →₀ 𝕜) :
    N.inner (Finsupp.linearCombination 𝕜 v a) (Finsupp.linearCombination 𝕜 v b) =
      M.inner (Finsupp.linearCombination 𝕜 u a) (Finsupp.linearCombination 𝕜 u b) := by
  have h₀ (i : P) : N.inner (v i) (Finsupp.linearCombination 𝕜 v b) =
      M.inner (u i) (Finsupp.linearCombination 𝕜 u b) := by
    induction b using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, N.inner_zero_right, M.inner_zero_right]
    | add b d hb hd => rw [map_add, map_add, N.inner_add, M.inner_add, hb, hd]
    | single j r =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, N.inner_smul,
        M.inner_smul, h i j]
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, N.inner_zero_left, M.inner_zero_left]
  | add a d ha hd => rw [map_add, map_add, N.inner_add_left, M.inner_add_left, ha, hd]
  | single i r =>
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, N.inner_smul_left,
      M.inner_smul_left, h₀]

include h in
theorem norm_combination_eq (a : P →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 v a‖ = ‖Finsupp.linearCombination 𝕜 u a‖ := by
  have hn : ‖Finsupp.linearCombination 𝕜 v a‖ ^ 2 = ‖Finsupp.linearCombination 𝕜 u a‖ ^ 2 := by
    rw [← N.inner_norm, ← M.inner_norm, combination_inner M N u v h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

def spanMap : M.V →L[𝕜] N.V :=
  LinearMap.extendOfNorm (Finsupp.linearCombination 𝕜 v) (Finsupp.linearCombination 𝕜 u)

include hu h in
theorem spanMap_apply (a : P →₀ 𝕜) :
    spanMap M N u v (Finsupp.linearCombination 𝕜 u a) = Finsupp.linearCombination 𝕜 v a :=
  LinearMap.extendOfNorm_eq (denseRange_combination M u hu)
    ⟨1, fun x => by rw [one_mul, norm_combination_eq M N u v h]⟩ a

def spanEquiv : M.V ≃ₗᵢ[𝕜] N.V := by
  let F := spanMap M N u v
  let L : M.V →ₗᵢ[𝕜] N.V :=
    { toLinearMap := F.toLinearMap
      norm_map' := isClosed_property (denseRange_combination M u hu)
        (isClosed_eq F.continuous.norm continuous_norm) fun a => by
          change ‖F (Finsupp.linearCombination 𝕜 u a)‖ = ‖Finsupp.linearCombination 𝕜 u a‖
          rw [spanMap_apply M N u v hu h, norm_combination_eq M N u v h] }
  have hL : DenseRange L := (denseRange_combination N v hv).mono fun y hy => by
    obtain ⟨a, rfl⟩ := hy
    exact ⟨Finsupp.linearCombination 𝕜 u a, spanMap_apply M N u v hu h a⟩
  refine LinearIsometryEquiv.ofSurjective L (fun y => ?_)
  have hy := hL y
  rw [L.isometry.isClosedEmbedding.isClosed_range.closure_eq] at hy
  exact hy

theorem spanEquiv_combination (a : P →₀ 𝕜) :
    spanEquiv M N u v hu hv h (Finsupp.linearCombination 𝕜 u a) = Finsupp.linearCombination 𝕜 v a :=
  spanMap_apply M N u v hu h a

theorem spanEquiv_apply (p : P) : spanEquiv M N u v hu hv h (u p) = v p := by
  simpa only [Finsupp.linearCombination_single, one_smul] using
    spanEquiv_combination M N u v hu hv h (Finsupp.single p (1 : 𝕜))

theorem spanEquiv_inner (x y : M.V) :
    N.inner (spanEquiv M N u v hu hv h x) (spanEquiv M N u v hu hv h y) = M.inner x y := by
  let e := spanEquiv M N u v hu hv h
  have hL : Continuous fun z : M.V × M.V => N.inner (e z.1) (e z.2) :=
    N.continuous_pairing.comp ((e.continuous.comp continuous_fst).prodMk
      (e.continuous.comp continuous_snd))
  exact (denseRange_combination M u hu).induction_on₂ (isClosed_eq hL M.continuous_pairing)
    (fun a b => by
      change N.inner (e (Finsupp.linearCombination 𝕜 u a)) (e (Finsupp.linearCombination 𝕜 u b)) = _
      rw [spanEquiv_combination, spanEquiv_combination]
      exact combination_inner M N u v h a b) x y

end Span

section Conj

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] {M N : HilbertModule 𝕜 B} (U : M.V ≃ₗᵢ[𝕜] N.V)
  (hI : ∀ x y, N.inner (U x) (U y) = M.inner x y)

omit [StarModule 𝕜 B] in
include hI in
theorem inner_symm_left (x : N.V) (y : M.V) : M.inner (U.symm x) y = N.inner x (U y) := by
  rw [← hI, U.apply_symm_apply]

omit [StarModule 𝕜 B] in
include hI in
theorem inner_symm_right (x : M.V) (y : N.V) : M.inner x (U.symm y) = N.inner (U x) y := by
  rw [← hI, U.apply_symm_apply]

omit [StarModule 𝕜 B] in
include hI in
theorem right_of_inner (x : M.V) (b : B) : U (M.right b x) = N.right b (U x) := by
  apply N.eq_of_inner_eq
  intro y
  obtain ⟨w, rfl⟩ := U.surjective y
  rw [hI, N.inner_right, hI, M.inner_right]

omit [StarModule 𝕜 B] in
include hI in
theorem right_of_inner_symm (x : N.V) (b : B) : U.symm (N.right b x) = M.right b (U.symm x) := by
  apply U.injective
  rw [right_of_inner U hI, U.apply_symm_apply, U.apply_symm_apply]

def conjL : (N.V →L[𝕜] N.V) →L[𝕜] (M.V →L[𝕜] M.V) :=
  ((ContinuousLinearMap.compL 𝕜 M.V N.V M.V) U.symm.toLinearIsometry.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL 𝕜 M.V N.V N.V).flip U.toLinearIsometry.toContinuousLinearMap)

omit [StarModule 𝕜 B] in
@[simp] theorem conjL_apply (S : N.V →L[𝕜] N.V) (x : M.V) : conjL U S x = U.symm (S (U x)) := rfl

omit [StarModule 𝕜 B] in
theorem conjL_mul (S R : N.V →L[𝕜] N.V) : conjL U (S * R) = conjL U S * conjL U R := by
  ext x
  simp only [conjL_apply, mul_apply_eq_comp, U.apply_symm_apply]

omit [StarModule 𝕜 B] in
theorem conjL_one : conjL U 1 = 1 := by
  ext x
  simp only [conjL_apply, one_apply_eq_self, U.symm_apply_apply]

omit [StarModule 𝕜 B] in
theorem apply_conjL (S : N.V →L[𝕜] N.V) (x : M.V) : U (conjL U S x) = S (U x) := by
  simp only [conjL_apply, U.apply_symm_apply]

omit [StarModule 𝕜 B] in
include hI in
theorem conjL_isPositive {S : N.V →L[𝕜] N.V} (h : KasparovCycle.IsPositiveOperator (M := N) S) :
    KasparovCycle.IsPositiveOperator (M := M) (conjL U S) := by
  intro v
  obtain ⟨c, hc⟩ := h (U v)
  exact ⟨c, by rw [conjL_apply, inner_symm_right U hI, hc]⟩

omit [StarModule 𝕜 B] in
include hI in
theorem conjL_isAdjoint {S R : N.V →L[𝕜] N.V} (h : N.IsAdjoint S R) :
    M.IsAdjoint (conjL U S) (conjL U R) := by
  intro x y
  rw [conjL_apply, conjL_apply, inner_symm_left U hI, inner_symm_right U hI, h]

omit [StarModule 𝕜 B] in
include hI in
theorem conjL_rankOne (a b : N.V) : conjL U (N.rankOne a b) = M.rankOne (U.symm a) (U.symm b) := by
  ext x
  rw [conjL_apply, N.rankOne_apply, M.rankOne_apply, right_of_inner_symm U hI,
    inner_symm_left U hI]

omit [StarModule 𝕜 B] in
include hI in
theorem conjL_mem_compact {S : N.V →L[𝕜] N.V} (hS : S ∈ N.compactOperators) :
    conjL U S ∈ M.compactOperators :=
  N.mapsTo_compact M (conjL U) (fun a b => by
    rw [conjL_rankOne U hI]
    exact M.rankOne_mem_compact _ _) hS

def conjAdj (S : N.adjointable) : M.adjointable :=
  ⟨conjL U S.val, conjL U (star S).val, conjL_isAdjoint U hI (N.isAdjoint_star S)⟩

theorem conjAdj_val (S : N.adjointable) : (conjAdj U hI S).val = conjL U S.val := rfl

theorem star_conjAdj (S : N.adjointable) : star (conjAdj U hI S) = conjAdj U hI (star S) :=
  Subtype.ext ((M.isAdjoint_star (conjAdj U hI S)).unique
    (conjL_isAdjoint U hI (N.isAdjoint_star S)))

theorem conjAdj_mul (S R : N.adjointable) : conjAdj U hI (S * R) = conjAdj U hI S * conjAdj U hI R :=
  Subtype.ext (conjL_mul U S.val R.val)

theorem conjAdj_neg (S : N.adjointable) : conjAdj U hI (-S) = -conjAdj U hI S :=
  Subtype.ext (map_neg (conjL U) S.val)

omit [StarModule 𝕜 B] in
theorem eq_conjL_of_comm {S : M.V →L[𝕜] M.V} {R : N.V →L[𝕜] N.V} (h : ∀ x, U (S x) = R (U x)) :
    S = conjL U R := by
  ext x
  rw [conjL_apply, ← h, U.symm_apply_apply]

omit [StarModule 𝕜 B] in
theorem comp_mem_mixedCompact {Y : HilbertModule 𝕜 B} (W : N.V →L[𝕜] M.V)
    (hW : ∀ x b, W (N.right b x) = M.right b (W x)) {R : Y.V →L[𝕜] N.V}
    (hR : R ∈ Y.mixedCompactOperators N) : W.comp R ∈ Y.mixedCompactOperators M := by
  let L := ContinuousLinearMap.compL 𝕜 Y.V N.V M.V W
  have hs : Submodule.span 𝕜 (Set.range fun p : N.V × Y.V => Y.mixedRankOne N p.1 p.2) ≤
      (Y.mixedCompactOperators M).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, c⟩, rfl⟩
    have he : W.comp (Y.mixedRankOne N a c) = Y.mixedRankOne M (W a) c := by
      apply ContinuousLinearMap.ext
      exact fun w => hW a (Y.inner c w)
    change W.comp (Y.mixedRankOne N a c) ∈ Y.mixedCompactOperators M
    rw [he]
    exact Y.mixedRankOne_mem_compact M _ _
  exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hR

end Conj

section Product

variable {𝕜 : Type} {G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

def ProductWith (x : KasparovCycle α β) (y : KasparovCycle β γ) (z : KasparovCycle α γ)
    (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)) : Prop :=
  (∀ e e' η η', z.E.hilbert.inner (T e η) (T e' η') =
      y.E.hilbert.inner η (y.representation (x.E.hilbert.inner e e') η')) ∧
    Dense (Submodule.span 𝕜 (Set.range fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2) :
      Set z.E.hilbert.V) ∧
    (∀ a e η, z.representation a (T e η) = T (x.representation a e) η) ∧
    (∀ e η, z.grading.val (T e η) = T (x.grading.val e) (y.grading.val η)) ∧
    (∀ g e η, z.E.act g (T e η) = T (x.E.act g e) (y.E.act g η)) ∧
    (∀ e, (T e).comp y.operator.val - z.operator.val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert) ∧
    ∃ P : z.E.hilbert.adjointable, (∀ e η, P.val (T e η) = T (x.operator.val e) η) ∧
      ∀ a, ∃ k ∈ z.E.hilbert.compactOperators,
        KasparovCycle.IsPositiveOperator (M := z.E.hilbert)
          (z.representation a * (P.val * z.operator.val + z.operator.val * P.val) *
            z.representation (star a) + k)

omit [CStarRing A] in
theorem isKasparovProduct_iff (x : KasparovCycle α β) (y : KasparovCycle β γ)
    (z : KasparovCycle α γ) : KasparovCycle.IsKasparovProduct x y z ↔
      star x.operator = x.operator ∧ star y.operator = y.operator ∧
        star z.operator = z.operator ∧ ∃ T, ProductWith x y z T := Iff.rfl

variable {x : KasparovCycle α β} {y : KasparovCycle β γ} {z z' : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}
  {T' : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z'.E.hilbert.V)}

def productEquiv (hT : ProductWith x y z T) (hT' : ProductWith x y z' T') :
    z.E.hilbert.V ≃ₗᵢ[𝕜] z'.E.hilbert.V :=
  spanEquiv z.E.hilbert z'.E.hilbert (fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2)
    (fun p => T' p.1 p.2) hT.2.1 hT'.2.1 (fun _ _ => (hT'.1 _ _ _ _).trans (hT.1 _ _ _ _).symm)

variable (hT : ProductWith x y z T) (hT' : ProductWith x y z' T')

omit [CStarRing A] in
theorem productEquiv_apply (e : x.E.hilbert.V) (η : y.E.hilbert.V) :
    productEquiv hT hT' (T e η) = T' e η :=
  spanEquiv_apply z.E.hilbert z'.E.hilbert (fun p : x.E.hilbert.V × y.E.hilbert.V => T p.1 p.2)
    (fun p => T' p.1 p.2) hT.2.1 hT'.2.1 _ (e, η)

omit [CStarRing A] in
theorem productEquiv_inner (v w : z.E.hilbert.V) :
    z'.E.hilbert.inner (productEquiv hT hT' v) (productEquiv hT hT' w) = z.E.hilbert.inner v w :=
  spanEquiv_inner _ _ _ _ _ _ _ v w

omit [CStarRing A] in
theorem productEquiv_comm {L : z.E.hilbert.V →L[𝕜] z.E.hilbert.V}
    {L' : z'.E.hilbert.V →L[𝕜] z'.E.hilbert.V}
    (hL : ∀ e η, productEquiv hT hT' (L (T e η)) = L' (T' e η)) (v : z.E.hilbert.V) :
    productEquiv hT hT' (L v) = L' (productEquiv hT hT' v) := by
  let Uc := (productEquiv hT hT').toLinearIsometry.toContinuousLinearMap
  have h : Uc.comp L = L'.comp Uc := by
    apply ContinuousLinearMap.ext_on hT.2.1
    rintro _ ⟨⟨e, η⟩, rfl⟩
    change productEquiv hT hT' (L (T e η)) = L' (productEquiv hT hT' (T e η))
    rw [hL, productEquiv_apply]
  exact congrArg (fun S : z.E.hilbert.V →L[𝕜] z'.E.hilbert.V => S v) h

omit [CStarRing A] in
theorem productEquiv_act (g : G) (v : z.E.hilbert.V) :
    productEquiv hT hT' (z.E.act g v) = z'.E.act g (productEquiv hT hT' v) :=
  productEquiv_comm hT hT' (L := (z.E.act g).toLinearIsometry.toContinuousLinearMap)
    (L' := (z'.E.act g).toLinearIsometry.toContinuousLinearMap) (fun e η => by
      change productEquiv hT hT' (z.E.act g (T e η)) = z'.E.act g (T' e η)
      rw [hT.2.2.2.2.1, productEquiv_apply, hT'.2.2.2.2.1]) v

omit [CStarRing A] in
theorem productEquiv_grading (v : z.E.hilbert.V) :
    productEquiv hT hT' (z.grading.val v) = z'.grading.val (productEquiv hT hT' v) :=
  productEquiv_comm hT hT' (fun e η => by
    rw [hT.2.2.2.1, productEquiv_apply, hT'.2.2.2.1]) v

omit [CStarRing A] in
theorem productEquiv_representation (a : A) (v : z.E.hilbert.V) :
    productEquiv hT hT' (z.representation a v) = z'.representation a (productEquiv hT hT' v) :=
  productEquiv_comm hT hT' (fun e η => by
    rw [hT.2.2.1, productEquiv_apply, hT'.2.2.1]) v

omit [CStarRing A] in
theorem productEquiv_T (e : x.E.hilbert.V) :
    T' e = (productEquiv hT hT').toLinearIsometry.toContinuousLinearMap.comp (T e) := by
  ext η
  exact (productEquiv_apply hT hT' e η).symm

local notation "UU" => productEquiv hT hT'
local notation "hUI" => productEquiv_inner hT hT'

omit [CStarRing A] in
theorem translateMap_conjL (g : G) (S : z'.E.hilbert.V →L[𝕜] z'.E.hilbert.V) :
    z.E.translateMap g (conjL (UU) S) = conjL (UU) (z'.E.translateMap g S) := by
  ext v
  simp only [EquivariantHilbertModule.translateMap_apply, conjL_apply]
  apply (UU).injective
  simp only [productEquiv_act hT hT', LinearIsometryEquiv.apply_symm_apply]

omit [CStarRing A] in
theorem representation_eq_conjL (a : A) : z.representation a = conjL (UU) (z'.representation a) :=
  eq_conjL_of_comm _ (productEquiv_representation hT hT' a)

def transportOperator : z.E.hilbert.adjointable := conjAdj (UU) (hUI) z'.operator

omit [CStarRing A] in
theorem transport_admissible : z.admissibleOperator (transportOperator hT hT') := by
  have hγ' : z.grading = conjAdj (UU) (hUI) z'.grading :=
    Subtype.ext (eq_conjL_of_comm _ (productEquiv_grading hT hT'))
  have hρ := representation_eq_conjL hT hT'
  refine ⟨?_, fun a => ?_, fun a => ?_, fun a => ?_, fun g a => ?_⟩
  · rw [hγ', transportOperator, ← conjAdj_mul, ← conjAdj_mul, ← conjAdj_neg, z'.operator_odd]
  · rw [hρ, transportOperator, conjAdj_val, ← conjL_mul, ← conjL_mul, ← map_sub]
    exact conjL_mem_compact _ (hUI) (z'.compact_commutator a)
  · rw [hρ, transportOperator, conjAdj_val, ← conjL_mul, ← conjL_one (UU), ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_square a)
  · rw [hρ, transportOperator, star_conjAdj, conjAdj_val, conjAdj_val, ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_adjoint a)
  · rw [hρ, transportOperator, conjAdj_val, translateMap_conjL hT hT', ← map_sub, ← conjL_mul]
    exact conjL_mem_compact _ (hUI) (z'.compact_equivariance g a)

def transportPoint : z.Operator := ⟨transportOperator hT hT', transport_admissible hT hT'⟩

omit [CStarRing A] in
theorem transportOperator_apply (v : z.E.hilbert.V) :
    (transportOperator hT hT').val v = (UU).symm (z'.operator.val ((UU) v)) :=
  rfl

omit [CStarRing A] in
theorem transport_productWith : ProductWith x y (z.ofOperator (transportPoint hT hT')) T := by
  obtain ⟨P, hP, hpos⟩ := hT'.2.2.2.2.2.2
  have hρ := representation_eq_conjL hT hT'
  have hW : ∀ v b, (UU).symm.toLinearIsometry.toContinuousLinearMap (z'.E.hilbert.right b v) =
      z.E.hilbert.right b ((UU).symm.toLinearIsometry.toContinuousLinearMap v) :=
    fun v b => right_of_inner_symm _ (hUI) v b
  have hsymm (e : x.E.hilbert.V) (w : y.E.hilbert.V) : (UU).symm (T' e w) = T e w := by
    rw [← productEquiv_apply hT hT', LinearIsometryEquiv.symm_apply_apply]
  refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, fun e => ?_, ?_⟩
  · show (T e).comp y.operator.val - (transportOperator hT hT').val.comp (T (x.grading.val e)) ∈
      y.E.hilbert.mixedCompactOperators z.E.hilbert
    have hc := comp_mem_mixedCompact (M := z.E.hilbert) (N := z'.E.hilbert)
      (UU).symm.toLinearIsometry.toContinuousLinearMap hW (hT'.2.2.2.2.2.1 e)
    have he : (T e).comp y.operator.val -
        (transportOperator hT hT').val.comp (T (x.grading.val e)) =
        (UU).symm.toLinearIsometry.toContinuousLinearMap.comp
          ((T' e).comp y.operator.val - z'.operator.val.comp (T' (x.grading.val e))) := by
      ext η
      simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        transportOperator_apply, productEquiv_apply hT hT', hsymm]
    rw [he]
    exact hc
  · refine ⟨(conjAdj (UU) (hUI) P : z.E.hilbert.adjointable), fun e η => ?_, fun a => ?_⟩
    · change (UU).symm (P.val ((UU) (T e η))) = _
      rw [productEquiv_apply, hP, hsymm]
      rfl
    · obtain ⟨k, hk, hkpos⟩ := hpos a
      refine ⟨(conjL (UU) k : z.E.hilbert.V →L[𝕜] z.E.hilbert.V), conjL_mem_compact _ (hUI) hk, ?_⟩
      have hS := conjL_isPositive (UU) (hUI) hkpos
      simp only [map_add, conjL_mul] at hS
      rw [← hρ, ← hρ] at hS
      exact hS

omit [CStarRing A] in
theorem transport_star (hz' : star z'.operator = z'.operator) :
    star (transportOperator hT hT') = transportOperator hT hT' := by
  rw [transportOperator, star_conjAdj, hz']

def transportEquiv : Group.CycleEquiv (z.ofOperator (transportPoint hT hT')) z' where
  map := (UU).toContinuousLinearEquiv
  right v b := right_of_inner _ (hUI) v b
  inner v w := hUI v w
  action g v := productEquiv_act hT hT' g v
  grading v := productEquiv_grading hT hT' v
  representation a v := productEquiv_representation hT hT' a v
  operator v := apply_conjL _ _ v

end Product

section Continuous

variable {𝕜 : Type} {G A B C : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}

def withOperator (z : ContinuousKasparovCycle α γ) (F : z.toKasparovCycle.Operator)
    (hF : ∀ a, Continuous fun g : G =>
      (z.E.translateMap g F.val.val - F.val.val) * z.representation a) :
    ContinuousKasparovCycle α γ where
  toKasparovCycle := z.toKasparovCycle.ofOperator F
  continuous_domain := z.continuous_domain
  continuous_codomain := z.continuous_codomain
  continuous_module := z.continuous_module
  continuous_equivariance_defect := hF

variable [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (Statement.IsCStar 𝕜 C)]

omit [CStarRing A] in
theorem exists_transport {x : KasparovCycle α β} {y : KasparovCycle β γ}
    {z z' : ContinuousKasparovCycle α γ}
    {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}
    {T' : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z'.E.hilbert.V)}
    (hT : ProductWith x y z.toKasparovCycle T) (hT' : ProductWith x y z'.toKasparovCycle T')
    (hz' : star z'.operator = z'.operator) :
    ∃ F : z.toKasparovCycle.Operator, ∃ hF : ∀ a, Continuous fun g : G =>
        (z.E.translateMap g F.val.val - F.val.val) * z.representation a,
      ProductWith x y (z.toKasparovCycle.ofOperator F) T ∧
        star F.val = F.val ∧
        (Quotient.mk (continuousKasparovHomotopySetoid α γ) (withOperator z F hF) :
          ContinuousKasparovHomotopyClasses α γ) = Quotient.mk _ z' := by
  have hF : ∀ a, Continuous fun g : G =>
      (z.E.translateMap g (transportPoint hT hT').val.val - (transportPoint hT hT').val.val) *
        z.representation a := by
    intro a
    have hc := (conjL (productEquiv hT hT')).continuous.comp (z'.continuous_equivariance_defect a)
    refine hc.congr fun g => ?_
    change conjL (productEquiv hT hT') _ = (z.E.translateMap g (conjL (productEquiv hT hT')
      z'.operator.val) - conjL (productEquiv hT hT') z'.operator.val) * z.representation a
    rw [translateMap_conjL hT hT', representation_eq_conjL hT hT', ← map_sub, ← conjL_mul]
  exact ⟨transportPoint hT hT', hF, transport_productWith hT hT', transport_star hT hT' hz',
    Group.CycleEquiv.mk_eq (c := withOperator z _ hF) (transportEquiv hT hT')⟩

end Continuous

end Bost.KK.Uniqueness
