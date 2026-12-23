module

public import Bost.KK.Fiber.Evaluation
public import Bost.KK.Group.DirectSum
public import Bost.Analytic.HilbertModuleMixedCompact

@[expose] public noncomputable section

open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber

open Analytic Statement Bost.KK.Group



section Corners

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)] (M N : HilbertModule 𝕜 B)

local notation "D" => SumSpace M N

def sumInclusionLeft : M.V →L[𝕜] D := (prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)

def sumInclusionRight : N.V →L[𝕜] D := (prodToSum M N).comp (ContinuousLinearMap.inr 𝕜 M.V N.V)

def sumProjectionLeft : D →L[𝕜] M.V := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N)

def sumProjectionRight : D →L[𝕜] N.V := (ContinuousLinearMap.snd 𝕜 M.V N.V).comp (sumToProd M N)

def mixedEmbed : (M.V →L[𝕜] N.V) →L[𝕜] (D →L[𝕜] D) :=
  ((ContinuousLinearMap.compL 𝕜 D N.V D) (sumInclusionRight M N)).comp
    ((ContinuousLinearMap.compL 𝕜 D M.V N.V).flip (sumProjectionLeft M N))

def mixedRestrict : (D →L[𝕜] D) →L[𝕜] (M.V →L[𝕜] N.V) :=
  ((ContinuousLinearMap.compL 𝕜 M.V D N.V) (sumProjectionRight M N)).comp
    ((ContinuousLinearMap.compL 𝕜 M.V D D).flip (sumInclusionLeft M N))

@[simp] theorem mixedEmbed_apply (T : M.V →L[𝕜] N.V) (z : D) :
    mixedEmbed M N T z = sumMk M N 0 (T z.1) := rfl

@[simp] theorem mixedRestrict_apply (T : D →L[𝕜] D) (x : M.V) :
    mixedRestrict M N T x = (T (sumMk M N x 0)).2 := rfl

theorem mixedEmbed_compact {T : M.V →L[𝕜] N.V} (hT : T ∈ M.mixedCompactOperators N) :
    mixedEmbed M N T ∈ (sumModule M N).compactOperators := by
  let F := mixedEmbed M N
  have hS : Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2) ≤
      (sumModule M N).compactOperators.comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : mixedEmbed M N (M.mixedRankOne N x y) =
        (sumModule M N).rankOne (sumMk M N 0 x) (sumMk M N y 0) := by
      ext z
      change sumMk M N 0 (N.right (M.inner y z.1) x) =
        sumRight M N (sumInner M N (sumMk M N y 0) z) (sumMk M N 0 x)
      apply SumSpace.ext
      · change 0 = M.right (sumInner M N (sumMk M N y 0) z) 0
        rw [map_zero]
      · change N.right (M.inner y z.1) x = N.right (M.inner y z.1 + N.inner 0 z.2) x
        rw [N.inner_zero_left, add_zero]
    change F (M.mixedRankOne N x y) ∈ (sumModule M N).compactOperators
    change mixedEmbed M N (M.mixedRankOne N x y) ∈ (sumModule M N).compactOperators
    rw [h]
    exact (sumModule M N).rankOne_mem_compact _ _
  exact closure_minimal hS ((sumModule M N).isClosed_compactOperators.preimage F.continuous) hT

theorem mixedRestrict_compact {T : D →L[𝕜] D} (hT : T ∈ (sumModule M N).compactOperators) :
    mixedRestrict M N T ∈ M.mixedCompactOperators N := by
  let F := mixedRestrict M N
  have hS : Submodule.span 𝕜 (Set.range fun p : D × D => (sumModule M N).rankOne p.1 p.2) ≤
      (M.mixedCompactOperators N).comap F.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    have h : mixedRestrict M N ((sumModule M N).rankOne x y) = M.mixedRankOne N x.2 y.1 := by
      ext z
      change N.right (M.inner y.1 z + N.inner y.2 0) x.2 = N.right (M.inner y.1 z) x.2
      rw [N.inner_zero_right, add_zero]
    change F ((sumModule M N).rankOne x y) ∈ M.mixedCompactOperators N
    change mixedRestrict M N ((sumModule M N).rankOne x y) ∈ M.mixedCompactOperators N
    rw [h]
    exact M.mixedRankOne_mem_compact N _ _
  exact closure_minimal hS ((Submodule.isClosed_topologicalClosure
    (Submodule.span 𝕜 (Set.range fun p : N.V × M.V => M.mixedRankOne N p.1 p.2))).preimage F.continuous) hT

end Corners

section Operator

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  {C : Type*} [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {M : HilbertModule 𝕜 B} {N : HilbertModule 𝕜 C}
  (e : M.V →L[𝕜] N.V) (q : B → C)
  (hd : DenseRange e) (hi : ∀ x y, N.inner (e x) (e y) = q (M.inner x y))
  (hn : ∀ b, ‖q b‖ ≤ ‖b‖)

open Uniqueness

def evaluationOperatorCLM : M.adjointable →L[𝕜] (N.V →L[𝕜] N.V) :=
  ({ toFun := fun T => fiberOp e T.val
     map_add' S T := fiberOp_add q hi hn hd (M.isAdjoint_star S) (M.isAdjoint_star T)
     map_smul' r T := by
       apply eq_of_comp_ev hd
       intro x
       change fiberOp e (r • T).val (e x) = r • fiberOp e T.val (e x)
       rw [fiberOp_apply q hi hn hd (M.isAdjoint_star (r • T)), fiberOp_apply q hi hn hd (M.isAdjoint_star T)]
       exact map_smul e r (T.val x) } : M.adjointable →ₗ[𝕜] (N.V →L[𝕜] N.V)).mkContinuous 1
    (fun T => by rw [one_mul]; exact norm_fiberOp_le q hi hn hd T)

omit [StarModule 𝕜 C] in
theorem evaluationOperatorCLM_apply (T : M.adjointable) (x : M.V) :
    evaluationOperatorCLM e q hd hi hn T (e x) = e (T.val x) :=
  fiberOp_apply q hi hn hd (M.isAdjoint_star T) x

omit [StarModule 𝕜 C] in
include hd hi hn in
theorem compact_of_evaluation (hr : ∀ x b, e (M.right b x) = N.right (q b) (e x))
    {T : M.V →L[𝕜] M.V} (hT : T ∈ M.compactOperators)
    {L : N.V →L[𝕜] N.V} (hL : ∀ x, L (e x) = e (T x)) : L ∈ N.compactOperators := by
  let F := evaluationOperatorCLM e q hd hi hn
  let T' : M.adjointable := ⟨T,M.compactOperators_le_adjointable hT⟩
  have hF (x y : M.V) : F (M.adjointableRankOne x y) ∈ N.compactOperators := by
    have he : F (M.adjointableRankOne x y) = N.rankOne (e x) (e y) := by
      apply eq_of_comp_ev hd
      intro z
      rw [evaluationOperatorCLM_apply]
      change e (M.rankOne x y z) = N.rankOne (e x) (e y) (e z)
      rw [M.rankOne_apply, N.rankOne_apply, hi, hr]
    rw [he]
    exact N.rankOne_mem_compact _ _
  have he : F T' = L := eq_of_comp_ev hd fun x => (evaluationOperatorCLM_apply e q hd hi hn T' x).trans (hL x).symm
  rw [← he]
  exact M.mapsTo_compact_of_adjointable N F hF hT

end Operator

section Mixed

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [Fact (IsCStar 𝕜 B)]
  {P Q : HilbertModule 𝕜 C(I,B)} {M N : HilbertModule 𝕜 B} {t : I}
  (e₁ : P.V →L[𝕜] M.V) (e₂ : Q.V →L[𝕜] N.V)

local instance pathIsCStar : Fact (IsCStar 𝕜 C(I,B)) :=
  ⟨RealCStar.isCStar_continuousMap I (Fact.out : IsCStar 𝕜 B)⟩

def mixedEvaluation : SumSpace P Q →L[𝕜] SumSpace M N :=
  (prodToSum M N).comp ((e₁.prodMap e₂).comp (sumToProd P Q))

theorem mixedEvaluation_apply (z : SumSpace P Q) : mixedEvaluation e₁ e₂ z = sumMk M N (e₁ z.1) (e₂ z.2) := rfl

theorem dense_mixedEvaluation (hd₁ : DenseRange e₁) (hd₂ : DenseRange e₂) : DenseRange (mixedEvaluation e₁ e₂) :=
  ((sumCoordL M N).symm.surjective.denseRange.comp (hd₁.prodMap hd₂)
    (sumCoordL M N).symm.continuous).comp (sumCoordL P Q).surjective.denseRange
    ((sumCoordL M N).symm.continuous.comp (e₁.prodMap e₂).continuous)

theorem mixedCompact_of_evaluation (hd₁ : DenseRange e₁) (hd₂ : DenseRange e₂)
    (hi₁ : ∀ x y, M.inner (e₁ x) (e₁ y) = P.inner x y t)
    (hi₂ : ∀ x y, N.inner (e₂ x) (e₂ y) = Q.inner x y t)
    (hr₁ : ∀ x b, e₁ (P.right b x) = M.right (b t) (e₁ x))
    (hr₂ : ∀ x b, e₂ (Q.right b x) = N.right (b t) (e₂ x))
    {K : P.V →L[𝕜] Q.V} (hK : K ∈ P.mixedCompactOperators Q)
    {L : M.V →L[𝕜] N.V} (hL : ∀ x, L (e₁ x) = e₂ (K x)) :
    L ∈ M.mixedCompactOperators N := by
  let E := mixedEvaluation e₁ e₂
  have hi : ∀ x y, (sumModule M N).inner (E x) (E y) = (sumModule P Q).inner x y t := by
    intro x y
    change M.inner (e₁ x.1) (e₁ y.1) + N.inner (e₂ x.2) (e₂ y.2) =
      (P.inner x.1 y.1 + Q.inner x.2 y.2) t
    rw [hi₁,hi₂,ContinuousMap.add_apply]
  have hr : ∀ x b, E ((sumModule P Q).right b x) = (sumModule M N).right (b t) (E x) := by
    intro x b
    exact SumSpace.ext (hr₁ x.1 b) (hr₂ x.2 b)
  have he : ∀ x, mixedEmbed M N L (E x) = E (mixedEmbed P Q K x) := by
    intro x
    rw [mixedEmbed_apply, mixedEmbed_apply]
    exact SumSpace.ext (map_zero e₁).symm (hL x.1)
  have h := compact_of_evaluation (M := sumModule P Q) (N := sumModule M N) E (fun b : C(I,B) => b t) (dense_mixedEvaluation e₁ e₂ hd₁ hd₂)
    hi (fun b => ContinuousMap.norm_coe_le_norm b t) hr (mixedEmbed_compact P Q hK) he
  have h' := mixedRestrict_compact M N h
  have hEq : mixedRestrict M N (mixedEmbed M N L) = L := by ext x; rfl
  rwa [hEq] at h'

end Mixed

end Bost.KK.Fiber
