module

public import Bost.KK.Relations
public import Bost.KK.Group.Diagonal
public import Bost.Analytic.HilbertModuleMixedIdeal

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK

open Analytic Statement _root_.Bost.KK.Group

section Sum

variable {𝕜 : Type} [RCLike 𝕜] {C : Type*} [NonUnitalNormedRing C] [StarRing C]
  [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C]
  [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  (M N : HilbertModule 𝕜 C)

def sumInl : M.V →L[𝕜] (sumModule M N).V := (prodToSum M N).comp (ContinuousLinearMap.inl 𝕜 M.V N.V)

def sumInr : N.V →L[𝕜] (sumModule M N).V := (prodToSum M N).comp (ContinuousLinearMap.inr 𝕜 M.V N.V)

def sumFst : (sumModule M N).V →L[𝕜] M.V := (ContinuousLinearMap.fst 𝕜 M.V N.V).comp (sumToProd M N)

def sumSnd : (sumModule M N).V →L[𝕜] N.V := (ContinuousLinearMap.snd 𝕜 M.V N.V).comp (sumToProd M N)

theorem sumInl_apply (x : M.V) : sumInl M N x = sumMk M N x 0 := rfl

theorem sumInr_apply (y : N.V) : sumInr M N y = sumMk M N 0 y := rfl

theorem sumFst_apply (z : (sumModule M N).V) : sumFst M N z = z.1 := rfl

theorem sumSnd_apply (z : (sumModule M N).V) : sumSnd M N z = z.2 := rfl

theorem sumInl_right (x : M.V) (b : C) :
    sumInl M N (M.right b x) = (sumModule M N).right b (sumInl M N x) := by
  apply SumSpace.ext
  · rfl
  · exact (map_zero (N.right b)).symm

theorem sumInr_right (y : N.V) (b : C) :
    sumInr M N (N.right b y) = (sumModule M N).right b (sumInr M N y) := by
  apply SumSpace.ext
  · exact (map_zero (M.right b)).symm
  · rfl

theorem sumFst_inner (z : (sumModule M N).V) (x : M.V) :
    M.inner (sumFst M N z) x = (sumModule M N).inner z (sumInl M N x) := by
  change M.inner z.1 x = M.inner z.1 x + N.inner z.2 0
  rw [N.inner_zero_right, add_zero]

theorem sumSnd_inner (z : (sumModule M N).V) (y : N.V) :
    N.inner (sumSnd M N z) y = (sumModule M N).inner z (sumInr M N y) := by
  change N.inner z.2 y = M.inner z.1 0 + N.inner z.2 y
  rw [M.inner_zero_right, zero_add]

theorem dense_of_sum_inl_inr {S : Set (sumModule M N).V} {A : Set M.V} {B : Set N.V}
    (hA : Dense (Submodule.span 𝕜 A : Set M.V)) (hB : Dense (Submodule.span 𝕜 B : Set N.V))
    (ha : ∀ x ∈ A, sumInl M N x ∈ S) (hb : ∀ y ∈ B, sumInr M N y ∈ S) :
    Dense (Submodule.span 𝕜 S : Set (sumModule M N).V) := by
  let P := (Submodule.span 𝕜 S).topologicalClosure
  have h₁ (x : M.V) : sumInl M N x ∈ P := by
    have h : Submodule.span 𝕜 A ≤ P.comap (sumInl M N).toLinearMap := by
      rw [Submodule.span_le]
      exact fun x hx => Submodule.le_topologicalClosure _ (Submodule.subset_span (ha x hx))
    exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage (sumInl M N).continuous) (hA x)
  have h₂ (y : N.V) : sumInr M N y ∈ P := by
    have h : Submodule.span 𝕜 B ≤ P.comap (sumInr M N).toLinearMap := by
      rw [Submodule.span_le]
      exact fun y hy => Submodule.le_topologicalClosure _ (Submodule.subset_span (hb y hy))
    exact closure_minimal h ((Submodule.isClosed_topologicalClosure _).preimage (sumInr M N).continuous) (hB y)
  intro z
  change z ∈ P
  have hz : z = sumInl M N z.1 + sumInr M N z.2 := SumSpace.ext (add_zero _).symm (zero_add _).symm
  rw [hz]
  exact P.add_mem (h₁ _) (h₂ _)

theorem sum_sa {P : M.adjointable} {Q : N.adjointable} (hP : star P = P) (hQ : star Q = Q) :
    star (diagAdj M N (P,Q)) = diagAdj M N (P,Q) := by
  rw [← map_star]
  exact congrArg (diagAdj M N) (Prod.ext hP hQ)

theorem sum_local_positive {S : M.V →L[𝕜] M.V} {T : N.V →L[𝕜] N.V}
    (hS : KasparovCycle.IsPositiveOperator (M := M) S)
    (hT : KasparovCycle.IsPositiveOperator (M := N) T) :
    KasparovCycle.IsPositiveOperator (M := sumModule M N) (diagOp M N S T) := by
  intro z
  obtain ⟨s, hs⟩ := hS z.1
  obtain ⟨t, ht⟩ := hT z.2
  change ∃ c, M.inner z.1 (S z.1) + N.inner z.2 (T z.2) = star c * c
  exact RealCStar.IsPos.add (Fact.out : IsCStar 𝕜 C) ⟨s, hs⟩ ⟨t, ht⟩

end Sum

section Product

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] {A B C : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x x' : KasparovCycle α β} {y y' : KasparovCycle β γ} {z z' : KasparovCycle α γ}


def sumCreationLeft (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (T' : x'.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z'.E.hilbert.V)) :
    (sumCycle x x').E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] (sumCycle z z').E.hilbert.V) :=
  (ContinuousLinearMap.compL 𝕜 y.E.hilbert.V z.E.hilbert.V (sumCycle z z').E.hilbert.V
    (sumInl z.E.hilbert z'.E.hilbert)).comp (T.comp (sumFst x.E.hilbert x'.E.hilbert)) +
  (ContinuousLinearMap.compL 𝕜 y.E.hilbert.V z'.E.hilbert.V (sumCycle z z').E.hilbert.V
    (sumInr z.E.hilbert z'.E.hilbert)).comp (T'.comp (sumSnd x.E.hilbert x'.E.hilbert))

omit [CStarRing A] in
theorem sumCreationLeft_apply (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (T' : x'.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z'.E.hilbert.V))
    (e : (sumCycle x x').E.hilbert.V) (v : y.E.hilbert.V) :
    sumCreationLeft T T' e v = sumMk z.E.hilbert z'.E.hilbert (T e.1 v) (T' e.2 v) :=
  SumSpace.ext (add_zero _) (zero_add _)

def sumCreationRight (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (T' : x.E.hilbert.V →L[𝕜] (y'.E.hilbert.V →L[𝕜] z'.E.hilbert.V)) :
    x.E.hilbert.V →L[𝕜] ((sumCycle y y').E.hilbert.V →L[𝕜] (sumCycle z z').E.hilbert.V) :=
  (ContinuousLinearMap.compL 𝕜 (sumCycle y y').E.hilbert.V z.E.hilbert.V (sumCycle z z').E.hilbert.V
    (sumInl z.E.hilbert z'.E.hilbert)).comp
    (((ContinuousLinearMap.compL 𝕜 (sumCycle y y').E.hilbert.V y.E.hilbert.V z.E.hilbert.V).flip
      (sumFst y.E.hilbert y'.E.hilbert)).comp T) +
  (ContinuousLinearMap.compL 𝕜 (sumCycle y y').E.hilbert.V z'.E.hilbert.V (sumCycle z z').E.hilbert.V
    (sumInr z.E.hilbert z'.E.hilbert)).comp
    (((ContinuousLinearMap.compL 𝕜 (sumCycle y y').E.hilbert.V y'.E.hilbert.V z'.E.hilbert.V).flip
      (sumSnd y.E.hilbert y'.E.hilbert)).comp T')

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)] in
theorem sumCreationRight_apply (T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V))
    (T' : x.E.hilbert.V →L[𝕜] (y'.E.hilbert.V →L[𝕜] z'.E.hilbert.V))
    (e : x.E.hilbert.V) (v : (sumCycle y y').E.hilbert.V) :
    sumCreationRight T T' e v = sumMk z.E.hilbert z'.E.hilbert (T e v.1) (T' e v.2) :=
  SumSpace.ext (add_zero _) (zero_add _)

omit [CStarRing A] in
theorem sumProductLeft (h : KasparovCycle.IsKasparovProduct x y z)
    (h' : KasparovCycle.IsKasparovProduct x' y z') :
    KasparovCycle.IsKasparovProduct (sumCycle x x') y (sumCycle z z') := by
  obtain ⟨hx, hy, hz, T, hI, hD, hR, hΓ, hG, hK, P, hP, hPos⟩ := h
  obtain ⟨hx', -, hz', T', hI', hD', hR', hΓ', hG', hK', P', hP', hPos'⟩ := h'
  refine ⟨sum_sa _ _ hx hx', hy, sum_sa _ _ hz hz', sumCreationLeft T T', ?_, ?_, ?_, ?_, ?_, ?_,
    diagAdj z.E.hilbert z'.E.hilbert (P,P'), ?_, ?_⟩
  · intro e e' v v'
    rw [sumCreationLeft_apply, sumCreationLeft_apply]
    change z.E.hilbert.inner (T e.1 v) (T e'.1 v') + z'.E.hilbert.inner (T' e.2 v) (T' e'.2 v') =
      y.E.hilbert.inner v (y.representation (x.E.hilbert.inner e.1 e'.1 + x'.E.hilbert.inner e.2 e'.2) v')
    rw [hI, hI', map_add, add_apply, y.E.hilbert.inner_add]
  · apply dense_of_sum_inl_inr _ _ hD hD'
    · rintro _ ⟨⟨e, v⟩, rfl⟩
      refine ⟨(sumMk x.E.hilbert x'.E.hilbert e 0, v), ?_⟩
      apply SumSpace.ext
      · change T e v + 0 = T e v
        rw [add_zero]
      · change 0 + T' 0 v = 0
        simp
    · rintro _ ⟨⟨e, v⟩, rfl⟩
      refine ⟨(sumMk x.E.hilbert x'.E.hilbert 0 e, v), ?_⟩
      apply SumSpace.ext
      · change T 0 v + 0 = 0
        simp
      · change 0 + T' e v = T' e v
        rw [zero_add]
  · intro a e v
    rw [sumCreationLeft_apply, sumCreationLeft_apply]
    exact SumSpace.ext (hR a e.1 v) (hR' a e.2 v)
  · intro e v
    rw [sumCreationLeft_apply, sumCreationLeft_apply]
    exact SumSpace.ext (hΓ e.1 v) (hΓ' e.2 v)
  · intro g e v
    rw [sumCreationLeft_apply, sumCreationLeft_apply]
    exact SumSpace.ext (hG g e.1 v) (hG' g e.2 v)
  · intro e
    have h₁ := y.E.hilbert.postcomp_mixedCompact z.E.hilbert (sumModule z.E.hilbert z'.E.hilbert)
      (sumInl z.E.hilbert z'.E.hilbert) (sumInl_right _ _) (hK e.1)
    have h₂ := y.E.hilbert.postcomp_mixedCompact z'.E.hilbert (sumModule z.E.hilbert z'.E.hilbert)
      (sumInr z.E.hilbert z'.E.hilbert) (sumInr_right _ _) (hK' e.2)
    have he : (sumCreationLeft T T' e).comp y.operator.val -
      (sumCycle z z').operator.val.comp (sumCreationLeft T T' ((sumCycle x x').grading.val e)) =
      (sumInl z.E.hilbert z'.E.hilbert).comp ((T e.1).comp y.operator.val - z.operator.val.comp (T (x.grading.val e.1))) +
      (sumInr z.E.hilbert z'.E.hilbert).comp ((T' e.2).comp y.operator.val - z'.operator.val.comp (T' (x'.grading.val e.2))) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [comp_apply, sub_apply, sumCreationLeft_apply]
      apply SumSpace.ext
      · change T e.1 (y.operator.val v) - z.operator.val (T (x.grading.val e.1) v) =
          T e.1 (y.operator.val v) - z.operator.val (T (x.grading.val e.1) v) + 0
        rw [add_zero]
      · change T' e.2 (y.operator.val v) - z'.operator.val (T' (x'.grading.val e.2) v) =
          0 + (T' e.2 (y.operator.val v) - z'.operator.val (T' (x'.grading.val e.2) v))
        rw [zero_add]
    rw [he]
    exact Submodule.add_mem _ h₁ h₂
  · intro e v
    rw [sumCreationLeft_apply, sumCreationLeft_apply]
    exact SumSpace.ext (hP e.1 v) (hP' e.2 v)
  · intro a
    obtain ⟨k, hk, hp⟩ := hPos a
    obtain ⟨k', hk', hp'⟩ := hPos' a
    refine ⟨diagOp z.E.hilbert z'.E.hilbert k k', diagOp_mem_compact _ _ hk hk', ?_⟩
    exact sum_local_positive _ _ hp hp'

omit [CStarRing A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [Fact (IsCStar 𝕜 B)] in
theorem sumProductRight (h : KasparovCycle.IsKasparovProduct x y z)
    (h' : KasparovCycle.IsKasparovProduct x y' z') :
    KasparovCycle.IsKasparovProduct x (sumCycle y y') (sumCycle z z') := by
  obtain ⟨hx, hy, hz, T, hI, hD, hR, hΓ, hG, hK, P, hP, hPos⟩ := h
  obtain ⟨-, hy', hz', T', hI', hD', hR', hΓ', hG', hK', P', hP', hPos'⟩ := h'
  refine ⟨hx, sum_sa _ _ hy hy', sum_sa _ _ hz hz', sumCreationRight T T', ?_, ?_, ?_, ?_, ?_, ?_,
    diagAdj z.E.hilbert z'.E.hilbert (P,P'), ?_, ?_⟩
  · intro e e' v v'
    rw [sumCreationRight_apply, sumCreationRight_apply]
    change z.E.hilbert.inner (T e v.1) (T e' v'.1) + z'.E.hilbert.inner (T' e v.2) (T' e' v'.2) = _
    rw [hI, hI']
    rfl
  · apply dense_of_sum_inl_inr _ _ hD hD'
    · rintro _ ⟨⟨e, v⟩, rfl⟩
      refine ⟨(e, sumMk y.E.hilbert y'.E.hilbert v 0), ?_⟩
      apply SumSpace.ext
      · change T e v + 0 = T e v
        rw [add_zero]
      · change 0 + T' e 0 = 0
        simp
    · rintro _ ⟨⟨e, v⟩, rfl⟩
      refine ⟨(e, sumMk y.E.hilbert y'.E.hilbert 0 v), ?_⟩
      apply SumSpace.ext
      · change T e 0 + 0 = 0
        simp
      · change 0 + T' e v = T' e v
        rw [zero_add]
  · intro a e v
    rw [sumCreationRight_apply, sumCreationRight_apply]
    exact SumSpace.ext (hR a e v.1) (hR' a e v.2)
  · intro e v
    rw [sumCreationRight_apply, sumCreationRight_apply]
    exact SumSpace.ext (hΓ e v.1) (hΓ' e v.2)
  · intro g e v
    rw [sumCreationRight_apply, sumCreationRight_apply]
    exact SumSpace.ext (hG g e v.1) (hG' g e v.2)
  · intro e
    let M := y.E.hilbert
    let N := y'.E.hilbert
    let L := z.E.hilbert
    let R := z'.E.hilbert
    have h₁ := M.postcomp_mixedCompact L (sumModule L R) (sumInl L R) (sumInl_right L R) (hK e)
    have h₂ := N.postcomp_mixedCompact R (sumModule L R) (sumInr L R) (sumInr_right L R) (hK' e)
    have k₁ := (sumModule M N).precomp_mixedCompact M (sumModule L R) (sumFst M N) (sumInl M N)
      (sumFst_inner M N) h₁
    have k₂ := (sumModule M N).precomp_mixedCompact N (sumModule L R) (sumSnd M N) (sumInr M N)
      (sumSnd_inner M N) h₂
    have he : (sumCreationRight T T' e).comp (sumCycle y y').operator.val -
      (sumCycle z z').operator.val.comp (sumCreationRight T T' (x.grading.val e)) =
      ((sumInl L R).comp ((T e).comp y.operator.val - z.operator.val.comp (T (x.grading.val e)))).comp (sumFst M N) +
      ((sumInr L R).comp ((T' e).comp y'.operator.val - z'.operator.val.comp (T' (x.grading.val e)))).comp (sumSnd M N) := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [comp_apply, sub_apply, sumCreationRight_apply]
      apply SumSpace.ext
      · change T e (y.operator.val v.1) - z.operator.val (T (x.grading.val e) v.1) =
          T e (y.operator.val v.1) - z.operator.val (T (x.grading.val e) v.1) + 0
        rw [add_zero]
      · change T' e (y'.operator.val v.2) - z'.operator.val (T' (x.grading.val e) v.2) =
          0 + (T' e (y'.operator.val v.2) - z'.operator.val (T' (x.grading.val e) v.2))
        rw [zero_add]
    rw [he]
    exact Submodule.add_mem _ k₁ k₂
  · intro e v
    rw [sumCreationRight_apply, sumCreationRight_apply]
    exact SumSpace.ext (hP e v.1) (hP' e v.2)
  · intro a
    obtain ⟨k, hk, hp⟩ := hPos a
    obtain ⟨k', hk', hp'⟩ := hPos' a
    refine ⟨diagOp z.E.hilbert z'.E.hilbert k k', diagOp_mem_compact _ _ hk hk', ?_⟩
    exact sum_local_positive _ _ hp hp'

end Product

end Bost.KK
