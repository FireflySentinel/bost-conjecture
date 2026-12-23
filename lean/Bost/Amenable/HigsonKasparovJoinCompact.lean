module

public import Bost.Amenable.HigsonKasparovJoinOperators

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped unitInterval

namespace Bost.Amenable.HigsonKasparov.Join

open Bost.Analytic Bost.Asymptotic Bost.KK ProperExtension

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Bost.KK.Obj.{u} ℂ G} (E E' : HilbertObj D)

local instance joinCompactOrder : PartialOrder D.path.alg.carrier := CStarAlgebra.spectralOrder _
local instance joinCompactStarOrder : StarOrderedRing D.path.alg.carrier :=
  CStarAlgebra.spectralOrderedRing _

def profile (h : C(I, ℝ)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V) :
    C(I, V) :=
  ⟨fun r => ((h r : ℝ) : ℂ) • x,
    (Complex.continuous_ofReal.comp h.continuous).smul continuous_const⟩

theorem profile_zero (h : C(I, ℝ)) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (x : V)
    (t : I) (ht : h t = 0) : profile h x t = 0 := by
  change ((h t : ℝ) : ℂ) • x = 0
  rw [ht, Complex.ofReal_zero, zero_smul]

def slotFirst (h : C(I, ℝ)) (h1 : h 1 = 0) (x : E.module.hilbert.V) :
    (joinModule E E').hilbert.V :=
  joinMk E E' (profile h x) 0 (profile_zero h x 1 h1) rfl

def slotSecond (h : C(I, ℝ)) (h0 : h 0 = 0) (y : E'.module.hilbert.V) :
    (joinModule E E').hilbert.V :=
  joinMk E E' 0 (profile h y) rfl (profile_zero h y 0 h0)

theorem slotFirst_pair (h : C(I, ℝ)) (h1 : h 1 = 0) (y : E.module.hilbert.V)
    (f : (joinModule E E').hilbert.V) (r : I) :
    (show C(I, D.alg.carrier) from (joinModule E E').hilbert.inner (slotFirst E E' h h1 y) f) r =
      ((h r : ℝ) : ℂ) • E.module.hilbert.inner y (joinFirst E E' f r) := by
  rw [join_inner_apply]
  change E.module.hilbert.inner (((h r : ℝ) : ℂ) • y) (joinFirst E E' f r) +
    E'.module.hilbert.inner 0 (joinSecond E E' f r) = _
  rw [E.module.hilbert.inner_smul_left, E'.module.hilbert.inner_zero_left, add_zero,
    Complex.star_def, Complex.conj_ofReal]

theorem slotSecond_pair (h : C(I, ℝ)) (h0 : h 0 = 0) (y : E'.module.hilbert.V)
    (f : (joinModule E E').hilbert.V) (r : I) :
    (show C(I, D.alg.carrier) from (joinModule E E').hilbert.inner (slotSecond E E' h h0 y) f) r =
      ((h r : ℝ) : ℂ) • E'.module.hilbert.inner y (joinSecond E E' f r) := by
  rw [join_inner_apply]
  change E.module.hilbert.inner 0 (joinFirst E E' f r) +
    E'.module.hilbert.inner (((h r : ℝ) : ℂ) • y) (joinSecond E E' f r) = _
  rw [E'.module.hilbert.inner_smul_left, E.module.hilbert.inner_zero_left, zero_add,
    Complex.star_def, Complex.conj_ofReal]

theorem slot_product (h k : C(I, ℝ)) (r : I) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {C : Type*} [NonUnitalNormedRing C] [NormedSpace ℂ C]
    (R : C →L[ℂ] V →L[ℂ] V) (c : C) (x : V) :
    R (((k r : ℝ) : ℂ) • c) (((h r : ℝ) : ℂ) • x) =
      ((((h * k) r : ℝ)) : ℂ) • R c x := by
  have h1 : R (((k r : ℝ) : ℂ) • c) = ((k r : ℝ) : ℂ) • R c := map_smul R _ _
  have h2 : (R c) (((h r : ℝ) : ℂ) • x) = ((h r : ℝ) : ℂ) • R c x := map_smul (R c) _ _
  have h3 : ((((h * k) r : ℝ)) : ℂ) = ((k r : ℝ) : ℂ) * ((h r : ℝ) : ℂ) := by
    rw [ContinuousMap.mul_apply, Complex.ofReal_mul, mul_comm]
  rw [h1, h3, mul_smul, ← h2]
  rfl

theorem first_first_rankOne (h k : C(I, ℝ)) (h1 : h 1 = 0) (k1 : k 1 = 0)
    (x y : E.module.hilbert.V) :
    (joinModule E E').hilbert.rankOne (slotFirst E E' h h1 x) (slotFirst E E' k k1 y) =
      block11 E E' (h * k) (E.module.hilbert.rankOne x y) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · change E.module.hilbert.right
        ((show C(I, D.alg.carrier) from
          (joinModule E E').hilbert.inner (slotFirst E E' k k1 y) f) r)
        (((h r : ℝ) : ℂ) • x) =
      (((h * k) r : ℝ) : ℂ) • E.module.hilbert.right
        (E.module.hilbert.inner y (joinFirst E E' f r)) x
    rw [slotFirst_pair]
    exact slot_product h k r _ _ _
  · change E'.module.hilbert.right _ 0 = 0
    exact map_zero _

theorem first_second_rankOne (h k : C(I, ℝ)) (h1 : h 1 = 0) (k0 : k 0 = 0)
    (x : E.module.hilbert.V) (y : E'.module.hilbert.V) (hk : (h * k) 1 = 0) :
    (joinModule E E').hilbert.rankOne (slotFirst E E' h h1 x) (slotSecond E E' k k0 y) =
      block12 E E' (h * k) hk (E'.module.hilbert.mixedRankOne E.module.hilbert x y) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · change E.module.hilbert.right
        ((show C(I, D.alg.carrier) from
          (joinModule E E').hilbert.inner (slotSecond E E' k k0 y) f) r)
        (((h r : ℝ) : ℂ) • x) =
      (((h * k) r : ℝ) : ℂ) • E.module.hilbert.right
        (E'.module.hilbert.inner y (joinSecond E E' f r)) x
    rw [slotSecond_pair]
    exact slot_product h k r _ _ _
  · change E'.module.hilbert.right _ 0 = 0
    exact map_zero _

theorem second_first_rankOne (h k : C(I, ℝ)) (h0 : h 0 = 0) (k1 : k 1 = 0)
    (x : E'.module.hilbert.V) (y : E.module.hilbert.V) (hk : (h * k) 0 = 0) :
    (joinModule E E').hilbert.rankOne (slotSecond E E' h h0 x) (slotFirst E E' k k1 y) =
      block21 E E' (h * k) hk (E.module.hilbert.mixedRankOne E'.module.hilbert x y) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · change E.module.hilbert.right _ 0 = 0
    exact map_zero _
  · change E'.module.hilbert.right
        ((show C(I, D.alg.carrier) from
          (joinModule E E').hilbert.inner (slotFirst E E' k k1 y) f) r)
        (((h r : ℝ) : ℂ) • x) =
      (((h * k) r : ℝ) : ℂ) • E'.module.hilbert.right
        (E.module.hilbert.inner y (joinFirst E E' f r)) x
    rw [slotFirst_pair]
    exact slot_product h k r _ _ _

theorem second_second_rankOne (h k : C(I, ℝ)) (h0 : h 0 = 0) (k0 : k 0 = 0)
    (x y : E'.module.hilbert.V) :
    (joinModule E E').hilbert.rankOne (slotSecond E E' h h0 x) (slotSecond E E' k k0 y) =
      block22 E E' (h * k) (E'.module.hilbert.rankOne x y) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · change E.module.hilbert.right _ 0 = 0
    exact map_zero _
  · change E'.module.hilbert.right
        ((show C(I, D.alg.carrier) from
          (joinModule E E').hilbert.inner (slotSecond E E' k k0 y) f) r)
        (((h r : ℝ) : ℂ) • x) =
      (((h * k) r : ℝ) : ℂ) • E'.module.hilbert.right
        (E'.module.hilbert.inner y (joinSecond E E' f r)) x
    rw [slotSecond_pair]
    exact slot_product h k r _ _ _

theorem mem_of_rankOne {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (T : V →L[ℂ] Z) (S : Submodule ℂ Z)
    (hS : IsClosed (S : Set Z)) (r : W → V) (h : ∀ w, T (r w) ∈ S) {K : V}
    (hK : K ∈ (Submodule.span ℂ (range r)).topologicalClosure) : T K ∈ S := by
  have hs : Submodule.span ℂ (range r) ≤ S.comap T.toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨w, rfl⟩
      exact h w)
  exact closure_minimal hs (hS.preimage T.continuous) hK

def block11Map (h : C(I, ℝ)) :
    (E.module.hilbert.V →L[ℂ] E.module.hilbert.V) →L[ℂ]
      ((joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V) :=
  ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ (joinModule E E').hilbert.V
      (firstInclusion E E')).comp
    ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ _).flip
      (firstProjection E E'))).comp (lift E E 1 1 h (Or.inl rfl))

def block22Map (h : C(I, ℝ)) :
    (E'.module.hilbert.V →L[ℂ] E'.module.hilbert.V) →L[ℂ]
      ((joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V) :=
  ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ (joinModule E E').hilbert.V
      (secondInclusion E E')).comp
    ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ _).flip
      (secondProjection E E'))).comp (lift E' E' 0 0 h (Or.inl rfl))

def block12Map (h : C(I, ℝ)) (h1 : h 1 = 0) :
    (E'.module.hilbert.V →L[ℂ] E.module.hilbert.V) →L[ℂ]
      ((joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V) :=
  ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ (joinModule E E').hilbert.V
      (firstInclusion E E')).comp
    ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ _).flip
      (secondProjection E E'))).comp (lift E' E 0 1 h (Or.inr h1))

def block21Map (h : C(I, ℝ)) (h0 : h 0 = 0) :
    (E.module.hilbert.V →L[ℂ] E'.module.hilbert.V) →L[ℂ]
      ((joinModule E E').hilbert.V →L[ℂ] (joinModule E E').hilbert.V) :=
  ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ (joinModule E E').hilbert.V
      (secondInclusion E E')).comp
    ((ContinuousLinearMap.compL ℂ (joinModule E E').hilbert.V _ _).flip
      (firstProjection E E'))).comp (lift E E' 1 0 h (Or.inr h0))

theorem block11_compact (h k : C(I, ℝ)) (h1 : h 1 = 0) (k1 : k 1 = 0)
    {K : E.module.hilbert.V →L[ℂ] E.module.hilbert.V} (hK : K ∈ E.module.hilbert.compactOperators) :
    block11 E E' (h * k) K ∈ (joinModule E E').hilbert.compactOperators :=
  mem_of_rankOne (block11Map E E' (h * k)) _ (joinModule E E').hilbert.isClosed_compactOperators
    (fun p : E.module.hilbert.V × E.module.hilbert.V => E.module.hilbert.rankOne p.1 p.2)
    (fun p => by
      change block11 E E' (h * k) (E.module.hilbert.rankOne p.1 p.2) ∈ _
      rw [← first_first_rankOne E E' h k h1 k1]
      exact (joinModule E E').hilbert.rankOne_mem_compact _ _) hK

theorem block22_compact (h k : C(I, ℝ)) (h0 : h 0 = 0) (k0 : k 0 = 0)
    {K : E'.module.hilbert.V →L[ℂ] E'.module.hilbert.V}
    (hK : K ∈ E'.module.hilbert.compactOperators) :
    block22 E E' (h * k) K ∈ (joinModule E E').hilbert.compactOperators :=
  mem_of_rankOne (block22Map E E' (h * k)) _ (joinModule E E').hilbert.isClosed_compactOperators
    (fun p : E'.module.hilbert.V × E'.module.hilbert.V => E'.module.hilbert.rankOne p.1 p.2)
    (fun p => by
      change block22 E E' (h * k) (E'.module.hilbert.rankOne p.1 p.2) ∈ _
      rw [← second_second_rankOne E E' h k h0 k0]
      exact (joinModule E E').hilbert.rankOne_mem_compact _ _) hK

theorem block12_compact (h k : C(I, ℝ)) (h1 : h 1 = 0) (k0 : k 0 = 0) (hk : (h * k) 1 = 0)
    {K : E'.module.hilbert.V →L[ℂ] E.module.hilbert.V}
    (hK : K ∈ E'.module.hilbert.mixedCompactOperators E.module.hilbert) :
    block12 E E' (h * k) hk K ∈ (joinModule E E').hilbert.compactOperators :=
  mem_of_rankOne (block12Map E E' (h * k) hk) _
    (joinModule E E').hilbert.isClosed_compactOperators
    (fun p : E.module.hilbert.V × E'.module.hilbert.V =>
      E'.module.hilbert.mixedRankOne E.module.hilbert p.1 p.2)
    (fun p => by
      change block12 E E' (h * k) hk (E'.module.hilbert.mixedRankOne E.module.hilbert p.1 p.2) ∈ _
      rw [← first_second_rankOne E E' h k h1 k0]
      exact (joinModule E E').hilbert.rankOne_mem_compact _ _) hK

theorem block21_compact (h k : C(I, ℝ)) (h0 : h 0 = 0) (k1 : k 1 = 0) (hk : (h * k) 0 = 0)
    {K : E.module.hilbert.V →L[ℂ] E'.module.hilbert.V}
    (hK : K ∈ E.module.hilbert.mixedCompactOperators E'.module.hilbert) :
    block21 E E' (h * k) hk K ∈ (joinModule E E').hilbert.compactOperators :=
  mem_of_rankOne (block21Map E E' (h * k) hk) _
    (joinModule E E').hilbert.isClosed_compactOperators
    (fun p : E'.module.hilbert.V × E.module.hilbert.V =>
      E.module.hilbert.mixedRankOne E'.module.hilbert p.1 p.2)
    (fun p => by
      change block21 E E' (h * k) hk (E.module.hilbert.mixedRankOne E'.module.hilbert p.1 p.2) ∈ _
      rw [← second_first_rankOne E E' h k h0 k1]
      exact (joinModule E E').hilbert.rankOne_mem_compact _ _) hK

def conjugate (F F' : HilbertObj D) (g : G)
    (K : F.module.hilbert.V →L[ℂ] F'.module.hilbert.V) :
    F.module.hilbert.V →L[ℂ] F'.module.hilbert.V :=
  (F'.module.act g).toLinearIsometry.toContinuousLinearMap.comp
    (K.comp (F.module.act g⁻¹).toLinearIsometry.toContinuousLinearMap)

omit [IsTopologicalGroup G] in
theorem scaled_conjugate (F F' : HilbertObj D) (g : G) (h : C(I, ℝ))
    (K : F.module.hilbert.V →L[ℂ] F'.module.hilbert.V) (z : C(I, F.module.hilbert.V)) (r : I) :
    F'.module.act g (scaled h K ⟨fun s => F.module.act g⁻¹ (z s),
      (F.module.act g⁻¹).continuous.comp z.continuous⟩ r) =
      scaled h (conjugate F F' g K) z r :=
  map_smul (F'.module.act g) _ _

theorem translate_block11 (g : G) (h : C(I, ℝ))
    (K : E.module.hilbert.V →L[ℂ] E.module.hilbert.V) :
    (joinModule E E').translateMap g (block11 E E' h K) =
      block11 E E' h (conjugate E E g K) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · exact scaled_conjugate E E g h K (joinFirst E E' f) r
  · exact map_zero (E'.module.act g)

theorem translate_block22 (g : G) (h : C(I, ℝ))
    (K : E'.module.hilbert.V →L[ℂ] E'.module.hilbert.V) :
    (joinModule E E').translateMap g (block22 E E' h K) =
      block22 E E' h (conjugate E' E' g K) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · exact map_zero (E.module.act g)
  · exact scaled_conjugate E' E' g h K (joinSecond E E' f) r

theorem translate_block12 (g : G) (h : C(I, ℝ)) (h1 : h 1 = 0)
    (K : E'.module.hilbert.V →L[ℂ] E.module.hilbert.V) :
    (joinModule E E').translateMap g (block12 E E' h h1 K) =
      block12 E E' h h1 (conjugate E' E g K) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · exact scaled_conjugate E' E g h K (joinSecond E E' f) r
  · exact map_zero (E'.module.act g)

theorem translate_block21 (g : G) (h : C(I, ℝ)) (h0 : h 0 = 0)
    (K : E.module.hilbert.V →L[ℂ] E'.module.hilbert.V) :
    (joinModule E E').translateMap g (block21 E E' h h0 K) =
      block21 E E' h h0 (conjugate E E' g K) := by
  refine ContinuousLinearMap.ext fun f => join_ext E E' _ _ (ContinuousMap.ext fun r => ?_)
    (ContinuousMap.ext fun r => ?_)
  · exact map_zero (E.module.act g)
  · exact scaled_conjugate E E' g h K (joinFirst E E' f) r

end Bost.Amenable.HigsonKasparov.Join
