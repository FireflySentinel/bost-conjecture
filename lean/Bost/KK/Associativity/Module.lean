module

public import Bost.KK.Uniqueness.Module

@[expose] public section

noncomputable section
open ContinuousLinearMap

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Uniqueness

theorem mem_of_dense_span {R E : Type*} [Semiring R] [AddCommGroup E] [Module R E] [TopologicalSpace E]
    {s : Set E} (hs : Dense (Submodule.span R s : Set E)) (p : Submodule R E)
    (hp : IsClosed (p : Set E)) (h : s ⊆ p) (x : E) : x ∈ p :=
  closure_minimal (Submodule.span_le.mpr h) hp (hs x)

section Module

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B]

def innerEqSubmodule (M : HilbertModule 𝕜 B) (p q : M.V) : Submodule 𝕜 M.V where
  carrier := {u | M.inner u p = M.inner u q}
  add_mem' {u u'} hu hu' := by
    change M.inner (u + u') p = M.inner (u + u') q
    rw [M.inner_add_left, M.inner_add_left, hu, hu']
  zero_mem' := by
    change M.inner 0 p = M.inner 0 q
    rw [M.inner_zero_left, M.inner_zero_left]
  smul_mem' r u hu := by
    change M.inner (r • u) p = M.inner (r • u) q
    rw [M.inner_smul_left, M.inner_smul_left, hu]

theorem eq_of_inner_eq_on {M : HilbertModule 𝕜 B} {s : Set M.V}
    (hs : Dense (Submodule.span 𝕜 s : Set M.V)) {p q : M.V}
    (h : ∀ u ∈ s, M.inner u p = M.inner u q) : p = q :=
  M.eq_of_inner_eq fun u => mem_of_dense_span hs (innerEqSubmodule M p q)
    (isClosed_eq (M.continuous_inner_left p) (M.continuous_inner_left q)) h u

theorem mixedRankOne_comp_mem {X Y Z : HilbertModule 𝕜 B} (R : X.V →L[𝕜] Y.V) {s : Set Y.V}
    (hs : Dense (Submodule.span 𝕜 s : Set Y.V))
    (hR : ∀ y ∈ s, ∃ y' : X.V, ∀ z, Y.inner y (R z) = X.inner y' z) (x : Z.V) (y : Y.V) :
    (Y.mixedRankOne Z x y).comp R ∈ X.mixedCompactOperators Z := by
  let p : Submodule 𝕜 Y.V :=
    { carrier := {y | (Y.mixedRankOne Z x y).comp R ∈ X.mixedCompactOperators Z}
      add_mem' := fun {y y'} hy hy' => by
        have he : (Y.mixedRankOne Z x (y + y')).comp R =
            (Y.mixedRankOne Z x y).comp R + (Y.mixedRankOne Z x y').comp R := by
          ext z
          simp only [comp_apply, add_apply, HilbertModule.mixedRankOne_apply,
            Y.inner_add_left, map_add]
        change (Y.mixedRankOne Z x (y + y')).comp R ∈ X.mixedCompactOperators Z
        rw [he]
        exact add_mem hy hy'
      zero_mem' := by
        have he : (Y.mixedRankOne Z x 0).comp R = 0 := by
          ext z
          simp only [comp_apply, zero_apply, HilbertModule.mixedRankOne_apply,
            HilbertModule.inner_zero_left, map_zero]
        change (Y.mixedRankOne Z x 0).comp R ∈ X.mixedCompactOperators Z
        rw [he]
        exact zero_mem _
      smul_mem' := fun r y hy => by
        have he : (Y.mixedRankOne Z x (r • y)).comp R =
            (star r) • (Y.mixedRankOne Z x y).comp R := by
          ext z
          simp only [comp_apply, smul_apply, HilbertModule.mixedRankOne_apply,
            Y.inner_smul_left, map_smul]
        change (Y.mixedRankOne Z x (r • y)).comp R ∈ X.mixedCompactOperators Z
        rw [he]
        exact Submodule.smul_mem _ _ hy }
  have hc : Continuous fun y : Y.V => (Y.mixedRankOne Z x y).comp R :=
    (continuous_const.clm_comp (Y.pairingCLM.continuous.congr fun _ => rfl)).clm_comp
      continuous_const
  refine mem_of_dense_span hs p ((Submodule.isClosed_topologicalClosure _).preimage hc) ?_ y
  intro y hy
  obtain ⟨y', hy'⟩ := hR y hy
  have he : (Y.mixedRankOne Z x y).comp R = X.mixedRankOne Z x y' := by
    ext z
    change Z.right (Y.inner y (R z)) x = Z.right (X.inner y' z) x
    rw [hy']
  change (Y.mixedRankOne Z x y).comp R ∈ X.mixedCompactOperators Z
  rw [he]
  exact X.mixedRankOne_mem_compact Z _ _

theorem comp_mem_mixedCompact_of_dense {X Y Z : HilbertModule 𝕜 B} (R : X.V →L[𝕜] Y.V)
    {s : Set Y.V} (hs : Dense (Submodule.span 𝕜 s : Set Y.V))
    (hR : ∀ y ∈ s, ∃ y' : X.V, ∀ z, Y.inner y (R z) = X.inner y' z)
    {K : Y.V →L[𝕜] Z.V} (hK : K ∈ Y.mixedCompactOperators Z) :
    K.comp R ∈ X.mixedCompactOperators Z := by
  let L := (ContinuousLinearMap.compL 𝕜 X.V Y.V Z.V).flip R
  have hsp : Submodule.span 𝕜 (Set.range fun p : Z.V × Y.V => Y.mixedRankOne Z p.1 p.2) ≤
      (X.mixedCompactOperators Z).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x, y⟩, rfl⟩
    exact mixedRankOne_comp_mem R hs hR x y
  exact closure_minimal hsp ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) hK

end Module

section Right

variable {𝕜 : Type} {G A B C : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {x : KasparovCycle α β} {y : KasparovCycle β γ} {z : KasparovCycle α γ}
  {T : x.E.hilbert.V →L[𝕜] (y.E.hilbert.V →L[𝕜] z.E.hilbert.V)}

omit [CStarRing A] in
theorem productWith_right (hT : ProductWith x y z T) (e : x.E.hilbert.V) (η : y.E.hilbert.V)
    (r : C) : T e (y.E.hilbert.right r η) = z.E.hilbert.right r (T e η) := by
  refine eq_of_inner_eq_on hT.2.1 ?_
  rintro _ ⟨⟨e', η'⟩, rfl⟩
  dsimp only
  rw [hT.1, (y.representation_star (x.E.hilbert.inner e' e)).rightLinear η r,
    y.E.hilbert.inner_right, z.E.hilbert.inner_right, hT.1]

end Right

section Assoc

variable {𝕜 : Type} {G A B C D : Type*} [RCLike 𝕜] [Group G]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}
  {c : KasparovCycle α β} {d : KasparovCycle β γ} {b : KasparovCycle γ δ}
  {w : KasparovCycle β δ} {f : KasparovCycle α δ} {v : KasparovCycle α γ}
  {Tw : d.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] w.E.hilbert.V)}
  {Tf : c.E.hilbert.V →L[𝕜] (w.E.hilbert.V →L[𝕜] f.E.hilbert.V)}
  {Tv : c.E.hilbert.V →L[𝕜] (d.E.hilbert.V →L[𝕜] v.E.hilbert.V)}

variable (Tw Tf) in
def assocGen (p : c.E.hilbert.V × d.E.hilbert.V) : b.E.hilbert.V →L[𝕜] f.E.hilbert.V :=
  (Tf p.1).comp (Tw p.2)

variable (Tv) in
def assocVec (p : c.E.hilbert.V × d.E.hilbert.V) : v.E.hilbert.V := Tv p.1 p.2

variable (Tw Tf Tv) in
def assocMap : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V) :=
  (Finsupp.linearCombination 𝕜 (assocGen Tw Tf)).extendOfNorm
    (Finsupp.linearCombination 𝕜 (assocVec Tv))

omit [CStarRing A] in
theorem assoc_inner_gen (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (p q : c.E.hilbert.V × d.E.hilbert.V) (η η' : b.E.hilbert.V) :
    f.E.hilbert.inner (assocGen Tw Tf p η) (assocGen Tw Tf q η') =
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner (assocVec Tv p) (assocVec Tv q)) η') := by
  simp only [assocGen, assocVec, comp_apply]
  rw [hf.1, hw.2.2.1, hw.1, hv.1]

omit [CStarRing A] in
theorem assoc_inner_comb (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (a a' : c.E.hilbert.V × d.E.hilbert.V →₀ 𝕜)
    (η η' : b.E.hilbert.V) :
    f.E.hilbert.inner (Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a η)
        (Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a' η') =
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner
        (Finsupp.linearCombination 𝕜 (assocVec Tv) a)
        (Finsupp.linearCombination 𝕜 (assocVec Tv) a')) η') := by
  have h₀ (i : c.E.hilbert.V × d.E.hilbert.V) (a' : c.E.hilbert.V × d.E.hilbert.V →₀ 𝕜) :
      f.E.hilbert.inner (assocGen Tw Tf i η) (Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a' η') =
        b.E.hilbert.inner η (b.representation (v.E.hilbert.inner (assocVec Tv i)
          (Finsupp.linearCombination 𝕜 (assocVec Tv) a')) η') := by
    induction a' using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_apply, HilbertModule.inner_zero_right]
    | add a₁ a₂ h₁ h₂ =>
      simp only [map_add, add_apply, HilbertModule.inner_add, h₁, h₂]
    | single j r =>
      simp only [Finsupp.linearCombination_single, smul_apply, HilbertModule.inner_smul, map_smul,
        assoc_inner_gen hw hf hv]
  induction a using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, zero_apply, HilbertModule.inner_zero_left, HilbertModule.inner_zero_right]
  | add a₁ a₂ h₁ h₂ =>
    simp only [map_add, add_apply, HilbertModule.inner_add_left, HilbertModule.inner_add, h₁, h₂]
  | single i r =>
    simp only [Finsupp.linearCombination_single, smul_apply, HilbertModule.inner_smul_left, map_smul,
      HilbertModule.inner_smul, h₀]

omit [CStarRing A] in
theorem assoc_norm_le (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (a : c.E.hilbert.V × d.E.hilbert.V →₀ 𝕜) :
    ‖Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a‖ ≤
      1 * ‖Finsupp.linearCombination 𝕜 (assocVec Tv) a‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η => ?_
  set X := Finsupp.linearCombination 𝕜 (assocVec Tv) a
  have hsq : ‖Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a η‖ ^ 2 ≤ (‖X‖ * ‖η‖) ^ 2 := by
    rw [← f.E.hilbert.inner_norm, assoc_inner_comb hw hf hv a a η η]
    calc ‖b.E.hilbert.inner η (b.representation (v.E.hilbert.inner X X) η)‖
        ≤ ‖η‖ * ‖b.representation (v.E.hilbert.inner X X) η‖ := b.E.hilbert.inner_bound _ _
      _ ≤ ‖η‖ * (‖b.representation (v.E.hilbert.inner X X)‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖η‖ * (‖v.E.hilbert.inner X X‖ * ‖η‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (b.representation_bound _) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖X‖ * ‖η‖) ^ 2 := by rw [v.E.hilbert.inner_norm]; ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

omit [CStarRing A] in
theorem assocMap_combination (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (a : c.E.hilbert.V × d.E.hilbert.V →₀ 𝕜) :
    assocMap Tw Tf Tv (Finsupp.linearCombination 𝕜 (assocVec Tv) a) =
      Finsupp.linearCombination 𝕜 (assocGen Tw Tf) a :=
  LinearMap.extendOfNorm_eq (denseRange_combination v.E.hilbert (assocVec Tv) hv.2.1)
    ⟨1, assoc_norm_le hw hf hv⟩ a

omit [CStarRing A] in
theorem assocMap_apply (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (e₁ : c.E.hilbert.V) (e₂ : d.E.hilbert.V) :
    assocMap Tw Tf Tv (Tv e₁ e₂) = (Tf e₁).comp (Tw e₂) := by
  have h := assocMap_combination hw hf hv (Finsupp.single (e₁, e₂) 1)
  simpa only [Finsupp.linearCombination_single, one_smul, assocVec, assocGen] using h

omit [CStarRing A] in
theorem assocMap_inner (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (x x' : v.E.hilbert.V) (η η' : b.E.hilbert.V) :
    f.E.hilbert.inner (assocMap Tw Tf Tv x η) (assocMap Tw Tf Tv x' η') =
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η') := by
  have hrep : Continuous b.representation :=
    AddMonoidHomClass.continuous_of_bound b.representation 1
      (fun r => (b.representation_bound r).trans_eq (one_mul _).symm)
  have hL : Continuous fun q : v.E.hilbert.V × v.E.hilbert.V =>
      f.E.hilbert.inner (assocMap Tw Tf Tv q.1 η) (assocMap Tw Tf Tv q.2 η') :=
    f.E.hilbert.continuous_pairing.comp
      ((((assocMap Tw Tf Tv).continuous.comp continuous_fst).clm_apply continuous_const).prodMk
        (((assocMap Tw Tf Tv).continuous.comp continuous_snd).clm_apply continuous_const))
  have hR : Continuous fun q : v.E.hilbert.V × v.E.hilbert.V =>
      b.E.hilbert.inner η (b.representation (v.E.hilbert.inner q.1 q.2) η') :=
    (b.E.hilbert.innerCLM η).continuous.comp
      ((hrep.comp v.E.hilbert.continuous_pairing).clm_apply continuous_const)
  exact (denseRange_combination v.E.hilbert (assocVec Tv) hv.2.1).induction_on₂
    (isClosed_eq hL hR) (fun a a' => by
      rw [assocMap_combination hw hf hv, assocMap_combination hw hf hv]
      exact assoc_inner_comb hw hf hv a a' η η') x x'

omit [CStarRing A] in
theorem assocMap_dense (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) :
    Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V =>
      assocMap Tw Tf Tv p.1 p.2) : Set f.E.hilbert.V) := by
  set S := Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V =>
    assocMap Tw Tf Tv p.1 p.2)
  have h₁ (e₁ : c.E.hilbert.V) (u : w.E.hilbert.V) : Tf e₁ u ∈ S.topologicalClosure := by
    refine mem_of_dense_span hw.2.1 (S.topologicalClosure.comap (Tf e₁).toLinearMap)
      (S.isClosed_topologicalClosure.preimage (Tf e₁).continuous) ?_ u
    rintro _ ⟨⟨e₂, η⟩, rfl⟩
    change Tf e₁ (Tw e₂ η) ∈ S.topologicalClosure
    have he : assocMap Tw Tf Tv (Tv e₁ e₂) η = Tf e₁ (Tw e₂ η) := by
      rw [assocMap_apply hw hf hv, comp_apply]
    rw [← he]
    exact S.le_topologicalClosure (Submodule.subset_span ⟨(Tv e₁ e₂, η), rfl⟩)
  intro x
  exact closure_minimal (Submodule.span_le.mpr (by
    rintro _ ⟨⟨e₁, u⟩, rfl⟩
    exact h₁ e₁ u)) S.isClosed_topologicalClosure (hf.2.1 x)

omit [CStarRing A] in
theorem assocMap_representation (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (a : A) (x : v.E.hilbert.V) (η : b.E.hilbert.V) :
    f.representation a (assocMap Tw Tf Tv x η) = assocMap Tw Tf Tv (v.representation a x) η := by
  have h : (f.representation a).comp
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V η).comp (assocMap Tw Tf Tv)) =
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V η).comp (assocMap Tw Tf Tv)).comp
        (v.representation a) := by
    apply ContinuousLinearMap.ext_on hv.2.1
    rintro _ ⟨⟨e₁, e₂⟩, rfl⟩
    change f.representation a (assocMap Tw Tf Tv (Tv e₁ e₂) η) =
      assocMap Tw Tf Tv (v.representation a (Tv e₁ e₂)) η
    rw [assocMap_apply hw hf hv, comp_apply, hf.2.2.1, hv.2.2.1, assocMap_apply hw hf hv,
      comp_apply]
  exact DFunLike.congr_fun h x

omit [CStarRing A] in
theorem assocMap_grading (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (x : v.E.hilbert.V) (η : b.E.hilbert.V) :
    f.grading.val (assocMap Tw Tf Tv x η) =
      assocMap Tw Tf Tv (v.grading.val x) (b.grading.val η) := by
  have h : f.grading.val.comp
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V η).comp (assocMap Tw Tf Tv)) =
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V (b.grading.val η)).comp
        (assocMap Tw Tf Tv)).comp v.grading.val := by
    apply ContinuousLinearMap.ext_on hv.2.1
    rintro _ ⟨⟨e₁, e₂⟩, rfl⟩
    change f.grading.val (assocMap Tw Tf Tv (Tv e₁ e₂) η) =
      assocMap Tw Tf Tv (v.grading.val (Tv e₁ e₂)) (b.grading.val η)
    rw [assocMap_apply hw hf hv, comp_apply, hf.2.2.2.1, hw.2.2.2.1, hv.2.2.2.1,
      assocMap_apply hw hf hv, comp_apply]
  exact DFunLike.congr_fun h x

omit [CStarRing A] in
theorem assocMap_act (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (g : G) (x : v.E.hilbert.V) (η : b.E.hilbert.V) :
    f.E.act g (assocMap Tw Tf Tv x η) =
      assocMap Tw Tf Tv (v.E.act g x) (b.E.act g η) := by
  have h : (f.E.act g).toLinearIsometry.toContinuousLinearMap.comp
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V η).comp (assocMap Tw Tf Tv)) =
      ((ContinuousLinearMap.apply 𝕜 f.E.hilbert.V (b.E.act g η)).comp
        (assocMap Tw Tf Tv)).comp (v.E.act g).toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hv.2.1
    rintro _ ⟨⟨e₁, e₂⟩, rfl⟩
    change f.E.act g (assocMap Tw Tf Tv (Tv e₁ e₂) η) =
      assocMap Tw Tf Tv (v.E.act g (Tv e₁ e₂)) (b.E.act g η)
    rw [assocMap_apply hw hf hv, comp_apply, hf.2.2.2.2.1, hw.2.2.2.2.1, hv.2.2.2.2.1,
      assocMap_apply hw hf hv, comp_apply]
  exact DFunLike.congr_fun h x

omit [CStarRing A] in
theorem assocMap_connection (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) (x : v.E.hilbert.V) :
    (assocMap Tw Tf Tv x).comp b.operator.val -
        f.operator.val.comp (assocMap Tw Tf Tv (v.grading.val x)) ∈
      b.E.hilbert.mixedCompactOperators f.E.hilbert := by
  let L : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V) :=
    ((ContinuousLinearMap.compL 𝕜 b.E.hilbert.V b.E.hilbert.V f.E.hilbert.V).flip
        b.operator.val).comp (assocMap Tw Tf Tv) -
      ((ContinuousLinearMap.compL 𝕜 b.E.hilbert.V f.E.hilbert.V f.E.hilbert.V
        f.operator.val).comp (assocMap Tw Tf Tv)).comp v.grading.val
  have hLx (y : v.E.hilbert.V) : L y = (assocMap Tw Tf Tv y).comp b.operator.val -
      f.operator.val.comp (assocMap Tw Tf Tv (v.grading.val y)) := rfl
  rw [← hLx]
  refine mem_of_dense_span hv.2.1
    ((b.E.hilbert.mixedCompactOperators f.E.hilbert).comap L.toLinearMap)
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) ?_ x
  rintro _ ⟨⟨e₁, e₂⟩, rfl⟩
  change L (Tv e₁ e₂) ∈ b.E.hilbert.mixedCompactOperators f.E.hilbert
  have he : L (Tv e₁ e₂) =
      (Tf e₁).comp ((Tw e₂).comp b.operator.val - w.operator.val.comp (Tw (d.grading.val e₂))) +
        ((Tf e₁).comp w.operator.val - f.operator.val.comp (Tf (c.grading.val e₁))).comp
          (Tw (d.grading.val e₂)) := by
    rw [hLx, hv.2.2.2.1, assocMap_apply hw hf hv, assocMap_apply hw hf hv]
    ext η
    simp only [sub_apply, add_apply, comp_apply, map_sub]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [he]
  refine add_mem (Uniqueness.comp_mem_mixedCompact (Tf e₁)
    (fun u r => productWith_right hf e₁ u r) (hw.2.2.2.2.2.1 e₂)) ?_
  refine comp_mem_mixedCompact_of_dense (Tw (d.grading.val e₂)) hw.2.1 ?_ (hf.2.2.2.2.2.1 e₁)
  rintro _ ⟨⟨e', η'⟩, rfl⟩
  refine ⟨b.representation (d.E.hilbert.inner (d.grading.val e₂) e') η', fun u => ?_⟩
  change w.E.hilbert.inner (Tw e' η') (Tw (d.grading.val e₂) u) = _
  rw [hw.1, b.representation_star _ η' u, d.E.hilbert.inner_star]

omit [CStarRing A] in
theorem exists_assocCreation (hw : ProductWith d b w Tw) (hf : ProductWith c w f Tf)
    (hv : ProductWith c d v Tv) :
    ∃ T : v.E.hilbert.V →L[𝕜] (b.E.hilbert.V →L[𝕜] f.E.hilbert.V),
      (∀ e₁ e₂ e₃, T (Tv e₁ e₂) e₃ = Tf e₁ (Tw e₂ e₃)) ∧
      (∀ x x' η η', f.E.hilbert.inner (T x η) (T x' η') =
        b.E.hilbert.inner η (b.representation (v.E.hilbert.inner x x') η')) ∧
      Dense (Submodule.span 𝕜 (Set.range fun p : v.E.hilbert.V × b.E.hilbert.V => T p.1 p.2) :
        Set f.E.hilbert.V) ∧
      (∀ a x η, f.representation a (T x η) = T (v.representation a x) η) ∧
      (∀ x η, f.grading.val (T x η) = T (v.grading.val x) (b.grading.val η)) ∧
      (∀ g x η, f.E.act g (T x η) = T (v.E.act g x) (b.E.act g η)) ∧
      (∀ x, (T x).comp b.operator.val - f.operator.val.comp (T (v.grading.val x)) ∈
        b.E.hilbert.mixedCompactOperators f.E.hilbert) :=
  ⟨assocMap Tw Tf Tv, fun e₁ e₂ e₃ => by rw [assocMap_apply hw hf hv, comp_apply],
    assocMap_inner hw hf hv, assocMap_dense hw hf hv, assocMap_representation hw hf hv,
    assocMap_grading hw hf hv, assocMap_act hw hf hv, assocMap_connection hw hf hv⟩

end Assoc

end Bost.KK.Associativity
