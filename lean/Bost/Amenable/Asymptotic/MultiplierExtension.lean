module

public import Bost.KK.Homomorphism
public import Bost.Analytic.HilbertModuleComplete
public import Bost.Amenable.Asymptotic.ModuleAction
public import Mathlib.Analysis.CStarAlgebra.ApproximateUnit

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

open Analytic Statement

variable {C D : Type*} [NonUnitalCStarAlgebra C] [NonUnitalCStarAlgebra D]
  [Fact (IsCStar ℂ C)] [Fact (IsCStar ℂ D)] (N : HilbertModule ℂ D) (π : C →⋆ₙₐ[ℂ] N.adjointable)

local notation "M" => selfHilbertModule (𝕜 := ℂ) (B := C)

local instance multiplierSelfAlgebra : CStarAlgebra (M).adjointable :=
  HilbertModule.complexAdjointable _

omit [Fact (IsCStar ℂ C)] in
theorem selfAdjointable_mul (T : (M).adjointable) (a b : C) :
    (show C from T.val (a * b)) = (show C from T.val a) * b := by
  refine (M).eq_of_inner_eq (y := T.val (a * b))
    (z := (show (M).V from (show C from T.val a) * b)) fun y => ?_
  have h1 := ((M).isAdjoint_star T).symm
  have h2 : (M).inner ((star T).val y) a = (M).inner y (T.val a) := h1 y a
  rw [← h1 y (show (M).V from a * b)]
  change star (show C from (star T).val y) * (a * b) =
    star (show C from y) * ((show C from T.val a) * b)
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * b) h2

omit [Fact (IsCStar ℂ C)] in
theorem selfAdjointable_star_mul (T : (M).adjointable) (a b : C) :
    star (show C from T.val a) * b = star a * (show C from (star T).val b) :=
  ((M).isAdjoint_star T).symm.symm a b

omit [Fact (IsCStar ℂ C)] [Fact (IsCStar ℂ D)] in
theorem exists_multiplierExtension
    (hπ : Dense (Submodule.span ℂ (range fun p : C × N.V => (π p.1).val p.2) : Set N.V)) :
    ∃ Φ : (M).adjointable →⋆ₐ[ℂ] N.adjointable,
      ∀ (T : (M).adjointable) (a : C), Φ T * π a = π (T.val a) := by
  let : PartialOrder C := CStarAlgebra.spectralOrder _
  let : StarOrderedRing C := CStarAlgebra.spectralOrderedRing _
  let l := CStarAlgebra.approximateUnit C
  have hl := CStarAlgebra.increasingApproximateUnit C
  have : l.NeBot := hl.neBot
  have hb : ∀ᶠ e in l, ‖e‖ ≤ 1 := by
    filter_upwards [hl.eventually_norm] with e he using he
  have hπc : Continuous π := AddMonoidHomClass.continuous_of_bound π 1 fun x =>
    (NonUnitalStarAlgHom.norm_apply_le π x).trans_eq (one_mul _).symm
  have hbound (T : (M).adjointable) {e : C} (he : ‖e‖ ≤ 1) (x : N.V) :
      ‖(π (T.val e)).val x‖ ≤ ‖T.val‖ * ‖x‖ := by
    refine ((π (T.val e)).val.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    refine (NonUnitalStarAlgHom.norm_apply_le π _).trans ?_
    exact (T.val.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hgen (T : (M).adjointable) (a : C) (z : N.V) :
      Tendsto (fun e => (π (T.val e)).val ((π a).val z)) l (𝓝 ((π (T.val a)).val z)) := by
    have h1 : Tendsto (fun e => (show C from T.val (e * a))) l (𝓝 (T.val a)) :=
      (T.val.continuous.tendsto a).comp (hl.tendsto_mul_right a)
    have h2 : Continuous fun c : C => (π c).val z :=
      ((ContinuousLinearMap.apply ℂ N.V z).continuous.comp
        (continuous_subtype_val.comp hπc))
    refine ((h2.tendsto _).comp h1).congr fun e => ?_
    change (π (T.val (e * a))).val z = (π (T.val e) * π a).val z
    rw [← map_mul]
    exact congrArg (fun c : C => (π c).val z) (selfAdjointable_mul T e a)
  have hconv (T : (M).adjointable) (x : N.V) :
      ∃ y, Tendsto (fun e => (π (T.val e)).val x) l (𝓝 y) := by
    refine CompleteSpace.complete (f := map (fun e => (π (T.val e)).val x) l) ?_
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    have hK : (0 : ℝ) < ‖T.val‖ + 1 := by positivity
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hπ x) (ε / (4 * (‖T.val‖ + 1)))
      (by positivity)
    have hspan (w : N.V)
        (hw : w ∈ Submodule.span ℂ (range fun p : C × N.V => (π p.1).val p.2)) :
        ∃ z, Tendsto (fun e => (π (T.val e)).val w) l (𝓝 z) := by
      induction hw using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨⟨a, z⟩, rfl⟩ := hv
        exact ⟨_, hgen T a z⟩
      | zero => exact ⟨0, by simp only [map_zero]; exact tendsto_const_nhds⟩
      | add v w _ _ hv hw =>
        obtain ⟨zv, hv⟩ := hv
        obtain ⟨zw, hw⟩ := hw
        exact ⟨zv + zw, by simpa only [map_add] using hv.add hw⟩
      | smul c v _ hv =>
        obtain ⟨zv, hv⟩ := hv
        exact ⟨c • zv, by simpa only [map_smul] using hv.const_smul c⟩
    obtain ⟨z, hz⟩ := hspan y hy
    have hS : {e | ‖e‖ ≤ 1 ∧ dist ((π (T.val e)).val y) z < ε / 4} ∈ l :=
      hb.and (Metric.tendsto_nhds.mp hz (ε / 4) (by positivity))
    refine ⟨_, image_mem_map hS, ?_⟩
    rintro _ ⟨e, ⟨he, hez⟩, rfl⟩ _ ⟨e', ⟨he', hez'⟩, rfl⟩
    have hsmall (f : C) (hf : ‖f‖ ≤ 1) : ‖(π (T.val f)).val (x - y)‖ ≤ ε / 4 := by
      refine (hbound T hf _).trans ?_
      rw [← dist_eq_norm]
      refine (mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)).trans ?_
      have h : ‖T.val‖ / (‖T.val‖ + 1) ≤ 1 := by
        rw [div_le_one hK]
        exact le_add_of_nonneg_right zero_le_one
      have e1 : ‖T.val‖ * (ε / (4 * (‖T.val‖ + 1))) = ‖T.val‖ / (‖T.val‖ + 1) * (ε / 4) := by
        field_simp
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) h
    have h1 := hsmall e he
    have h2 := hsmall e' he'
    rw [dist_eq_norm] at hez hez' ⊢
    have e2 : (π (T.val e)).val x - (π (T.val e')).val x =
        (π (T.val e)).val (x - y) + ((π (T.val e)).val y - z) -
          ((π (T.val e')).val y - z) - (π (T.val e')).val (x - y) := by
      rw [map_sub, map_sub]
      abel
    rw [e2]
    refine lt_of_le_of_lt ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) ?_
    linarith
  choose L hL using hconv
  have hLadd (T : (M).adjointable) (x y : N.V) : L T (x + y) = L T x + L T y :=
    tendsto_nhds_unique (hL T (x + y)) (by
      simpa only [map_add] using (hL T x).add (hL T y))
  have hLsmul (T : (M).adjointable) (c : ℂ) (x : N.V) : L T (c • x) = c • L T x :=
    tendsto_nhds_unique (hL T (c • x)) (by
      simpa only [map_smul] using (hL T x).const_smul c)
  have hLb (T : (M).adjointable) (x : N.V) : ‖L T x‖ ≤ ‖T.val‖ * ‖x‖ :=
    le_of_tendsto (hL T x).norm (hb.mono fun e he => hbound T he x)
  let Op (T : (M).adjointable) : N.V →L[ℂ] N.V :=
    LinearMap.mkContinuous
      { toFun := L T
        map_add' := hLadd T
        map_smul' := hLsmul T } ‖T.val‖ (hLb T)
  have hOpa (T : (M).adjointable) (a : C) (z : N.V) :
      Op T ((π a).val z) = (π (T.val a)).val z :=
    tendsto_nhds_unique (hL T _) (hgen T a z)
  have hext (A B : N.V →L[ℂ] N.V)
      (h : ∀ (a : C) (z : N.V), A ((π a).val z) = B ((π a).val z)) : A = B := by
    refine ContinuousLinearMap.ext_on hπ ?_
    rintro _ ⟨⟨a, z⟩, rfl⟩
    exact h a z
  have hadj (T : (M).adjointable) : N.IsAdjoint (Op T) (Op (star T)) := by
    have hgg (a b : C) (z w : N.V) :
        N.inner (Op T ((π a).val z)) ((π b).val w) =
          N.inner ((π a).val z) (Op (star T) ((π b).val w)) := by
      rw [hOpa, hOpa]
      have h1 (c : C) (u v : N.V) :
          N.inner ((π c).val u) v = N.inner u ((π (star c)).val v) := by
        rw [map_star]
        exact N.isAdjoint_star (π c) u v
      have h2 : star (show C from T.val a) * b = star a * (show C from (star T).val b) :=
        selfAdjointable_star_mul T a b
      have e1 : (π (star (show C from T.val a))).val ((π b).val w) =
          (π (star a)).val ((π ((star T).val b)).val w) := by
        change (π (star (show C from T.val a)) * π b).val w =
          (π (star a) * π ((star T).val b)).val w
        rw [← map_mul, ← map_mul]
        exact congrArg (fun c : C => (π c).val w) h2
      rw [h1, e1, ← h1]
    have hright (b : C) (w : N.V) (x : N.V) :
        N.inner (Op T x) ((π b).val w) = N.inner x (Op (star T) ((π b).val w)) := by
      have h : (fun x => N.inner (Op T x) ((π b).val w)) =
          fun x => N.inner x (Op (star T) ((π b).val w)) := by
        refine Continuous.ext_on hπ ((N.continuous_inner_left _).comp (Op T).continuous)
          (N.continuous_inner_left _) ?_
        intro v hv
        induction hv using Submodule.span_induction with
        | mem u hu =>
          obtain ⟨⟨a, z⟩, rfl⟩ := hu
          exact hgg a b z w
        | zero => simp only [map_zero, N.inner_zero_left]
        | add u v _ _ hu hv => simp only [map_add, N.inner_add_left, hu, hv]
        | smul c u _ hu => simp only [map_smul, N.inner_smul_left, hu]
      exact congrFun h x
    intro x y
    have h : (fun y => N.inner (Op T x) y) = fun y => N.inner x (Op (star T) y) := by
      have hc (u : N.V) : Continuous fun y : N.V => N.inner u y :=
        (N.continuous_inner_left u).star.congr fun y => N.inner_star y u
      refine Continuous.ext_on hπ (hc _) ((hc _).comp (Op (star T)).continuous) ?_
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨⟨b, w⟩, rfl⟩ := hu
        exact hright b w x
      | zero => simp only [map_zero, N.inner_zero_right]
      | add u v _ _ hu hv => simp only [map_add, N.inner_add, hu, hv]
      | smul c u _ hu => simp only [map_smul, N.inner_smul, hu]
    exact congrFun h y
  have hmem (T : (M).adjointable) : Op T ∈ N.adjointable := ⟨Op (star T), hadj T⟩
  let Φ (T : (M).adjointable) : N.adjointable := ⟨Op T, hmem T⟩
  have hΦa (T : (M).adjointable) (a : C) : Φ T * π a = π (T.val a) :=
    Subtype.ext (ContinuousLinearMap.ext fun z => hOpa T a z)
  have hΦ1 : Φ 1 = 1 := by
    refine Subtype.ext (hext (Op 1) (ContinuousLinearMap.id ℂ N.V) fun a z => ?_)
    rw [hOpa]
    rfl
  have hΦadd (S T : (M).adjointable) : Φ (S + T) = Φ S + Φ T := by
    refine Subtype.ext (hext (Op (S + T)) (Op S + Op T) fun a z => ?_)
    rw [add_apply, hOpa, hOpa, hOpa]
    change (π (S.val a + T.val a)).val z = _
    rw [map_add]
    rfl
  have hΦmul (S T : (M).adjointable) : Φ (S * T) = Φ S * Φ T := by
    refine Subtype.ext (hext (Op (S * T)) ((Op S).comp (Op T)) fun a z => ?_)
    rw [ContinuousLinearMap.comp_apply, hOpa, hOpa, hOpa]
    rfl
  have hΦsmul (c : ℂ) (T : (M).adjointable) : Φ (c • T) = c • Φ T := by
    refine Subtype.ext (hext (Op (c • T)) (c • Op T) fun a z => ?_)
    rw [smul_apply, hOpa, hOpa]
    change (π (c • T.val a)).val z = _
    rw [map_smul]
    rfl
  refine ⟨
    { toFun := Φ
      map_one' := hΦ1
      map_mul' := hΦmul
      map_zero' := by
        rw [← zero_smul ℂ (0 : (M).adjointable), hΦsmul, zero_smul]
      map_add' := hΦadd
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hΦsmul, hΦ1]
      map_star' := fun T => Subtype.ext
        ((hadj T).unique (N.isAdjoint_star (Φ T))) }, hΦa⟩

def selfLeftAdjointable (b : C) : (M).adjointable :=
  ⟨selfLeft (𝕜 := ℂ) b, ⟨selfLeft (𝕜 := ℂ) (star b), selfLeft_isAdjoint b⟩⟩

def selfLeftHom : C →⋆ₙₐ[ℂ] (M).adjointable where
  toFun := selfLeftAdjointable
  map_smul' c a := Subtype.ext (map_smul (selfLeft (𝕜 := ℂ) (B := C)) c a)
  map_zero' := Subtype.ext (map_zero (selfLeft (𝕜 := ℂ) (B := C)))
  map_add' a b := Subtype.ext (map_add (selfLeft (𝕜 := ℂ) (B := C)) a b)
  map_mul' a b := Subtype.ext (map_mul (selfLeft (𝕜 := ℂ) (B := C)) a b)
  map_star' a := Subtype.ext
    (((M).isAdjoint_star (selfLeftAdjointable a)).unique (selfLeft_isAdjoint a)).symm

omit [Fact (IsCStar ℂ C)] [Fact (IsCStar ℂ D)] in
theorem multiplierExtension_selfLeft
    (hπ : Dense (Submodule.span ℂ (range fun p : C × N.V => (π p.1).val p.2) : Set N.V))
    (Φ : (M).adjointable →⋆ₐ[ℂ] N.adjointable)
    (hΦ : ∀ (T : (M).adjointable) (a : C), Φ T * π a = π (T.val a)) (b : C) :
    Φ (selfLeftAdjointable b) = π b := by
  refine Subtype.ext (ContinuousLinearMap.ext_on hπ ?_)
  rintro _ ⟨⟨a, z⟩, rfl⟩
  change (Φ (selfLeftAdjointable b) * π a).val z = (π b * π a).val z
  rw [hΦ, ← map_mul]
  rfl

omit [Fact (IsCStar ℂ C)] [Fact (IsCStar ℂ D)] in
theorem mul_multiplierExtension (Φ : (M).adjointable →⋆ₐ[ℂ] N.adjointable)
    (hΦ : ∀ (T : (M).adjointable) (a : C), Φ T * π a = π (T.val a)) (T : (M).adjointable)
    (a : C) : π a * Φ T = π (star (show C from (star T).val (star a))) := by
  have h := congrArg star (hΦ (star T) (star a))
  rwa [star_mul, map_star π, map_star Φ, star_star, star_star, ← map_star π] at h

omit [Fact (IsCStar ℂ C)] [Fact (IsCStar ℂ D)] in
theorem translate_multiplierExtension {G : Type*} [Group G]
    {β : IsometricAction ℂ G D} (E : EquivariantHilbertModule β) (α : IsometricAction ℂ G C)
    [α.PreservesStar] (ρ : C →⋆ₙₐ[ℂ] E.hilbert.adjointable)
    (hρ : ∀ g a, E.translate g (ρ a) = ρ (α g a))
    (hπ : Dense (Submodule.span ℂ (range fun p : C × E.hilbert.V => (ρ p.1).val p.2) :
      Set E.hilbert.V))
    (Φ : (M).adjointable →⋆ₐ[ℂ] E.hilbert.adjointable)
    (hΦ : ∀ (T : (M).adjointable) (a : C), Φ T * ρ a = ρ (T.val a)) (g : G)
    (T : (M).adjointable) :
    E.translate g (Φ T) = Φ ((selfEquivariantModule α).translate g T) := by
  have key : ∀ a : C, E.translate g (Φ T) * ρ a =
      Φ ((selfEquivariantModule α).translate g T) * ρ a := by
    intro a
    have e : ρ a = E.translate g (ρ (α g⁻¹ a)) := by
      rw [hρ]
      have h := DFunLike.congr_fun (map_mul α.toMonoidHom g g⁻¹) a
      rw [mul_inv_cancel, map_one] at h
      exact congrArg ρ h
    conv_lhs => rw [e]
    have e2 : E.translate g (Φ T) * E.translate g (ρ (α g⁻¹ a)) =
        E.translate g (Φ T * ρ (α g⁻¹ a)) :=
      (map_mul (multiplierAction E g) _ _).symm
    rw [e2, hΦ, hρ, hΦ]
    rfl
  refine Subtype.ext (ContinuousLinearMap.ext_on hπ ?_)
  rintro _ ⟨⟨a, z⟩, rfl⟩
  exact congrArg (fun X : E.hilbert.adjointable => X.val z) (key a)

end Bost.Asymptotic
