module

public import Bost.Statement.Algebra
public import Bost.KK.Relations
public import Bost.KK.RealCStar

@[expose] public section

noncomputable section
open TopologicalSpace

namespace Bost.Analytic

section SelfModule

variable {𝕜 G B : Type*} [RCLike 𝕜] [Group G] [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [StarModule 𝕜 B] [CompleteSpace B]

abbrev selfHilbertModule : HilbertModule 𝕜 B where
  V := B
  normedGroup := inferInstance
  normedSpace := inferInstance
  complete := inferInstance
  right := (ContinuousLinearMap.mul 𝕜 B).flip
  right_mul b c x := (mul_assoc x b c).symm
  right_bound b x := by
    change ‖x * b‖ ≤ ‖b‖ * ‖x‖
    rw [mul_comm]
    exact norm_mul_le _ _
  inner x y := star x * y
  inner_add x y z := mul_add _ _ _
  inner_smul r x y := mul_smul_comm _ _ _
  inner_right x y b := (mul_assoc _ _ _).symm
  inner_star x y := by rw [star_mul, star_star]
  inner_positive x := ⟨x, rfl⟩
  inner_norm x := by rw [CStarRing.norm_star_mul_self, pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y‖) (norm_star x))

def selfLeft : B →ₙₐ[𝕜] (B →L[𝕜] B) where
  toFun := ContinuousLinearMap.mul 𝕜 B
  map_zero' := map_zero (ContinuousLinearMap.mul 𝕜 B)
  map_add' := map_add (ContinuousLinearMap.mul 𝕜 B)
  map_smul' := map_smul (ContinuousLinearMap.mul 𝕜 B)
  map_mul' x y := ContinuousLinearMap.ext fun z => mul_assoc x y z

omit [StarRing B] [CStarRing B] [StarModule 𝕜 B] [CompleteSpace B] in
theorem selfLeft_apply (b x : B) : selfLeft (𝕜 := 𝕜) b x = b * x := rfl

omit [StarModule 𝕜 B] in
theorem selfLeft_isAdjoint (b : B) :
    (selfHilbertModule (𝕜 := 𝕜) (B := B)).IsAdjoint (selfLeft b) (selfLeft (star b)) := by
  intro x y
  change star (b * x) * y = star x * (star b * y)
  rw [star_mul, mul_assoc]

omit [StarModule 𝕜 B] in
theorem self_rankOne (x y : B) :
    (selfHilbertModule (𝕜 := 𝕜) (B := B)).rankOne x y = selfLeft (x * star y) := by
  apply ContinuousLinearMap.ext
  intro z
  change x * (star y * z) = x * star y * z
  rw [mul_assoc]

omit [StarModule 𝕜 B] in
theorem selfLeft_mem_compact {b : B}
    (hb : b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B)) :
    selfLeft (𝕜 := 𝕜) b ∈ (selfHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators := by
  let L : B →L[𝕜] (B →L[𝕜] B) := ContinuousLinearMap.mul 𝕜 B
  let K := (selfHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators
  have hspan : Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) ≤
      K.comap (L : B →ₗ[𝕜] (B →L[𝕜] B)) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    change selfLeft (𝕜 := 𝕜) (x * star y) ∈ K
    rw [← self_rankOne]
    exact (selfHilbertModule (𝕜 := 𝕜) (B := B)).rankOne_mem_compact x y
  have hclosed : IsClosed ((L : B → (B →L[𝕜] B)) ⁻¹' (K : Set (B →L[𝕜] B))) :=
    (selfHilbertModule (𝕜 := 𝕜) (B := B)).isClosed_compactOperators.preimage L.continuous
  exact closure_minimal (fun z hz => hspan hz) hclosed hb

omit [StarModule 𝕜 B] in
theorem self_countablyGenerated [SeparableSpace B]
    (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B)) :
    (selfHilbertModule (𝕜 := 𝕜) (B := B)).CountablyGenerated := by
  refine ⟨denseSeq B, fun y => ?_⟩
  let T := Submodule.span 𝕜
    {z : B | ∃ n b, (selfHilbertModule (𝕜 := 𝕜) (B := B)).right b (denseSeq B n) = z}
  have hR : Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) ≤ T.topologicalClosure := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, z⟩, rfl⟩
    rw [Submodule.topologicalClosure_coe]
    have hx : x ∈ closure (Set.range (denseSeq B)) := denseRange_denseSeq B x
    refine map_mem_closure (f := fun u : B => u * star z) (continuous_id.mul continuous_const) hx ?_
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n, star z, rfl⟩
  have h := closure_mono (show (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B) ⊆
      (T.topologicalClosure : Set B) from hR) (hB y)
  rwa [Submodule.topologicalClosure_coe, closure_closure] at h

variable (β : IsometricAction 𝕜 G B) [β.PreservesStar]

abbrev selfEquivariantModule : EquivariantHilbertModule β where
  hilbert := selfHilbertModule
  act g :=
    { toLinearEquiv :=
        { (β g).toAddEquiv with map_smul' := β.map_smul g }
      norm_map' := β.norm_apply g }
  act_one := β.one_apply
  act_mul := β.mul_apply
  act_right g x b := map_mul (β g) x b
  act_inner g x y := by
    change star (β g x) * β g y = β g (star x * y)
    rw [map_mul, IsometricAction.PreservesStar.map_star]

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
    {α : IsometricAction 𝕜 G A} (φ : A →⋆ₙₐ[𝕜] B)
    (hn : ∀ a, ‖φ a‖ ≤ ‖a‖) (he : ∀ g a, φ (α g a) = β g (φ a)) [SeparableSpace B]
    (hB : ∀ b : B, b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B))

def selfHomomorphismCycle : KasparovCycle α β where
  E := selfEquivariantModule β
  countablyGenerated := self_countablyGenerated hB
  grading := 1
  grading_star := by simp
  grading_square := mul_one _
  grading_equivariant g := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    exact (selfEquivariantModule β).act_inv g x
  representation := selfLeft.comp φ.toNonUnitalAlgHom
  representation_star a := by
    change (selfHilbertModule (𝕜 := 𝕜) (B := B)).IsAdjoint (selfLeft (φ a)) (selfLeft (φ (star a)))
    rw [map_star]
    exact selfLeft_isAdjoint (φ a)
  representation_bound a := by
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (φ a)) ?_).trans (hn a)
    intro x
    exact norm_mul_le (φ a) x
  representation_even a := by
    change 1 * selfLeft (φ a) = selfLeft (φ a) * 1
    rw [one_mul, mul_one]
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    change β g (φ a * β g⁻¹ x) = φ (α g a) * x
    rw [map_mul, he, ← β.mul_apply, mul_inv_cancel, β.one_apply]
  operator := 0
  operator_odd := by simp
  compact_commutator a := by
    change ((0 : B →L[𝕜] B) * selfLeft (φ a) - selfLeft (φ a) * 0) ∈ _
    simpa only [zero_mul, mul_zero, sub_zero] using
      (selfHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem
  compact_square a := by
    change ((0 : B →L[𝕜] B) * 0 - 1) * selfLeft (φ a) ∈ _
    rw [zero_mul, zero_sub, neg_mul, one_mul]
    exact Submodule.neg_mem _ (selfLeft_mem_compact (hB (φ a)))
  compact_adjoint a := by
    rw [star_zero]
    change ((0 : B →L[𝕜] B) - 0) * selfLeft (φ a) ∈ _
    rw [sub_zero, zero_mul]
    exact (selfHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem
  compact_equivariance g a := by
    change ((selfEquivariantModule β).translateMap g 0 - 0) * selfLeft (φ a) ∈ _
    rw [map_zero, sub_zero, zero_mul]
    exact (selfHilbertModule (𝕜 := 𝕜) (B := B)).compactOperators.zero_mem

omit [CStarRing A] in
theorem selfHomomorphismCycle_isHomomorphismCycle :
    KasparovCycle.IsHomomorphismCycle φ (selfHomomorphismCycle β φ hn he hB) :=
  ⟨ContinuousLinearMap.id 𝕜 B, Function.surjective_id, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, rfl, rfl⟩

variable [TopologicalSpace G] [α.StronglyContinuous] [β.StronglyContinuous]

def continuousSelfHomomorphismCycle : ContinuousKasparovCycle α β where
  toKasparovCycle := selfHomomorphismCycle β φ hn he hB
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := ⟨fun x => by
    let y : B := x
    exact IsometricAction.StronglyContinuous.continuous_orbit (α := β) y⟩
  continuous_equivariance_defect a := by
    let c := selfHomomorphismCycle β φ hn he hB
    change Continuous fun g : G => (c.E.translateMap g 0 - 0) * c.representation a
    simp only [map_zero, sub_zero, zero_mul]
    exact continuous_const

end SelfModule

end Bost.Analytic


namespace Bost.KK.RealCStar

open Statement

variable {𝕜 : Type} [RCLike 𝕜] {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]

theorem starModule_real_of_tower (𝕜 : Type) [RCLike 𝕜] {E : Type*} [AddCommGroup E] [StarAddMonoid E]
    [Module 𝕜 E] [StarModule 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] : StarModule ℝ E := ⟨fun r x => by
  rw [← smul_one_smul 𝕜 r x, star_smul, star_trivial r, ← smul_one_smul 𝕜 r (star x)]
  congr 1
  rw [RCLike.real_smul_eq_coe_mul, mul_one, RCLike.star_def, RCLike.conj_ofReal]⟩

theorem mem_closure_span_mul_star_rclike (h : IsCStar 𝕜 B) (b : B) :
    b ∈ closure (Submodule.span 𝕜 (Set.range fun p : B × B => p.1 * star p.2) : Set B) := by
  have : StarModule ℝ B := starModule_real_of_tower 𝕜
  exact closure_mono (Submodule.span_le_restrictScalars ℝ 𝕜 _)
    (mem_closure_span_mul_star (isCStar_real (𝕜 := 𝕜) h) b)

end Bost.KK.RealCStar

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

theorem exists_homomorphismCycle {A B : GAlgebra.{u} 𝕜 G} [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] [B.action.PreservesStar] [SeparableSpace B.carrier]
    (hB : IsCStar 𝕜 B.carrier) (φ : A.carrier →⋆ₙₐ[𝕜] B.carrier) (hn : ∀ a, ‖φ a‖ ≤ ‖a‖)
    (he : ∀ g a, φ (A.action g a) = B.action g (φ a)) :
    ∃ c : GAlgebra.Cycle.{u, v, u} A B, KasparovCycle.IsHomomorphismCycle φ c.toKasparovCycle :=
  ⟨continuousSelfHomomorphismCycle B.action φ hn he (RealCStar.mem_closure_span_mul_star_rclike hB),
    selfHomomorphismCycle_isHomomorphismCycle B.action φ hn he
      (RealCStar.mem_closure_span_mul_star_rclike hB)⟩

end Bost.KK
