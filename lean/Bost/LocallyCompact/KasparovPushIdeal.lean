module

public import Bost.KK.Homomorphism
public import Bost.LocallyCompact.KasparovSeparableCycle

@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
open scoped Classical

namespace Bost.Analytic.CoefficientIdeal

open KK Statement

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G]
  {B C : Type u}
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B]
  [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [NormedSpace 𝕜 C] [StarRing C] [CStarRing C]
  [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (f : B →⋆ₙₐ[𝕜] C)

def vectors : Submodule 𝕜 C :=
  (Submodule.span 𝕜 (range fun p : B × C => f p.1 * p.2)).topologicalClosure

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem closed : IsClosed (vectors f : Set C) := Submodule.isClosed_topologicalClosure _

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] in
theorem product (b : B) (a : C) : f b * a ∈ vectors f :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(b,a),rfl⟩)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [CStarRing C] [StarModule 𝕜 C] [CompleteSpace C] in
theorem mul_right (x : vectors f) (a : C) : x.val * a ∈ vectors f := by
  let L := (ContinuousLinearMap.mul 𝕜 C).flip a
  have h : Submodule.span 𝕜 (range fun p : B × C => f p.1 * p.2) ≤
      (vectors f).comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,z⟩,rfl⟩
    change f b * z * a ∈ vectors f
    rw [mul_assoc]
    exact product f b _
  exact closure_minimal (fun _ hx => h hx) ((closed f).preimage L.continuous) x.property

def right : C →ₗ[𝕜] vectors f →ₗ[𝕜] vectors f where
  toFun a := (((ContinuousLinearMap.mul 𝕜 C).flip a).toLinearMap.comp
    (vectors f).subtype).codRestrict (vectors f) (fun x => mul_right f x a)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_smul_comm _ _ _)

abbrev hilbert : HilbertModule 𝕜 C where
  V := vectors f
  complete := (closed f).completeSpace_coe
  right := (right f).mkContinuous₂ 1 (fun a x => by
    rw [one_mul,mul_comm ‖a‖]
    exact norm_mul_le x.val a)
  right_mul _ _ _ := Subtype.ext (mul_assoc _ _ _).symm
  right_bound a x := (norm_mul_le x.val a).trans_eq (mul_comm _ _)
  inner x y := star x.val * y.val
  inner_add _ _ _ := mul_add _ _ _
  inner_smul _ _ _ := mul_smul_comm _ _ _
  inner_right _ _ _ := (mul_assoc _ _ _).symm
  inner_star x y := by rw [star_mul,star_star]
  inner_positive x := ⟨x.val,rfl⟩
  inner_norm x := by change ‖star x.val * x.val‖ = ‖x.val‖ ^ 2; rw [CStarRing.norm_star_mul_self,pow_two]
  inner_bound x y := (norm_mul_le _ _).trans_eq (congrArg (· * ‖y.val‖) (norm_star x.val))

variable [Fact (IsCStar 𝕜 C)]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] in
theorem mem (b : B) : f b ∈ vectors f :=
  closure_minimal (fun _ h => by obtain ⟨z,rfl⟩ := h; exact product f b z) (closed f)
    ((selfHilbertModule (𝕜 := 𝕜) (B := C)).right_closure Fact.out (f b))

theorem continuous : Continuous f :=
  AddMonoidHomClass.continuous_of_bound f 1 fun b => by
    rw [one_mul]
    exact RealCStar.norm_map_le Fact.out f b

theorem countable [SeparableSpace B] : (hilbert f).CountablyGenerated := by
  let u := fun n => (⟨f (denseSeq B n),mem f _⟩ : vectors f)
  let S : Set (vectors f) := {z | ∃ n a, (hilbert f).right a (u n) = z}
  let T := Submodule.span 𝕜 S
  refine ⟨u,fun y => ?_⟩
  change (y : vectors f) ∈ closure (T : Set (vectors f))
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have hi : Subtype.val '' (T : Set (vectors f)) =
      (Submodule.span 𝕜 (Subtype.val '' S) : Set C) := by
    change ((Submodule.span 𝕜 S).map (vectors f).subtype : Set C) = _
    rw [Submodule.map_span]
    rfl
  rw [hi]
  let U := Submodule.span 𝕜 (Subtype.val '' S)
  have h : Submodule.span 𝕜 (range fun p : B × C => f p.1 * p.2) ≤ U.topologicalClosure := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,a⟩,rfl⟩
    apply map_mem_closure (f := fun z => f z * a) ((continuous f).mul continuous_const)
      (denseRange_denseSeq B b)
    rintro _ ⟨n,rfl⟩
    exact Submodule.subset_span ⟨_,⟨n,a,rfl⟩,rfl⟩
  exact closure_minimal (fun _ hz => h hz) (Submodule.isClosed_topologicalClosure _) y.property

def left : B →ₙₐ[𝕜] (vectors f →L[𝕜] vectors f) where
  toFun b := ((ContinuousLinearMap.mul 𝕜 C (f b)).comp (vectors f).subtypeL).codRestrict
    (vectors f) (fun x => product f b x.val)
  map_add' x y := ContinuousLinearMap.ext fun z => Subtype.ext (by
    change f (x+y) * z.val = f x * z.val + f y * z.val
    rw [map_add,add_mul])
  map_zero' := ContinuousLinearMap.ext fun z => Subtype.ext (by
    change f 0 * z.val = 0
    rw [map_zero,zero_mul])
  map_mul' x y := ContinuousLinearMap.ext fun z => Subtype.ext (by
    change f (x*y) * z.val = f x * (f y * z.val)
    rw [map_mul,mul_assoc])
  map_smul' a x := ContinuousLinearMap.ext fun z => Subtype.ext (by
    change f (a • x) * z.val = a • (f x * z.val)
    rw [map_smul,smul_mul_assoc])

theorem left_bound (b : B) : ‖left f b‖ ≤ ‖b‖ :=
  (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (f b)) fun x => norm_mul_le (f b) x.val).trans
    (RealCStar.norm_map_le Fact.out f b)

theorem left_compact [Fact (IsCStar 𝕜 B)] (b : B) :
    left f b ∈ (hilbert f).compactOperators := by
  let K := (hilbert f).compactOperators
  let L : B →ₗ[𝕜] (vectors f →L[𝕜] vectors f) :=
    { toFun := left f, map_add' := map_add (left f), map_smul' := map_smul (left f) }
  have h : Submodule.span 𝕜 (range fun p : B × B => p.1 * star p.2) ≤
      K.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨x,y⟩,rfl⟩
    let u := (⟨f x,mem f _⟩ : vectors f)
    let v := (⟨f y,mem f _⟩ : vectors f)
    have he : left f (x * star y) = (hilbert f).rankOne u v := by
      apply ContinuousLinearMap.ext
      intro z
      apply Subtype.ext
      change f (x * star y) * z.val = f x * (star (f y) * z.val)
      rw [map_mul,map_star,mul_assoc]
    change left f (x * star y) ∈ K
    rw [he]
    exact (hilbert f).rankOne_mem_compact u v
  exact closure_minimal (fun _ hz => h hz) ((hilbert f).isClosed_compactOperators.preimage
    (AddMonoidHomClass.continuous_of_bound (left f) 1 fun a => by rw [one_mul]; exact left_bound f a))
    (closure_mono (by
      rintro _ ⟨d,rfl⟩
      exact Submodule.subset_span ⟨(b,star d),by simp⟩)
      ((selfHilbertModule (𝕜 := 𝕜) (B := B)).right_closure Fact.out b))

variable (he : ∀ g b, f (β g b) = γ g (f b))

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [CStarRing C] [StarModule 𝕜 C] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C]
    [Fact (IsCStar 𝕜 C)] in
include he in
theorem act_mem (g : G) (x : vectors f) : γ g x.val ∈ vectors f := by
  let L : C →ₗ[𝕜] C := { toFun := γ g, map_add' := map_add (γ g), map_smul' := γ.map_smul g }
  have h : Submodule.span 𝕜 (range fun p : B × C => f p.1 * p.2) ≤
      (vectors f).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,z⟩,rfl⟩
    change γ g (f b * z) ∈ vectors f
    rw [map_mul,← he]
    exact product f _ _
  exact closure_minimal (fun _ hx => h hx) ((closed f).preimage (γ.continuous g)) x.property

abbrev equivariant [γ.PreservesStar] : EquivariantHilbertModule γ where
  hilbert := hilbert f
  act g :=
    { toLinearEquiv :=
        { toFun := fun x => ⟨γ g x.val,act_mem f he g x⟩
          invFun := fun x => ⟨γ g⁻¹ x.val,act_mem f he g⁻¹ x⟩
          left_inv := fun x => Subtype.ext (show γ g⁻¹ (γ g x.val) = x.val by
            rw [← γ.mul_apply,inv_mul_cancel,γ.one_apply])
          right_inv := fun x => Subtype.ext (show γ g (γ g⁻¹ x.val) = x.val by
            rw [← γ.mul_apply,mul_inv_cancel,γ.one_apply])
          map_add' := fun x y => Subtype.ext (map_add (γ g) x.val y.val)
          map_smul' := fun r x => Subtype.ext (γ.map_smul g r x.val) }
      norm_map' := fun x => γ.norm_apply g x.val }
  act_one x := Subtype.ext (γ.one_apply x.val)
  act_mul g h x := Subtype.ext (γ.mul_apply g h x.val)
  act_right g x a := Subtype.ext (map_mul (γ g) x.val a)
  act_inner g x y := by
    change star (γ g x.val) * γ g y.val = γ g (star x.val * y.val)
    rw [map_mul,IsometricAction.PreservesStar.map_star]

variable [SeparableSpace B] [Fact (IsCStar 𝕜 B)] [γ.PreservesStar]

def cycle : KasparovCycle β γ where
  E := equivariant f he
  countablyGenerated := countable f
  grading := 1
  grading_star := by simp
  grading_square := mul_one _
  grading_equivariant g := by
    apply Subtype.ext
    exact ContinuousLinearMap.ext ((equivariant f he).act_inv g)
  representation := left f
  representation_star b := by
    intro x y
    change star (f b * x.val) * y.val = star x.val * (f (star b) * y.val)
    rw [star_mul,mul_assoc,map_star]
  representation_bound := left_bound f
  representation_even b := by
    change 1 * left f b = left f b * 1
    rw [one_mul,mul_one]
  representation_equivariant g b := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change γ g (f b * γ g⁻¹ x.val) = f (β g b) * x.val
    rw [map_mul, he, ← γ.mul_apply,mul_inv_cancel,γ.one_apply]
  operator := 0
  operator_odd := by simp
  compact_commutator b := by
    change ((0 : vectors f →L[𝕜] vectors f) * left f b - left f b * 0) ∈ _
    erw [zero_mul,mul_zero,sub_zero]
    exact Submodule.zero_mem _
  compact_square b := by
    change ((0 : vectors f →L[𝕜] vectors f) * 0 - 1) * left f b ∈ _
    have h : ((0 : vectors f →L[𝕜] vectors f) * 0 - 1) * left f b = -left f b := by
      apply ContinuousLinearMap.ext
      intro z
      change (0 : vectors f) - left f b z = -(left f b z)
      exact zero_sub _
    exact h.symm ▸ (show -left f b ∈ (hilbert f).compactOperators from
      Submodule.neg_mem _ (left_compact f b))
  compact_adjoint b := by
    rw [star_zero]
    change ((0 : vectors f →L[𝕜] vectors f) - 0) * left f b ∈ _
    erw [sub_zero,zero_mul]
    exact Submodule.zero_mem _
  compact_equivariance g b := by
    change ((equivariant f he).translateMap g 0 - 0) * (show (equivariant f he).hilbert.V →L[𝕜]
      (equivariant f he).hilbert.V from left f b) ∈ _
    erw [map_zero,sub_zero,zero_mul]
    exact Submodule.zero_mem _

theorem strong [TopologicalSpace G] [h : γ.StronglyContinuous] :
    (cycle f he).E.StronglyContinuous :=
  ⟨fun x => (h.continuous_orbit x.val).subtype_mk _⟩

end Bost.Analytic.CoefficientIdeal
