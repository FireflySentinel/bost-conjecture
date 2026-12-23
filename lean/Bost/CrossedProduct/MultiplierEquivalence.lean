module

public import Bost.CrossedProduct.ExteriorEquivalence
public import Mathlib.Analysis.CStarAlgebra.Multiplier

@[expose] public section

noncomputable section
open scoped MultiplierAlgebra

namespace Bost.CrossedProduct

variable {𝕜 G A : Type*} [RCLike 𝕜] [Group G]
variable [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [CompleteSpace A]
variable [NormedSpace 𝕜 A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [StarModule 𝕜 A]

def actionLinear (γ : IsometricAction 𝕜 G A) (g : G) : A →L[𝕜] A :=
  ({ toFun := γ g
     map_add' := map_add (γ g)
     map_smul' := γ.map_smul g
     norm_map' := γ.norm_apply g } : A →ₗᵢ[𝕜] A).toContinuousLinearMap

def conjugateLinear (γ : IsometricAction 𝕜 G A) (g : G) (T : A →L[𝕜] A) : A →L[𝕜] A :=
  (actionLinear γ g).comp (T.comp (actionLinear γ g⁻¹))

omit [StarRing A] [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [StarModule 𝕜 A] in
@[simp] theorem conjugateLinear_apply (γ : IsometricAction 𝕜 G A) (g : G) (T : A →L[𝕜] A) (x : A) :
    conjugateLinear γ g T x = γ g (T (γ g⁻¹ x)) := rfl

omit [StarRing A] [CStarRing A] [CompleteSpace A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [StarModule 𝕜 A] in
theorem action_inv_left (γ : IsometricAction 𝕜 G A) (g : G) (x : A) :
    γ g (γ g⁻¹ x) = x := by rw [← γ.mul_apply, mul_inv_cancel, γ.one_apply]

def multiplierActionAt (γ : IsometricAction 𝕜 G A) (g : G) (U : 𝓜(𝕜, A)) : 𝓜(𝕜, A) where
  fst := conjugateLinear γ g U.fst
  snd := conjugateLinear γ g U.snd
  central x y := by
    simp only [conjugateLinear_apply]
    calc
      γ g (U.snd (γ g⁻¹ x)) * y = γ g (U.snd (γ g⁻¹ x) * γ g⁻¹ y) := by
        rw [map_mul, action_inv_left]
      _ = γ g (γ g⁻¹ x * U.fst (γ g⁻¹ y)) := by rw [U.central]
      _ = _ := by rw [map_mul, action_inv_left]

omit [CompleteSpace A] [StarModule 𝕜 A] in
theorem multiplier_fst_injective : Function.Injective (fun U : 𝓜(𝕜, A) => U.fst) := by
  intro S T h
  apply DoubleCentralizer.ext
  refine Prod.ext h (ContinuousLinearMap.ext fun x => ?_)
  have hh (y : A) : (S.snd x - T.snd x) * y = 0 := by
    rw [sub_mul, S.central, T.central]
    exact sub_eq_zero.mpr (congrArg (fun L : A →L[𝕜] A => x * L y) h)
  have hn : ‖(S.snd x - T.snd x) * star (S.snd x - T.snd x)‖ =
      ‖S.snd x - T.snd x‖ * ‖S.snd x - T.snd x‖ := CStarRing.norm_self_mul_star
  rw [hh _, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp hn.symm))

omit [StarRing A] [CStarRing A] [CompleteSpace A] [StarModule 𝕜 A] in
@[simp] private theorem multiplierActionAt_fst (γ : IsometricAction 𝕜 G A) (g : G) (U : 𝓜(𝕜, A)) (x : A) :
    (multiplierActionAt γ g U).fst x = γ g (U.fst (γ g⁻¹ x)) := rfl

omit [CompleteSpace A] [StarModule 𝕜 A] in
theorem multiplierActionAt_one (γ : IsometricAction 𝕜 G A) (U : 𝓜(𝕜, A)) :
    multiplierActionAt γ 1 U = U := by
  apply multiplier_fst_injective
  ext x
  simp

omit [CompleteSpace A] [StarModule 𝕜 A] in
theorem multiplierActionAt_mul (γ : IsometricAction 𝕜 G A) (g h : G) (U : 𝓜(𝕜, A)) :
    multiplierActionAt γ (g * h) U = multiplierActionAt γ g (multiplierActionAt γ h U) := by
  apply multiplier_fst_injective
  ext x
  simp [γ.mul_apply, mul_inv_rev]

def multiplierRingActionAt (γ : IsometricAction 𝕜 G A) (g : G) : 𝓜(𝕜, A) ≃+* 𝓜(𝕜, A) where
  toFun := multiplierActionAt γ g
  invFun := multiplierActionAt γ g⁻¹
  left_inv U := by rw [← multiplierActionAt_mul, inv_mul_cancel, multiplierActionAt_one]
  right_inv U := by rw [← multiplierActionAt_mul, mul_inv_cancel, multiplierActionAt_one]
  map_add' S T := by
    apply multiplier_fst_injective
    ext x
    simp [DoubleCentralizer.add_fst]
  map_mul' S T := by
    apply multiplier_fst_injective
    ext x
    change γ g (S.fst (T.fst (γ g⁻¹ x))) =
      γ g (S.fst (γ g⁻¹ (γ g (T.fst (γ g⁻¹ x)))))
    have he (a : A) : γ g⁻¹ (γ g a) = a := by
      rw [← γ.mul_apply, inv_mul_cancel, γ.one_apply]
    rw [he]

omit [CompleteSpace A] [StarModule 𝕜 A] in
theorem norm_multiplierActionAt_le (γ : IsometricAction 𝕜 G A) (g : G) (U : 𝓜(𝕜, A)) :
    ‖multiplierActionAt γ g U‖ ≤ ‖U‖ := by
  rw [← DoubleCentralizer.norm_fst (multiplierActionAt γ g U), ← DoubleCentralizer.norm_fst U]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [multiplierActionAt_fst, γ.norm_apply] using U.fst.le_opNorm (γ g⁻¹ x)

def multiplierAction (γ : IsometricAction 𝕜 G A) : IsometricAction 𝕜 G 𝓜(𝕜, A) where
  toMonoidHom := {
    toFun := multiplierRingActionAt γ
    map_one' := RingEquiv.ext (multiplierActionAt_one γ)
    map_mul' g h := RingEquiv.ext (multiplierActionAt_mul γ g h) }
  norm_toMonoidHom g U := by
    change ‖multiplierActionAt γ g U‖ = ‖U‖
    refine le_antisymm (norm_multiplierActionAt_le γ g U) ?_
    simpa only [← multiplierActionAt_mul, inv_mul_cancel, multiplierActionAt_one] using
      norm_multiplierActionAt_le γ g⁻¹ (multiplierActionAt γ g U)
  smul_toMonoidHom g c U := by
    apply multiplier_fst_injective
    ext x
    change γ g (c • U.fst (γ g⁻¹ x)) = c • γ g (U.fst (γ g⁻¹ x))
    exact γ.map_smul g c _

@[simp] theorem multiplierAction_coe (γ : IsometricAction 𝕜 G A) (g : G) (a : A) :
    multiplierAction γ g (↑a : 𝓜(𝕜, A)) = ↑(γ g a) := by
  apply multiplier_fst_injective
  ext x
  change γ g (a * γ g⁻¹ x) = γ g a * x
  rw [map_mul, action_inv_left]

def multiplierEmbedding : A →ₙₐ[𝕜] 𝓜(𝕜, A) :=
  (DoubleCentralizer.coeHom (𝕜 := 𝕜) (A := A)).toNonUnitalAlgHom

omit [CompleteSpace A] in
theorem norm_multiplierEmbedding (a : A) : ‖multiplierEmbedding (𝕜 := 𝕜) a‖ = ‖a‖ := by
  rw [← DoubleCentralizer.norm_fst]
  change ‖ContinuousLinearMap.mul 𝕜 A a‖ = ‖a‖
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => norm_mul_le a x
  · by_cases h : a = 0
    · simp [h]
    have hn : 0 < ‖a‖ := norm_pos_iff.mpr h
    apply le_of_mul_le_mul_right _ hn
    calc
      ‖a‖ * ‖a‖ = ‖a * star a‖ := CStarRing.norm_self_mul_star.symm
      _ ≤ ‖ContinuousLinearMap.mul 𝕜 A a‖ * ‖a‖ := by
        simpa only [ContinuousLinearMap.mul_apply', norm_star] using
          (ContinuousLinearMap.mul 𝕜 A a).le_opNorm (star a)

omit [CompleteSpace A] in
theorem embedding_right_ideal (a : A) (U : 𝓜(𝕜, A)) :
    multiplierEmbedding (𝕜 := 𝕜) a * U ∈ Set.range (multiplierEmbedding (𝕜 := 𝕜) (A := A)) := by
  refine ⟨U.snd a, multiplier_fst_injective ?_⟩
  apply ContinuousLinearMap.ext
  intro b
  exact U.central a b

omit [CompleteSpace A] [StarModule 𝕜 A] in
private theorem multiplier_left_mul (U : 𝓜(𝕜, A)) (a b : A) : U.fst (a * b) = U.fst a * b := by
  have h (z : A) : z * (U.fst (a * b) - U.fst a * b) = 0 := by
    rw [mul_sub, ← U.central z (a * b), ← mul_assoc, U.central z a, mul_assoc, sub_self]
  let d := U.fst (a * b) - U.fst a * b
  have he : ‖star d * d‖ = ‖d‖ * ‖d‖ := CStarRing.norm_star_mul_self
  have hstar : star d * d = 0 := h (star d)
  rw [hstar, norm_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (mul_self_eq_zero.mp he.symm))

omit [CompleteSpace A] [StarModule 𝕜 A] in
private theorem embedding_mul_right (a : A) (U : 𝓜(𝕜, A)) :
    (↑(U.snd a) : 𝓜(𝕜, A)) = (↑a : 𝓜(𝕜, A)) * U := by
  apply multiplier_fst_injective
  exact ContinuousLinearMap.ext (U.central a)

omit [CompleteSpace A] [StarModule 𝕜 A] in
private theorem embedding_mul_left (a : A) (U : 𝓜(𝕜, A)) :
    (↑(U.fst a) : 𝓜(𝕜, A)) = U * (↑a : 𝓜(𝕜, A)) := by
  apply multiplier_fst_injective
  exact ContinuousLinearMap.ext fun b => (multiplier_left_mul U a b).symm

def ExteriorChange.ofMultiplierUnits {α : IsometricAction 𝕜 G 𝓜(𝕜, A)}
    {γ δ : IsometricAction 𝕜 G A} (u : G → 𝓜(𝕜, A)ˣ)
    (hu : ∀ g, ‖(u g : 𝓜(𝕜, A))‖ ≤ 1) (hv : ∀ g, ‖(↑(u g)⁻¹ : 𝓜(𝕜, A))‖ ≤ 1)
    (hc : ∀ g h, (u (g * h) : 𝓜(𝕜, A)) = (u g : 𝓜(𝕜, A)) * α g (u h : 𝓜(𝕜, A)))
    (hγ : ∀ g a, (↑(γ g a) : 𝓜(𝕜, A)) = α g (↑a : 𝓜(𝕜, A)))
    (hδ : ∀ g a, (↑(δ g a) : 𝓜(𝕜, A)) =
      (u g : 𝓜(𝕜, A)) * α g (↑a : 𝓜(𝕜, A)) * (↑(u g)⁻¹ : 𝓜(𝕜, A))) : ExteriorChange γ δ :=
  ExteriorChange.ofIdealUnits multiplierEmbedding (AddMonoidHomClass.isometry_of_norm _ norm_multiplierEmbedding)
    embedding_right_ideal u hu hv hc hγ hδ

section Cocycle

variable (γ : IsometricAction 𝕜 G A) (u : G → 𝓜(𝕜, A)ˣ)

def twistCoefficient (g : G) (a : A) : A := ((↑(u g)⁻¹ : 𝓜(𝕜, A))).snd ((↑(u g) : 𝓜(𝕜, A)).fst (γ g a))

@[simp] theorem coe_twistCoefficient (g : G) (a : A) :
    (↑(twistCoefficient γ u g a) : 𝓜(𝕜, A)) =
      (u g : 𝓜(𝕜, A)) * multiplierAction γ g (↑a : 𝓜(𝕜, A)) * (↑(u g)⁻¹ : 𝓜(𝕜, A)) := by
  rw [twistCoefficient, embedding_mul_right, embedding_mul_left, multiplierAction_coe]

variable (h₁ : u 1 = 1)
variable (hc : ∀ g h, u (g * h) = u g * Units.map (multiplierAction γ g).toMonoidHom (u h))

include h₁ in
@[simp] theorem twistCoefficient_one (a : A) : twistCoefficient γ u 1 a = a := by
  apply (AddMonoidHomClass.isometry_of_norm (multiplierEmbedding (𝕜 := 𝕜) (A := A)) norm_multiplierEmbedding).injective
  change (↑(twistCoefficient γ u 1 a) : 𝓜(𝕜, A)) = ↑a
  simp [h₁]

include hc in
theorem twistCoefficient_mulAction (g h : G) (a : A) :
    twistCoefficient γ u (g * h) a = twistCoefficient γ u g (twistCoefficient γ u h a) := by
  apply (AddMonoidHomClass.isometry_of_norm (multiplierEmbedding (𝕜 := 𝕜) (A := A)) norm_multiplierEmbedding).injective
  change (↑(twistCoefficient γ u (g * h) a) : 𝓜(𝕜, A)) = ↑(twistCoefficient γ u g (twistCoefficient γ u h a))
  simp only [coe_twistCoefficient, IsometricAction.mul_apply, hc, Units.val_mul, mul_inv_rev]
  change ((u g : 𝓜(𝕜, A)) * multiplierAction γ g (u h : 𝓜(𝕜, A))) *
      multiplierAction γ g (multiplierAction γ h (↑a : 𝓜(𝕜, A))) *
      (multiplierAction γ g (↑(u h)⁻¹ : 𝓜(𝕜, A)) * (↑(u g)⁻¹ : 𝓜(𝕜, A))) = _
  simp only [map_mul, mul_assoc]

omit [CompleteSpace A] in
theorem embedding_injective : Function.Injective (multiplierEmbedding (𝕜 := 𝕜) (A := A)) :=
  (AddMonoidHomClass.isometry_of_norm _ norm_multiplierEmbedding).injective

include h₁ hc in
def twistRingAt (g : G) : A ≃+* A where
  toFun := twistCoefficient γ u g
  invFun := twistCoefficient γ u g⁻¹
  left_inv a := by rw [← twistCoefficient_mulAction γ u hc, inv_mul_cancel, twistCoefficient_one γ u h₁]
  right_inv a := by rw [← twistCoefficient_mulAction γ u hc, mul_inv_cancel, twistCoefficient_one γ u h₁]
  map_add' a b := by
    apply embedding_injective (𝕜 := 𝕜)
    rw [map_add]
    change (↑(twistCoefficient γ u g (a + b)) : 𝓜(𝕜, A)) = ↑(twistCoefficient γ u g a) + ↑(twistCoefficient γ u g b)
    rw [coe_twistCoefficient, coe_twistCoefficient, coe_twistCoefficient]
    rw [show (↑(a + b) : 𝓜(𝕜, A)) = ↑a + ↑b from map_add (multiplierEmbedding (𝕜 := 𝕜)) a b]
    simp [mul_add, add_mul]
  map_mul' a b := by
    apply embedding_injective (𝕜 := 𝕜)
    rw [map_mul]
    change (↑(twistCoefficient γ u g (a * b)) : 𝓜(𝕜, A)) = ↑(twistCoefficient γ u g a) * ↑(twistCoefficient γ u g b)
    rw [coe_twistCoefficient, coe_twistCoefficient, coe_twistCoefficient]
    rw [show (↑(a * b) : 𝓜(𝕜, A)) = ↑a * ↑b from map_mul (multiplierEmbedding (𝕜 := 𝕜)) a b]
    simp [mul_assoc]

include h₁ hc in
def twistedAction (hu : ∀ g, ‖(u g : 𝓜(𝕜, A))‖ ≤ 1) (hv : ∀ g, ‖(↑(u g)⁻¹ : 𝓜(𝕜, A))‖ ≤ 1) :
    IsometricAction 𝕜 G A where
  toMonoidHom := {
    toFun := twistRingAt γ u h₁ hc
    map_one' := RingEquiv.ext (twistCoefficient_one γ u h₁)
    map_mul' g h := RingEquiv.ext (twistCoefficient_mulAction γ u hc g h) }
  norm_toMonoidHom g a := by
    change ‖twistCoefficient γ u g a‖ = ‖a‖
    have bound (g : G) (a : A) : ‖twistCoefficient γ u g a‖ ≤ ‖a‖ := by
      rw [← norm_multiplierEmbedding (𝕜 := 𝕜) (twistCoefficient γ u g a)]
      change ‖(↑(twistCoefficient γ u g a) : 𝓜(𝕜, A))‖ ≤ ‖a‖
      rw [coe_twistCoefficient, multiplierAction_coe]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hv g)).trans
        ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu g)).trans_eq
          ((norm_multiplierEmbedding (𝕜 := 𝕜) (γ g a)).trans (γ.norm_apply g a)))))
    refine le_antisymm (bound g a) ?_
    simpa only [← twistCoefficient_mulAction γ u hc, inv_mul_cancel, twistCoefficient_one γ u h₁] using
      bound g⁻¹ (twistCoefficient γ u g a)
  smul_toMonoidHom g c a := by
    change twistCoefficient γ u g (c • a) = c • twistCoefficient γ u g a
    unfold twistCoefficient
    simp [γ.map_smul]

def exteriorTwistedAction (hu : ∀ g, ‖(u g : 𝓜(𝕜, A))‖ ≤ 1)
    (hv : ∀ g, ‖(↑(u g)⁻¹ : 𝓜(𝕜, A))‖ ≤ 1) :
    ExteriorChange γ (twistedAction γ u h₁ hc hu hv) :=
  ExteriorChange.ofMultiplierUnits u hu hv (fun g h => congrArg Units.val (hc g h))
    (fun g a => (multiplierAction_coe γ g a).symm) (coe_twistCoefficient γ u)

end Cocycle

end Bost.CrossedProduct
