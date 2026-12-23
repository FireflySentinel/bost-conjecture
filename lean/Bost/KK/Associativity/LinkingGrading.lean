module

public import Bost.KK.Associativity.LinkingData

@[expose] public noncomputable section

namespace Bost.KK.Associativity

open Bost.Analytic Bost.KK.Group Bost.KK.Uniqueness Bost.KK.Existence Bost.KK.RealCStar Bost.Statement
  ContinuousLinearMap TopologicalSpace

variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G] {A B C D : Type*}
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [NonUnitalNormedRing D] [StarRing D] [CStarRing D] [NormedSpace 𝕜 D] [StarModule 𝕜 D]
  [IsScalarTower 𝕜 D D] [SMulCommClass 𝕜 D D] [CompleteSpace D] [Fact (IsCStar 𝕜 D)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  {δ : IsometricAction 𝕜 G D}

universe w

namespace SkandalisLinkingInput

variable {c : Bost.KK.Uniqueness.Cyc.{w} α β} {d : Bost.KK.Uniqueness.Cyc.{w} β γ} {b : Bost.KK.Uniqueness.Cyc.{w} γ δ}
    {v : Bost.KK.Uniqueness.Cyc.{w} α γ} {w : Bost.KK.Uniqueness.Cyc.{w} β δ} {f : Bost.KK.Uniqueness.Cyc.{w} α δ}
  (I : SkandalisLinkingInput c d b v w f)


local notation "M" => f.E.hilbert
local notation "N" => w.E.hilbert
local notation "P" => b.E.hilbert
local notation "H" => sumModule (sumModule M N) P
local notation "diag" => diag3 M N P


omit [CStarRing A] in
theorem Γ_square : I.Γ*I.Γ=1 := by
  unfold Γ
  simp only [diag3_mul,f.grading_square,w.grading_square,b.grading_square,diag3_one]

omit [CStarRing A] in
theorem e₀_square : I.e₀*I.e₀=I.e₀ := by unfold e₀; simp only [diag3_mul,one_mul,zero_mul]

omit [CStarRing A] in
theorem e₀_Γ_commute : Commute I.e₀ I.Γ := by
  unfold e₀ Γ
  change diag 1 0 0*diag f.grading w.grading b.grading=diag f.grading w.grading b.grading*diag 1 0 0
  simp only [diag3_mul,one_mul,mul_one,zero_mul,mul_zero]

omit [CStarRing A] in
theorem e₀_X_commute : Commute I.e₀ I.X := by
  unfold e₀ X
  change diag 1 0 0*diag (I.ampC c.operator) 0 0=diag (I.ampC c.operator) 0 0*diag 1 0 0
  simp only [diag3_mul,one_mul,mul_one,mul_zero]

omit [CStarRing A] in
theorem e₀_Y_commute : Commute I.e₀ I.Y := by
  unfold e₀ Y
  change diag 1 0 0*diag (I.ampV v.operator) (I.ampD d.operator) 0=
    diag (I.ampV v.operator) (I.ampD d.operator) 0*diag 1 0 0
  simp only [diag3_mul,one_mul,mul_one,zero_mul,mul_zero]

omit [CStarRing A] in
theorem e₀_Z_commute : Commute I.e₀ I.Z := by
  unfold e₀ Z
  change diag 1 0 0*diag f.operator w.operator b.operator=diag f.operator w.operator b.operator*diag 1 0 0
  simp only [diag3_mul,one_mul,mul_one,zero_mul,mul_zero]

omit [CStarRing A] in
theorem e₀_π_mul (a : A) : I.e₀*I.π a=I.π a ∧ I.π a*I.e₀=I.π a := by
  constructor <;> unfold e₀ π <;> simp only [diag3_mul,one_mul,mul_one,mul_zero]

private theorem diag_neg (L₀ L₁ L₂ : HilbertModule 𝕜 D)
    (a₀ : L₀.adjointable) (a₁ : L₁.adjointable) (a₂ : L₂.adjointable) :
    -(diag3 L₀ L₁ L₂ a₀ a₁ a₂)=diag3 L₀ L₁ L₂ (-a₀) (-a₁) (-a₂) := by
  unfold diag3
  rw [← map_neg]
  change diagAdj (sumModule L₀ L₁) L₂ (-(diagAdj L₀ L₁ (a₀,a₁)),-a₂)=_
  rw [← map_neg]
  rfl

omit [CStarRing A] in
theorem X_odd : I.Γ*I.X=-(I.X*I.Γ) := by
  have h : f.grading*I.ampC c.operator=-(I.ampC c.operator*f.grading) := by
    apply Subtype.ext
    apply amp_ext I.hf.2.1
    intro x y
    change f.grading.val ((I.ampC c.operator).val (I.Tf x y))= -((I.ampC c.operator).val (f.grading.val (I.Tf x y)))
    rw [show (I.ampC c.operator).val (I.Tf x y)=I.Tf (c.operator.val x) y from ampHom_apply I.hf.1 I.hf.2.1 _ _ _,
      I.hf.2.2.2.1,I.hf.2.2.2.1]
    rw [show (I.ampC c.operator).val (I.Tf (c.grading.val x) (w.grading.val y))=
      I.Tf (c.operator.val (c.grading.val x)) (w.grading.val y) from
      ampHom_apply I.hf.1 I.hf.2.1 c.operator _ _]
    have he := congrArg (fun a : c.E.hilbert.adjointable => a.val x) c.operator_odd
    change c.grading.val (c.operator.val x)=-(c.operator.val (c.grading.val x)) at he
    rw [he,map_neg,neg_apply]
  unfold Γ X
  simp only [diag3_mul,h,mul_zero,zero_mul]
  simpa only [neg_zero] using (diag_neg M N P (I.ampC c.operator*f.grading) 0 0).symm

omit [CStarRing A] in
theorem Y_odd : I.Γ*I.Y=-(I.Y*I.Γ) := by
  have h : f.grading*I.ampV v.operator=-(I.ampV v.operator*f.grading) := by
    apply Subtype.ext
    apply amp_ext I.hD
    intro x y
    change f.grading.val ((I.ampV v.operator).val (I.T x y))= -((I.ampV v.operator).val (f.grading.val (I.T x y)))
    rw [show (I.ampV v.operator).val (I.T x y)=I.T (v.operator.val x) y from ampHom_apply I.hI I.hD _ _ _,
      I.hΓ,I.hΓ]
    rw [show (I.ampV v.operator).val (I.T (v.grading.val x) (b.grading.val y))=
      I.T (v.operator.val (v.grading.val x)) (b.grading.val y) from
      ampHom_apply I.hI I.hD v.operator _ _]
    have he := congrArg (fun a : v.E.hilbert.adjointable => a.val x) v.operator_odd
    change v.grading.val (v.operator.val x)=-(v.operator.val (v.grading.val x)) at he
    rw [he,map_neg,neg_apply]
  have h' : w.grading*I.ampD d.operator=-(I.ampD d.operator*w.grading) := by
    apply Subtype.ext
    apply amp_ext I.hw.2.1
    intro x y
    change w.grading.val ((I.ampD d.operator).val (I.Tw x y))= -((I.ampD d.operator).val (w.grading.val (I.Tw x y)))
    rw [show (I.ampD d.operator).val (I.Tw x y)=I.Tw (d.operator.val x) y from ampHom_apply I.hw.1 I.hw.2.1 _ _ _,
      I.hw.2.2.2.1,I.hw.2.2.2.1]
    rw [show (I.ampD d.operator).val (I.Tw (d.grading.val x) (b.grading.val y))=
      I.Tw (d.operator.val (d.grading.val x)) (b.grading.val y) from
      ampHom_apply I.hw.1 I.hw.2.1 d.operator _ _]
    have he := congrArg (fun a : d.E.hilbert.adjointable => a.val x) d.operator_odd
    change d.grading.val (d.operator.val x)=-(d.operator.val (d.grading.val x)) at he
    rw [he,map_neg,neg_apply]
  unfold Γ Y
  simp only [diag3_mul,h,h',mul_zero,zero_mul]
  simpa only [neg_zero] using
    (diag_neg M N P (I.ampV v.operator*f.grading) (I.ampD d.operator*w.grading) 0).symm

omit [CStarRing A] in
theorem Z_odd : I.Γ*I.Z=-(I.Z*I.Γ) := by
  unfold Γ Z
  simp only [diag3_mul,f.operator_odd,w.operator_odd,b.operator_odd]
  exact (diag_neg M N P (f.operator*f.grading) (w.operator*w.grading) (b.operator*b.grading)).symm


end SkandalisLinkingInput

end Bost.KK.Associativity
