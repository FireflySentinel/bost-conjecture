module

public import Bost.KK.Existence.Cx
public import Bost.KK.Group.DirectSum
public import Bost.KK.Homomorphism
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

open Complex

namespace Bost.KK.Existence.RealComplexification

open Analytic Statement _root_.Bost.KK.Group Cx


section Algebra

variable {B : Type*} [NonUnitalRing B] [Module ℝ B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B]

instance : Mul (Cx B) :=
  ⟨fun z w => mk (fst z*fst w-snd z*snd w) (fst z*snd w+snd z*fst w)⟩

omit [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
@[simp] theorem fst_mul (z w : Cx B) : fst (z*w) = fst z*fst w-snd z*snd w := rfl
omit [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] in
@[simp] theorem snd_mul (z w : Cx B) : snd (z*w) = fst z*snd w+snd z*fst w := rfl

instance : NonUnitalRing (Cx B) where
  mul_assoc z w q := by ext <;> simp only [fst_mul,snd_mul] <;> noncomm_ring
  zero_mul z := by ext <;> simp
  mul_zero z := by ext <;> simp
  left_distrib z w q := by ext <;> simp only [fst_mul,snd_mul,fst_add,snd_add] <;> noncomm_ring
  right_distrib z w q := by ext <;> simp only [fst_mul,snd_mul,fst_add,snd_add] <;> noncomm_ring

instance complexScalarTower : IsScalarTower ℂ (Cx B) (Cx B) where
  smul_assoc c z w := by
    change (c • z)*w = c • (z*w)
    apply Cx.ext <;> simp only [fst_mul,snd_mul,fst_smul,snd_smul,sub_mul,add_mul,smul_mul_assoc,smul_sub,smul_add] <;> module

instance complexSMulComm : SMulCommClass ℂ (Cx B) (Cx B) where
  smul_comm c z w := by
    change c • (z*w) = z*(c • w)
    apply Cx.ext <;> simp only [fst_mul,snd_mul,fst_smul,snd_smul,mul_sub,mul_add,mul_smul_comm,smul_sub,smul_add] <;> module

variable [StarRing B] [StarModule ℝ B]

instance : Star (Cx B) := ⟨fun z => mk (star (fst z)) (-star (snd z))⟩
omit [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B] in
@[simp] theorem fst_star (z : Cx B) : fst (star z) = star (fst z) := rfl
omit [Module ℝ B] [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B] in
@[simp] theorem snd_star (z : Cx B) : snd (star z) = -star (snd z) := rfl

instance : StarRing (Cx B) where
  star_involutive z := by ext <;> simp [star_neg]
  star_mul z w := by
    apply Cx.ext <;> simp only [fst_star,snd_star,fst_mul,snd_mul,star_mul,star_add,star_sub,neg_mul,mul_neg,neg_neg,neg_add] ; abel
  star_add z w := by apply Cx.ext <;> simp [star_add] ; abel

instance complexStarModule : StarModule ℂ (Cx B) where
  star_smul c z := by
    ext <;> simp only [fst_smul,snd_smul,fst_star,snd_star,star_add,star_sub,star_smul,star_trivial,
      Complex.star_def,conj_re,conj_im,neg_smul,smul_neg,neg_add] ; abel

end Algebra

section Norm

variable {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B] [CompleteSpace B] [Fact (IsCStar ℝ B)]

local notation "M" => selfHilbertModule (𝕜 := ℝ) (B := B)
abbrev blockModule := sumModule M M
abbrev blockSpace := (blockModule (B := B)).V
local notation "W" => blockSpace (B := B)
abbrev blockAlgebra := ↥((blockModule (B := B)).adjointable)
local notation "D" => blockAlgebra (B := B)


abbrev fstW (x : W) : B := (show SumSpace M M from x).1
abbrev sndW (x : W) : B := (show SumSpace M M from x).2
abbrev mkW (a b : B) : W := sumMk M M a b

theorem space_ext {x y : W} (h₁ : fstW x=fstW y) (h₂ : sndW x=sndW y) : x=y :=
  Prod.ext h₁ h₂

theorem norm_fst_W_le (x : W) : ‖fstW x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (blockModule (B := B)).inner_norm,pow_two,← CStarRing.norm_star_mul_self]
  change ‖star (fstW x)*fstW x‖≤‖star (fstW x)*fstW x+star (sndW x)*sndW x‖
  exact RealCStar.IsPos.norm_le (Fact.out : IsCStar ℝ B) (RealCStar.isPos_star_mul_self _)
    (by rw [add_sub_cancel_left]; exact RealCStar.isPos_star_mul_self _)

theorem norm_snd_W_le (x : W) : ‖sndW x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (blockModule (B := B)).inner_norm,pow_two,← CStarRing.norm_star_mul_self]
  change ‖star (sndW x)*sndW x‖≤‖star (fstW x)*fstW x+star (sndW x)*sndW x‖
  exact RealCStar.IsPos.norm_le (Fact.out : IsCStar ℝ B) (RealCStar.isPos_star_mul_self _)
    (by rw [add_sub_cancel_right]; exact RealCStar.isPos_star_mul_self _)

theorem norm_mk_left (a : B) : ‖mkW a 0‖ = ‖a‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (blockModule (B := B)).inner_norm]
  change ‖star a*a+star (0:B)*0‖=‖a‖^2
  rw [star_zero,zero_mul,add_zero,CStarRing.norm_star_mul_self,pow_two]

theorem norm_mk_right (b : B) : ‖mkW 0 b‖ = ‖b‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (blockModule (B := B)).inner_norm]
  change ‖star (0:B)*0+star b*b‖=‖b‖^2
  rw [star_zero,zero_mul,zero_add,CStarRing.norm_star_mul_self,pow_two]

theorem norm_mk_le (a b : B) : ‖mkW a b‖≤‖a‖+‖b‖ := by
  have he : mkW a b=mkW a 0+mkW 0 b := by
    apply space_ext
    · change a=a+0; rw [add_zero]
    · change b=0+b; rw [zero_add]
  rw [he]
  exact (norm_add_le _ _).trans_eq (congrArg₂ (·+·) (norm_mk_left a) (norm_mk_right b))

def leftAdj (b : B) : (M).adjointable :=
  ⟨selfLeft b,selfLeft (star b),selfLeft_isAdjoint b⟩

def diagonal (b : B) : D := diagAdj M M (leftAdj b,leftAdj b)

def sign : D := diagAdj M M (1,-1)

def rotation : D := swapAdj M * (sign (B := B))

def block (z : Cx B) : D := diagonal (fst z) + rotation * diagonal (snd z)

theorem sign_apply (x : W) : (sign (B := B)).val x = mkW (fstW x) (-(sndW x)) := rfl

theorem block_apply (z : Cx B) (x : W) :
    (block z).val x = mkW (fst z*(fstW x)-snd z*(sndW x)) (fst z*(sndW x)+snd z*(fstW x)) := by
  apply space_ext
  · change fst z*(fstW x) + -(snd z*(sndW x))=_
    exact (sub_eq_add_neg _ _).symm
  · rfl

theorem block_zero : block (0 : Cx B) = 0 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  rw [block_apply]
  apply space_ext <;> simp <;> rfl

theorem block_add (z w : Cx B) : block (z+w) = block z+block w := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (block (z+w)).val x = (block z).val x+(block w).val x
  rw [block_apply,block_apply,block_apply]
  apply space_ext
  · change fst (z+w)*(fstW x)-snd (z+w)*(sndW x) = (fst z*(fstW x)-snd z*(sndW x))+(fst w*(fstW x)-snd w*(sndW x))
    simp only [Cx.fst_add,Cx.snd_add,add_mul]
    abel
  · change fst (z+w)*(sndW x)+snd (z+w)*(fstW x) = (fst z*(sndW x)+snd z*(fstW x))+(fst w*(sndW x)+snd w*(fstW x))
    simp only [Cx.fst_add,Cx.snd_add,add_mul]
    abel

theorem block_mul (z w : Cx B) : block (z*w) = block z*block w := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (block (z*w)).val x = (block z).val ((block w).val x)
  rw [block_apply,block_apply,block_apply]
  apply space_ext
  · change (fst z*fst w-snd z*snd w)*(fstW x)-(fst z*snd w+snd z*fst w)*(sndW x) =
      fst z*(fst w*(fstW x)-snd w*(sndW x))-snd z*(fst w*(sndW x)+snd w*(fstW x))
    noncomm_ring
  · change (fst z*fst w-snd z*snd w)*(sndW x)+(fst z*snd w+snd z*fst w)*(fstW x) =
      fst z*(fst w*(sndW x)+snd w*(fstW x))+snd z*(fst w*(fstW x)-snd w*(sndW x))
    noncomm_ring

theorem block_star (z : Cx B) : block (star z) = star (block z) := by
  apply Subtype.ext
  symm
  apply ((sumModule M M).isAdjoint_star (block z)).unique
  intro x y
  rw [block_apply,block_apply]
  change star (fst z*(fstW x)-snd z*(sndW x))*(fstW y)+star (fst z*(sndW x)+snd z*(fstW x))*(sndW y) =
    star (fstW x)*(star (fst z)*(fstW y)-(-star (snd z))*(sndW y))+
      star (sndW x)*(star (fst z)*(sndW y)+(-star (snd z))*(fstW y))
  simp only [star_mul,star_add,star_sub]
  noncomm_ring

theorem norm_fst_le_block (z : Cx B) : ‖fst z‖ ≤ ‖block z‖ := by
  by_cases h : ‖fst z‖ = 0
  · rw [h]; positivity
  · let x : W := mkW (star (fst z)) 0
    have hx : ‖x‖ = ‖fst z‖ := by dsimp [x]; rw [norm_mk_left,norm_star]
    have h1 : ‖fst z‖*‖fst z‖ ≤ ‖(block z).val x‖ := by
      rw [← CStarRing.norm_self_mul_star,block_apply]
      have h' := norm_fst_W_le ((block z).val x)
      rw [block_apply] at h'
      change ‖fst z*star (fst z)-snd z*0‖ ≤ _ at h'
      simpa only [mul_zero,sub_zero] using h'
    have h2 := h1.trans ((block z).val.le_opNorm x)
    rw [hx] at h2
    exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

theorem norm_snd_le_block (z : Cx B) : ‖snd z‖ ≤ ‖block z‖ := by
  by_cases h : ‖snd z‖ = 0
  · rw [h]; positivity
  · let x : W := mkW (star (snd z)) 0
    have hx : ‖x‖ = ‖snd z‖ := by dsimp [x]; rw [norm_mk_left,norm_star]
    have h1 : ‖snd z‖*‖snd z‖ ≤ ‖(block z).val x‖ := by
      rw [← CStarRing.norm_self_mul_star,block_apply]
      have h' := norm_snd_W_le ((block z).val x)
      rw [block_apply] at h'
      change ‖fst z*0+snd z*star (snd z)‖ ≤ _ at h'
      simpa only [mul_zero,zero_add] using h'
    have h2 := h1.trans ((block z).val.le_opNorm x)
    rw [hx] at h2
    exact le_of_mul_le_mul_right h2 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))

theorem block_norm_le (z : Cx B) : ‖block z‖ ≤ 2*(‖fst z‖+‖snd z‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖(block z).val x‖ ≤ 2*(‖fst z‖+‖snd z‖)*‖x‖
  rw [block_apply]
  calc _ ≤ ‖fst z*(fstW x)-snd z*(sndW x)‖+‖fst z*(sndW x)+snd z*(fstW x)‖ := norm_mk_le _ _
    _ ≤ (‖fst z‖*‖(fstW x)‖+‖snd z‖*‖(sndW x)‖)+(‖fst z‖*‖(sndW x)‖+‖snd z‖*‖(fstW x)‖) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
        ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)))
    _ ≤ (‖fst z‖*‖x‖+‖snd z‖*‖x‖)+(‖fst z‖*‖x‖+‖snd z‖*‖x‖) := by
      gcongr <;> first | exact norm_fst_W_le _ | exact norm_snd_W_le _
    _ = _ := by ring

def scalarOp (c : ℂ) : D := c.re • (1 : D)+c.im • rotation

theorem scalarOp_apply (c : ℂ) (x : W) :
    (scalarOp (B := B) c).val x = mkW (c.re • (fstW x)-c.im • (sndW x)) (c.re • (sndW x)+c.im • (fstW x)) := by
  apply space_ext
  · change c.re • (fstW x)+c.im • (-(sndW x))=_
    rw [smul_neg,← sub_eq_add_neg]
    rfl
  · rfl

theorem scalarOp_norm_apply (c : ℂ) (x : W) :
    ‖(scalarOp (B := B) c).val x‖ = ‖c‖*‖x‖ := by
  have he : (blockModule (B := B)).inner ((scalarOp (B := B) c).val x) ((scalarOp (B := B) c).val x) =
      (c.re*c.re+c.im*c.im) • (blockModule (B := B)).inner x x := by
    rw [scalarOp_apply]
    change star (c.re • fstW x-c.im • sndW x)*(c.re • fstW x-c.im • sndW x)+
      star (c.re • sndW x+c.im • fstW x)*(c.re • sndW x+c.im • fstW x) =
      _ • (star (fstW x)*fstW x+star (sndW x)*sndW x)
    simp only [star_add,star_sub,star_smul,star_trivial,sub_mul,mul_sub,add_mul,mul_add,
      smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,add_smul]
    module
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [← (blockModule (B := B)).inner_norm,he,norm_smul,
    Real.norm_of_nonneg (add_nonneg (mul_self_nonneg c.re) (mul_self_nonneg c.im)),
    mul_pow,← (blockModule (B := B)).inner_norm]
  rw [Complex.sq_norm,Complex.normSq_apply]

theorem block_smul (c : ℂ) (z : Cx B) : block (c • z) = scalarOp c * block z := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (block (c • z)).val x = (scalarOp (B := B) c).val ((block z).val x)
  rw [block_apply,scalarOp_apply,block_apply]
  apply space_ext
  · change (c.re • fst z-c.im • snd z)*(fstW x)-(c.im • fst z+c.re • snd z)*(sndW x) =
      c.re • (fst z*(fstW x)-snd z*(sndW x))-c.im • (fst z*(sndW x)+snd z*(fstW x))
    simp only [sub_mul,add_mul,smul_mul_assoc,smul_sub,smul_add]
    abel
  · change (c.re • fst z-c.im • snd z)*(sndW x)+(c.im • fst z+c.re • snd z)*(fstW x) =
      c.re • (fst z*(sndW x)+snd z*(fstW x))+c.im • (fst z*(fstW x)-snd z*(sndW x))
    simp only [sub_mul,add_mul,smul_mul_assoc,smul_sub,smul_add]
    abel

theorem norm_block_smul (c : ℂ) (z : Cx B) : ‖block (c • z)‖ = ‖c‖*‖block z‖ := by
  rw [block_smul]
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    change ‖(scalarOp (B := B) c).val ((block z).val x)‖ ≤ (‖c‖*‖block z‖)*‖x‖
    rw [scalarOp_norm_apply,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((block z).val.le_opNorm x) (norm_nonneg _)
  · by_cases hc : c=0
    · simp [hc]
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have h := ContinuousLinearMap.opNorm_le_bound (block z).val (by positivity : 0 ≤ ‖scalarOp c*block z‖/‖c‖)
        (fun x => by
          have he := (scalarOp (B := B) c*block z).val.le_opNorm x
          change ‖(scalarOp (B := B) c).val ((block z).val x)‖ ≤ _ at he
          rw [scalarOp_norm_apply] at he
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hpos).mpr (by rwa [mul_comm]))
      change ‖block z‖ ≤ ‖scalarOp c*block z‖/‖c‖ at h
      exact (mul_comm ‖c‖ ‖block z‖).trans_le ((le_div_iff₀ hpos).mp h)

instance blockNorm : Norm (Cx B) := ⟨fun z => ‖block z‖⟩

theorem blockNormCore : NormedSpace.Core ℂ (Cx B) where
  norm_nonneg z := norm_nonneg (block z)
  norm_smul := norm_block_smul
  norm_triangle z w := by change ‖block (z+w)‖ ≤ ‖block z‖+‖block w‖; rw [block_add]; exact norm_add_le _ _
  norm_eq_zero_iff z := by
    constructor
    · intro h
      change ‖block z‖=0 at h
      apply Cx.ext
      · exact norm_eq_zero.mp (le_antisymm ((norm_fst_le_block z).trans_eq h) (norm_nonneg _))
      · exact norm_eq_zero.mp (le_antisymm ((norm_snd_le_block z).trans_eq h) (norm_nonneg _))
    · rintro rfl
      change ‖block (0 : Cx B)‖=0
      rw [block_zero,norm_zero]

instance normedAddCommGroup : NormedAddCommGroup (Cx B) := NormedAddCommGroup.ofCore blockNormCore

instance normedSpaceComplex : NormedSpace ℂ (Cx B) := NormedSpace.ofCore blockNormCore

instance normedSpaceReal : NormedSpace ℝ (Cx B) := NormedSpace.restrictScalars ℝ ℂ _

instance normedRing : NonUnitalNormedRing (Cx B) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le z w := by change ‖block (z*w)‖ ≤ ‖block z‖*‖block w‖; rw [block_mul]; exact norm_mul_le _ _

instance cstarRing : CStarRing (Cx B) where
  norm_mul_self_le z := by
    change ‖block z‖*‖block z‖ ≤ ‖block (star z*z)‖
    rw [block_mul,block_star]
    exact CStarRing.norm_mul_self_le _

def coordLinearEquiv : Cx B ≃ₗ[ℝ] B × B where
  toFun z := (fst z,snd z)
  invFun p := mk p.1 p.2
  left_inv z := Cx.ext rfl rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r z := by
    change (fst ((r:ℂ) • z),snd ((r:ℂ) • z)) = (r • fst z,r • snd z)
    simp only [Cx.fst_smul,Cx.snd_smul,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero,zero_add]

def coordEquiv : Cx B ≃L[ℝ] B × B where
  toLinearEquiv := coordLinearEquiv
  continuous_toFun := by
    let T := (coordLinearEquiv (B := B)).toLinearMap
    have hT (z : Cx B) : ‖T z‖ ≤ 1*‖z‖ := by
      rw [one_mul]
      exact max_le (norm_fst_le_block z) (norm_snd_le_block z)
    exact (T.mkContinuous 1 hT).continuous
  continuous_invFun := by
    let T := (coordLinearEquiv (B := B)).symm.toLinearMap
    have hT (p : B × B) : ‖T p‖ ≤ 4*‖p‖ := by
      change ‖block (mk p.1 p.2)‖ ≤ _
      apply (block_norm_le _).trans
      change 2*(‖p.1‖+‖p.2‖) ≤ 4*‖p‖
      linarith [norm_fst_le p,norm_snd_le p]
    exact (T.mkContinuous 4 hT).continuous

instance completeSpace : CompleteSpace (Cx B) :=
  (completeSpace_congr (e := (coordEquiv (B := B)).toLinearEquiv.toEquiv)
    (coordEquiv (B := B)).isUniformEmbedding).mpr inferInstance

instance cstarAlgebra : NonUnitalCStarAlgebra (Cx B) where

def incl : B →⋆ₙₐ[ℝ] Cx B where
  toFun b := mk b 0
  map_zero' := rfl
  map_add' a b := Cx.ext rfl (by simp)
  map_mul' a b := Cx.ext (by simp) (by simp)
  map_smul' r b := by
    apply Cx.ext
    · change r • b = fst ((r:ℂ) • mk b 0)
      simp only [Cx.fst_smul,Cx.fst_mk,Cx.snd_mk,Complex.ofReal_re,Complex.ofReal_im,zero_smul,sub_zero]
    · change 0 = snd ((r:ℂ) • mk b 0)
      simp only [Cx.snd_smul,Cx.fst_mk,Cx.snd_mk,Complex.ofReal_re,Complex.ofReal_im,zero_smul,smul_zero,add_zero]
  map_star' b := Cx.ext rfl (by simp)

theorem norm_incl (b : B) : ‖incl b‖ = ‖b‖ := by
  apply le_antisymm
  · have h : block (incl b) = diagonal b := by
      change diagonal b+rotation*diagonal (0:B)=diagonal b
      have e : diagonal (0:B) = 0 := by
        apply Subtype.ext
        apply ContinuousLinearMap.ext
        intro x
        apply space_ext <;> exact zero_mul _
      rw [e,mul_zero,add_zero]
    change ‖block (incl b)‖ ≤ ‖b‖
    rw [h]
    have hb : ‖leftAdj b‖ ≤ ‖b‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => norm_mul_le b x)
    exact norm_diagAdj_le M M (leftAdj b,leftAdj b) hb hb
  · exact norm_fst_le_block (incl b)

theorem sign_norm_le : ‖(sign (B := B))‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖(sign (B := B)).val x‖ ≤ 1*‖x‖
  rw [one_mul,sign_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← (blockModule (B := B)).inner_norm,← (blockModule (B := B)).inner_norm]
  have e : (blockModule (B := B)).inner (mkW (fstW x) (-sndW x)) (mkW (fstW x) (-sndW x)) =
      (blockModule (B := B)).inner x x := by
    change star (fstW x)*fstW x+star (-sndW x)*(-sndW x)=star (fstW x)*fstW x+star (sndW x)*sndW x
    rw [star_neg,neg_mul_neg]
  rw [e]

theorem block_conj (z : Cx B) : block (mk (fst z) (-snd z)) = sign*block z*sign := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change (block (mk (fst z) (-snd z))).val x =
    (sign (B := B)).val ((block z).val ((sign (B := B)).val x))
  rw [sign_apply,block_apply,sign_apply,block_apply]
  apply space_ext
  · change fst z*(fstW x)-(-snd z)*(sndW x)=fst z*(fstW x)-snd z*(-(sndW x))
    rw [neg_mul,mul_neg]
  · change fst z*(sndW x)+(-snd z)*(fstW x)= -(fst z*(-(sndW x))+snd z*(fstW x))
    rw [neg_mul,mul_neg,neg_add,neg_neg]

theorem norm_conj_le (z : Cx B) : ‖mk (fst z) (-snd z)‖ ≤ ‖z‖ := by
  change ‖block (mk (fst z) (-snd z))‖ ≤ ‖block z‖
  rw [block_conj]
  calc _ ≤ ‖sign (B := B)‖*‖block z‖*‖sign (B := B)‖ := norm_mul₃_le
    _ ≤ 1*‖block z‖*1 := by gcongr <;> exact sign_norm_le
    _ = _ := by simp

theorem norm_conj (z : Cx B) : ‖mk (fst z) (-snd z)‖ = ‖z‖ := by
  apply le_antisymm (norm_conj_le z)
  have h := norm_conj_le (mk (fst z) (-snd z))
  simpa only [Cx.fst_mk,Cx.snd_mk,neg_neg,show mk (fst z) (snd z)=z from Cx.ext rfl rfl] using h

def realForm : RealForm B (Cx B) where
  ι := incl
  norm_ι := norm_incl
  re := (ContinuousLinearMap.fst ℝ B B).comp coordEquiv.toContinuousLinearMap
  im := (ContinuousLinearMap.snd ℝ B B).comp coordEquiv.toContinuousLinearMap
  re_ι _ := rfl
  im_ι _ := rfl
  re_I b := by change fst (I • mk b 0)=0; simp
  im_I b := by change snd (I • mk b 0)=b; simp
  decompose z := by
    apply Cx.ext
    · change fst (mk (fst z) 0+I • mk (snd z) 0)=fst z
      simp
    · change snd (mk (fst z) 0+I • mk (snd z) 0)=snd z
      simp
  norm_conj z := by
    have he : mk (fst z) 0+I • mk (-snd z) 0=mk (fst z) (-snd z) := by apply Cx.ext <;> simp
    change ‖mk (fst z) 0+I • mk (-snd z) 0‖=‖z‖
    rw [he,norm_conj]

end Norm

section Unital

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [StarRing B] [CStarRing B]
  [StarModule ℝ B] [CompleteSpace B] [Fact (IsCStar ℝ B)]

instance unitalOne : One (Cx B) := ⟨mk 1 0⟩

omit [NormedAlgebra ℝ B] [StarRing B] [CStarRing B] [StarModule ℝ B] [CompleteSpace B] [Fact (IsCStar ℝ B)] in
@[simp] theorem fst_one : fst (1 : Cx B)=1 := rfl
omit [NormedAlgebra ℝ B] [StarRing B] [CStarRing B] [StarModule ℝ B] [CompleteSpace B]
    [Fact (IsCStar ℝ B)] in
@[simp] theorem snd_one : snd (1 : Cx B)=0 := rfl

instance unitalRing : Ring (Cx B) :=
  { (inferInstance : NonUnitalRing (Cx B)) with
    one_mul := fun x => by ext <;> simp
    mul_one := fun x => by ext <;> simp
    natCast := fun n => mk n 0
    natCast_zero := Cx.ext Nat.cast_zero rfl
    natCast_succ := fun n => Cx.ext (Nat.cast_succ (R := B) n) (add_zero (0 : B)).symm
    intCast := fun n => mk n 0
    intCast_ofNat := fun n => Cx.ext (Int.cast_natCast (R := B) n) rfl
    intCast_negSucc := fun n => Cx.ext (Int.cast_negSucc (R := B) n) neg_zero.symm }

instance algebraComplex : Algebra ℂ (Cx B) := Algebra.ofModule smul_mul_assoc mul_smul_comm

instance normedRingUnital : NormedRing (Cx B) :=
  { (inferInstance : NonUnitalNormedRing (Cx B)), (inferInstance : Ring (Cx B)) with }

instance normedAlgebraComplex : NormedAlgebra ℂ (Cx B) where
  norm_smul_le r z := (norm_smul r z).le

instance cstarAlgebraUnital : CStarAlgebra (Cx B) where

theorem incl_one : incl (1 : B)=1 := rfl

end Unital

end Bost.KK.Existence.RealComplexification
