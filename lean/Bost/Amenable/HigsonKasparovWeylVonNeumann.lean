module

public import Bost.Amenable.HigsonKasparovFock
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace WeylVonNeumann

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def oneParticle : H →ₗ[ℝ] Fock H :=
  (MultilinearMap.ofSubsingleton ℝ H (Fock H) (0 : Fin 1)).symm
    (FockSpace.bosonMap 1 Fin.elim0)

theorem inner_oneParticle (x y : H) : ⟪oneParticle x,oneParticle y⟫_ℂ=((⟪x,y⟫_ℝ : ℝ) : ℂ) := by
  change ⟪FockSpace.monomial (fun _ : Fin 1 => x) Fin.elim0,
    FockSpace.monomial (fun _ : Fin 1 => y) Fin.elim0⟫_ℂ=_
  rw [FockSpace.inner_monomial]
  simp [FockSpace.bosonForm,FockSpace.fermionForm,FockSpace.pairing,Matrix.permanent_unique]

theorem inner_oneParticle_pair (a b c d : H) :
    ⟪oneParticle a+Complex.I • oneParticle b,oneParticle c+Complex.I • oneParticle d⟫_ℂ=
      ((⟪a,c⟫_ℝ+⟪b,d⟫_ℝ : ℝ) : ℂ)+Complex.I*((⟪a,d⟫_ℝ-⟪b,c⟫_ℝ : ℝ) : ℂ) := by
  simp only [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,inner_oneParticle,
    Complex.conj_I]
  push_cast
  linear_combination (-((⟪b,d⟫_ℝ : ℝ) : ℂ))*Complex.I_mul_I

theorem norm_sq_oneParticle_pair (a b : H) :
    ‖oneParticle a+Complex.I • oneParticle b‖^2=‖a‖^2+‖b‖^2 := by
  have h := inner_oneParticle_pair a b a b
  rw [inner_self_eq_norm_sq_to_K,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm a b,sub_self,Complex.ofReal_zero,mul_zero,add_zero] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_pow]
  exact h

variable (H) in
def pairMap : H × H →ₗ[ℝ] Fock H where
  toFun p := oneParticle p.1+Complex.I • oneParticle p.2
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_comm Complex.I c]

def rotatePair (c : ℂ) (p : H × H) : H × H :=
  (c.re • p.1-c.im • p.2,c.im • p.1+c.re • p.2)

theorem smul_pairMap (c : ℂ) (p : H × H) : c • pairMap H p=pairMap H (rotatePair c p) := by
  change c • (oneParticle p.1+Complex.I • oneParticle p.2)=
    oneParticle (c.re • p.1-c.im • p.2)+Complex.I • oneParticle (c.im • p.1+c.re • p.2)
  have h (r : ℝ) (v : Fock H) : r • v=(r:ℂ) • v := (Complex.coe_smul r v).symm
  simp only [map_add,map_sub,map_smul,h]
  conv_lhs => rw [← Complex.re_add_im c]
  match_scalars
  · ring
  · linear_combination (c.im:ℂ)*Complex.I_mul_I

variable (H) in
def complexSpan : Submodule ℂ (Fock H) where
  carrier := range (pairMap H)
  zero_mem' := ⟨0,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨p,rfl⟩ ⟨q,rfl⟩
    exact ⟨p+q,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,rfl⟩
    exact ⟨rotatePair c p,(smul_pairMap c p).symm⟩

theorem norm_sq_pairMap (p : H × H) : ‖pairMap H p‖^2=‖p.1‖^2+‖p.2‖^2 :=
  norm_sq_oneParticle_pair p.1 p.2

theorem pairMap_injective : Function.Injective (pairMap H) := by
  refine (injective_iff_map_eq_zero (pairMap H)).mpr fun p hp => ?_
  have h := norm_sq_pairMap p
  rw [hp,norm_zero,zero_pow two_ne_zero] at h
  have h₁ : ‖p.1‖=0 := by nlinarith [sq_nonneg ‖p.2‖,norm_nonneg p.1]
  have h₂ : ‖p.2‖=0 := by nlinarith [sq_nonneg ‖p.1‖,norm_nonneg p.2]
  exact Prod.ext (norm_eq_zero.mp h₁) (norm_eq_zero.mp h₂)

instance complexSpanComplete [CompleteSpace H] : CompleteSpace (complexSpan H) := by
  have ha : AntilipschitzWith 1 (pairMap H) := by
    refine AntilipschitzWith.of_le_mul_dist fun p q => ?_
    rw [NNReal.coe_one,one_mul,dist_eq_norm,dist_eq_norm,← map_sub]
    refine max_le ?_ ?_
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_pairMap]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [norm_sq_pairMap]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hu : UniformContinuous (pairMap H) := by
    change UniformContinuous fun p : H × H => oneParticle p.1+Complex.I • oneParticle p.2
    have h : Isometry (oneParticle (H:=H)) := by
      refine AddMonoidHomClass.isometry_of_norm _ fun x => ?_
      have h := norm_sq_oneParticle_pair x 0
      rw [map_zero,smul_zero,add_zero,norm_zero,zero_pow two_ne_zero,add_zero] at h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    exact (h.uniformContinuous.comp uniformContinuous_fst).add
      ((h.uniformContinuous.comp uniformContinuous_snd).const_smul Complex.I)
  exact (ha.isClosed_range hu).completeSpace_coe

variable (H) in
def Complexification := complexSpan H

instance : NormedAddCommGroup (Complexification H) :=
  inferInstanceAs (NormedAddCommGroup (complexSpan H))

instance : InnerProductSpace ℂ (Complexification H) :=
  inferInstanceAs (InnerProductSpace ℂ (complexSpan H))

instance [CompleteSpace H] : CompleteSpace (Complexification H) :=
  inferInstanceAs (CompleteSpace (complexSpan H))

variable (H) in
def pairLinear : H × H →ₗ[ℝ] Complexification H where
  toFun p := (⟨pairMap H p,p,rfl⟩ : complexSpan H)
  map_add' p q := Subtype.ext (map_add (pairMap H) p q)
  map_smul' c p := Subtype.ext
    ((map_smul (pairMap H) c p).trans (Complex.coe_smul c (pairMap H p)).symm)

variable (H) in
def pairEquiv : (H × H) ≃ₗ[ℝ] Complexification H :=
  LinearEquiv.ofBijective (pairLinear H)
    ⟨fun _ _ h => pairMap_injective (congrArg Subtype.val h),fun z => by
      obtain ⟨p,hp⟩ := z.property
      exact ⟨p,Subtype.ext hp⟩⟩

theorem inner_pairEquiv (p q : H × H) : ⟪pairEquiv H p,pairEquiv H q⟫_ℂ=
    ((⟪p.1,q.1⟫_ℝ+⟪p.2,q.2⟫_ℝ : ℝ) : ℂ)+Complex.I*((⟪p.1,q.2⟫_ℝ-⟪p.2,q.1⟫_ℝ : ℝ) : ℂ) :=
  inner_oneParticle_pair p.1 p.2 q.1 q.2

theorem norm_sq_pairEquiv (p : H × H) : ‖pairEquiv H p‖^2=‖p.1‖^2+‖p.2‖^2 := norm_sq_pairMap p

theorem smul_pairEquiv (c : ℂ) (p : H × H) : c • pairEquiv H p=pairEquiv H (rotatePair c p) :=
  Subtype.ext (smul_pairMap c p)

def extendOperator (T : H →L[ℝ] H) : Complexification H →L[ℂ] Complexification H :=
  LinearMap.mkContinuous
    { toFun := fun z => pairEquiv H (Prod.map T T ((pairEquiv H).symm z))
      map_add' := fun z w => by
        simp only [map_add]
        rw [← map_add (pairEquiv H)]
        exact congrArg _ (Prod.ext (map_add T _ _) (map_add T _ _))
      map_smul' := fun c z => by
        obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
        rw [smul_pairEquiv,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,
          RingHom.id_apply,smul_pairEquiv]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change T (c.re • p.1-c.im • p.2)=c.re • T p.1-c.im • T p.2
          rw [map_sub,map_smul,map_smul]
        · change T (c.im • p.1+c.re • p.2)=c.im • T p.1+c.re • T p.2
          rw [map_add,map_smul,map_smul] } ‖T‖ fun z => by
    obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
    change ‖pairEquiv H (Prod.map T T ((pairEquiv H).symm (pairEquiv H p)))‖ ≤ _
    rw [LinearEquiv.symm_apply_apply]
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
    rw [mul_pow,norm_sq_pairEquiv,norm_sq_pairEquiv,mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)

theorem extendOperator_apply (T : H →L[ℝ] H) (p : H × H) :
    extendOperator T (pairEquiv H p)=pairEquiv H (T p.1,T p.2) := by
  change pairEquiv H (Prod.map T T ((pairEquiv H).symm (pairEquiv H p)))=_
  rw [LinearEquiv.symm_apply_apply]
  rfl

def conjugation (z : Complexification H) : Complexification H :=
  pairEquiv H (((pairEquiv H).symm z).1,-((pairEquiv H).symm z).2)

theorem conjugation_apply (p : H × H) : conjugation (pairEquiv H p)=pairEquiv H (p.1,-p.2) := by
  rw [conjugation,LinearEquiv.symm_apply_apply]

theorem conjugation_conjugation (z : Complexification H) : conjugation (conjugation z)=z := by
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  rw [conjugation_apply,conjugation_apply,neg_neg]

theorem conjugation_add (z w : Complexification H) :
    conjugation (z+w)=conjugation z+conjugation w := by
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  obtain ⟨q,rfl⟩ := (pairEquiv H).surjective w
  rw [← map_add,conjugation_apply,conjugation_apply,conjugation_apply,← map_add]
  exact congrArg _ (Prod.ext rfl (neg_add _ _))

theorem conjugation_smul (c : ℂ) (z : Complexification H) :
    conjugation (c • z)=(starRingEnd ℂ) c • conjugation z := by
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  rw [smul_pairEquiv,conjugation_apply,conjugation_apply,smul_pairEquiv]
  refine congrArg _ (Prod.ext ?_ ?_)
  · change c.re • p.1-c.im • p.2=c.re • p.1-(-c.im) • -p.2
    rw [neg_smul_neg]
  · change -(c.im • p.1+c.re • p.2)=(-c.im) • p.1+c.re • -p.2
    rw [neg_add,neg_smul,smul_neg]

theorem inner_conjugation (z w : Complexification H) :
    ⟪conjugation z,w⟫_ℂ=⟪conjugation w,z⟫_ℂ := by
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  obtain ⟨q,rfl⟩ := (pairEquiv H).surjective w
  rw [conjugation_apply,conjugation_apply,inner_pairEquiv,inner_pairEquiv]
  simp only [inner_neg_left]
  rw [real_inner_comm p.1 q.1,real_inner_comm p.2 q.2,real_inner_comm p.1 q.2,
    real_inner_comm p.2 q.1]
  push_cast
  ring

theorem norm_conjugation (z : Complexification H) : ‖conjugation z‖=‖z‖ := by
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [conjugation_apply,norm_sq_pairEquiv,norm_sq_pairEquiv,norm_neg]

def conjugateOperator (B : Complexification H →L[ℂ] Complexification H) :
    Complexification H →L[ℂ] Complexification H :=
  LinearMap.mkContinuous
    { toFun := fun z => conjugation (B (conjugation z))
      map_add' := fun z w => by rw [conjugation_add,map_add,conjugation_add]
      map_smul' := fun c z => by
        rw [conjugation_smul,map_smul,conjugation_smul,Complex.conj_conj,RingHom.id_apply] }
    ‖B‖ fun z => by
      change ‖conjugation (B (conjugation z))‖ ≤ _
      rw [norm_conjugation,← norm_conjugation z]
      exact B.le_opNorm _

theorem conjugateOperator_apply (B : Complexification H →L[ℂ] Complexification H)
    (z : Complexification H) : conjugateOperator B z=conjugation (B (conjugation z)) := rfl

variable [CompleteSpace H]

def conjugationHom : (Complexification H →L[ℂ] Complexification H) →⋆ₐ[ℝ]
    (Complexification H →L[ℂ] Complexification H) where
  toFun := conjugateOperator
  map_one' := by
    ext1 z
    exact conjugation_conjugation z
  map_mul' B C := by
    ext1 z
    change conjugation (B (C (conjugation z)))=
      conjugation (B (conjugation (conjugation (C (conjugation z)))))
    rw [conjugation_conjugation]
  map_zero' := by
    ext1 z
    change conjugation (0 : Complexification H)=0
    have h := conjugation_smul (H:=H) 0 0
    rwa [zero_smul,map_zero,zero_smul] at h
  map_add' B C := by
    ext1 z
    exact conjugation_add _ _
  commutes' r := by
    ext1 z
    change conjugation ((r:ℂ) • conjugation z)=(r:ℂ) • z
    rw [conjugation_smul,Complex.conj_ofReal,conjugation_conjugation]
  map_star' B := by
    rw [star_eq_adjoint,star_eq_adjoint,eq_adjoint_iff]
    intro z w
    rw [conjugateOperator_apply,conjugateOperator_apply,inner_conjugation,adjoint_inner_right,
      ← inner_conj_symm z,inner_conjugation,inner_conj_symm]

theorem extendOperator_selfAdjoint {T : H →L[ℝ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (extendOperator T) := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun z w => ?_
  obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
  obtain ⟨q,rfl⟩ := (pairEquiv H).surjective w
  change ⟪extendOperator T (pairEquiv H p),pairEquiv H q⟫_ℂ=
    ⟪pairEquiv H p,extendOperator T (pairEquiv H q)⟫_ℂ
  have h (a b : H) : ⟪T a,b⟫_ℝ=⟪a,T b⟫_ℝ := hT.isSymmetric a b
  rw [extendOperator_apply,extendOperator_apply,inner_pairEquiv,inner_pairEquiv]
  simp only [h]

def positivePart (T : H →L[ℝ] H) (a : ℝ) : Complexification H →L[ℂ] Complexification H :=
  cfc (fun t : ℝ => max (t-a) 0) (extendOperator T)

def vectorEmbedding : H →L[ℝ] Complexification H :=
  LinearMap.mkContinuous
    { toFun := fun x => pairEquiv H (x,0)
      map_add' := fun x y => by
        rw [← map_add]
        exact congrArg _ (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun c x => by
        rw [← map_smul]
        exact congrArg _ (Prod.ext rfl (smul_zero c).symm) } 1 fun x => by
    rw [one_mul]
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    change ‖pairEquiv H (x,0)‖^2=_
    rw [norm_sq_pairEquiv,norm_zero,zero_pow two_ne_zero,add_zero]

omit [CompleteSpace H] in
theorem vectorEmbedding_apply (x : H) : vectorEmbedding x=pairEquiv H (x,0) := rfl

def spectralSubspace (T : H →L[ℝ] H) (a : ℝ) : Submodule ℝ H where
  carrier := {x | positivePart T a (vectorEmbedding x)=0}
  zero_mem' := by
    change positivePart T a (vectorEmbedding 0)=0
    rw [map_zero,map_zero]
  add_mem' := by
    intro x y hx hy
    change positivePart T a (vectorEmbedding x)=0 at hx
    change positivePart T a (vectorEmbedding y)=0 at hy
    change positivePart T a (vectorEmbedding (x+y))=0
    rw [map_add,map_add,hx,hy,add_zero]
  smul_mem' := by
    intro c x hx
    change positivePart T a (vectorEmbedding x)=0 at hx
    change positivePart T a (vectorEmbedding (c • x))=0
    rw [map_smul,← Complex.coe_smul,map_smul,hx,smul_zero]

theorem mem_spectralSubspace {T : H →L[ℝ] H} {a : ℝ} {x : H} :
    x ∈ spectralSubspace T a ↔ positivePart T a (vectorEmbedding x)=0 := Iff.rfl

instance spectralSubspaceComplete (T : H →L[ℝ] H) (a : ℝ) :
    CompleteSpace (spectralSubspace T a) := by
  have h : IsClosed (spectralSubspace T a : Set H) :=
    isClosed_eq ((positivePart T a).continuous.comp vectorEmbedding.continuous) continuous_const
  exact h.completeSpace_coe

variable {T : H →L[ℝ] H} (hT : IsSelfAdjoint T)

theorem positivePart_commute (a : ℝ) : Commute (positivePart T a) (extendOperator T) :=
  Commute.cfc_real (Commute.refl _) _

theorem spectralSubspace_invariant (a : ℝ) {x : H} (hx : x ∈ spectralSubspace T a) :
    T x ∈ spectralSubspace T a := by
  rw [mem_spectralSubspace] at hx ⊢
  have h : vectorEmbedding (T x)=extendOperator T (vectorEmbedding x) := by
    rw [vectorEmbedding_apply,vectorEmbedding_apply,extendOperator_apply,map_zero]
  have hc := congrArg (fun S : Complexification H →L[ℂ] Complexification H => S (vectorEmbedding x))
    (positivePart_commute (T:=T) a).eq
  change positivePart T a (extendOperator T (vectorEmbedding x))=
    extendOperator T (positivePart T a (vectorEmbedding x)) at hc
  rw [h,hc,hx,map_zero]

omit [CompleteSpace H] in
theorem inner_vectorEmbedding_shift (a : ℝ) (x : H) :
    RCLike.re ⟪(extendOperator T-algebraMap ℝ _ a) (vectorEmbedding x),vectorEmbedding x⟫_ℂ=
      ⟪T x,x⟫_ℝ-a*‖x‖^2 := by
  have h : (extendOperator T-algebraMap ℝ _ a) (vectorEmbedding x)=vectorEmbedding (T x-a • x) := by
    rw [sub_apply,map_sub,map_smul,vectorEmbedding_apply,vectorEmbedding_apply,
      extendOperator_apply,map_zero]
    refine congrArg _ ?_
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  rw [h,vectorEmbedding_apply,vectorEmbedding_apply,inner_pairEquiv]
  simp only [inner_zero_left,inner_zero_right,add_zero,sub_zero,Complex.ofReal_zero,mul_zero]
  change ⟪T x-a • x,x⟫_ℝ=_
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]

include hT in
theorem inner_le_of_mem (a : ℝ) {x : H} (hx : x ∈ spectralSubspace T a) :
    ⟪T x,x⟫_ℝ ≤ a*‖x‖^2 := by
  have hA := extendOperator_selfAdjoint hT
  let N := cfc (fun t : ℝ => max (a-t) 0) (extendOperator T)
  have hN : 0 ≤ N := cfc_nonneg fun t _ => le_max_right _ _
  have he : extendOperator T-algebraMap ℝ _ a=positivePart T a-N := by
    rw [positivePart,show N=cfc (fun t : ℝ => max (a-t) 0) (extendOperator T) from rfl,
      ← cfc_sub (fun t : ℝ => max (t-a) 0) (fun t : ℝ => max (a-t) 0) (extendOperator T)]
    nth_rw 1 [← cfc_id' ℝ (extendOperator T)]
    rw [← cfc_const a (extendOperator T),← cfc_sub (fun t : ℝ => t) (fun _ : ℝ => a)]
    refine cfc_congr fun t _ => ?_
    change t-a=max (t-a) 0-max (a-t) 0
    rcases le_total t a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),sub_zero]
  have h := inner_vectorEmbedding_shift (T:=T) a x
  rw [he,sub_apply,mem_spectralSubspace.mp hx,zero_sub,inner_neg_left,map_neg] at h
  have hp := (nonneg_iff_isPositive.mp hN).re_inner_nonneg_left (vectorEmbedding x)
  linarith

theorem conjugation_positivePart (hT : IsSelfAdjoint T) (a : ℝ) (z : Complexification H) :
    conjugation (positivePart T a z)=positivePart T a (conjugation z) := by
  have hA := extendOperator_selfAdjoint hT
  have hfix : conjugationHom (extendOperator T)=extendOperator T := by
    ext1 w
    obtain ⟨p,rfl⟩ := (pairEquiv H).surjective w
    change conjugation (extendOperator T (conjugation (pairEquiv H p)))=
      extendOperator T (pairEquiv H p)
    rw [conjugation_apply,extendOperator_apply,conjugation_apply,extendOperator_apply,
      map_neg,neg_neg]
  have hc : Continuous (conjugationHom (H:=H)) := by
    refine AddMonoidHomClass.continuous_of_bound conjugationHom 1 fun B => ?_
    rw [one_mul]
    refine opNorm_le_bound _ (norm_nonneg B) fun w => ?_
    change ‖conjugation (B (conjugation w))‖ ≤ _
    rw [norm_conjugation,← norm_conjugation w]
    exact B.le_opNorm _
  have h : conjugationHom (positivePart T a)=positivePart T a := by
    have h := conjugationHom.map_cfc (R:=ℝ) (fun t : ℝ => max (t-a) 0) (extendOperator T)
      (hφ:=hc) (ha:=hA) (hφa:=by rw [hfix]; exact hA)
    rw [hfix] at h
    exact h
  have h' := congrArg (fun S : Complexification H →L[ℂ] Complexification H => S (conjugation z)) h
  change conjugation (positivePart T a (conjugation (conjugation z)))=
    positivePart T a (conjugation z) at h'
  rwa [conjugation_conjugation] at h'

include hT in
theorem le_inner_of_mem_orthogonal (a : ℝ) {x : H} (hx : x ∈ (spectralSubspace T a)ᗮ) :
    a*‖x‖^2 ≤ ⟪T x,x⟫_ℝ := by
  have hA := extendOperator_selfAdjoint hT
  let P := positivePart T a
  have hP : IsSelfAdjoint P := cfc_predicate _ _
  have horth : vectorEmbedding x ∈ (LinearMap.ker (P : Complexification H →ₗ[ℂ] Complexification H))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    change P z=0 at hz
    obtain ⟨p,rfl⟩ := (pairEquiv H).surjective z
    have hj : P (conjugation (pairEquiv H p))=0 := by
      rw [← conjugation_positivePart hT,show positivePart T a (pairEquiv H p)=0 from hz]
      have h := conjugation_smul (H:=H) 0 0
      rwa [zero_smul,map_zero,zero_smul] at h
    rw [conjugation_apply] at hj
    have h₁ : p.1 ∈ spectralSubspace T a := by
      have he : vectorEmbedding p.1=(2⁻¹ : ℂ) • (pairEquiv H p+pairEquiv H (p.1,-p.2)) := by
        rw [← map_add,smul_pairEquiv,vectorEmbedding_apply]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change p.1=(2⁻¹ : ℂ).re • (p.1+p.1)-(2⁻¹ : ℂ).im • (p.2+ -p.2)
          rw [add_neg_cancel,smul_zero,sub_zero,show (2⁻¹ : ℂ).re=2⁻¹ by norm_num,← two_smul ℝ,
            smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]
        · change 0=(2⁻¹ : ℂ).im • (p.1+p.1)+(2⁻¹ : ℂ).re • (p.2+ -p.2)
          rw [add_neg_cancel,smul_zero,add_zero,show (2⁻¹ : ℂ).im=0 by norm_num,zero_smul]
      rw [mem_spectralSubspace,he,map_smul,map_add,show positivePart T a (pairEquiv H p)=0 from hz,
        show positivePart T a (pairEquiv H (p.1,-p.2))=0 from hj,add_zero,smul_zero]
    have h₂ : p.2 ∈ spectralSubspace T a := by
      have he : vectorEmbedding p.2=(-(Complex.I/2)) • (pairEquiv H p-pairEquiv H (p.1,-p.2)) := by
        rw [← map_sub,smul_pairEquiv,vectorEmbedding_apply]
        refine congrArg _ (Prod.ext ?_ ?_)
        · change p.2=(-(Complex.I/2)).re • (p.1-p.1)-(-(Complex.I/2)).im • (p.2- -p.2)
          rw [sub_self,smul_zero,zero_sub,show (-(Complex.I/2)).im=-2⁻¹ by norm_num,sub_neg_eq_add,
            ← two_smul ℝ,neg_smul,neg_neg,smul_smul,inv_mul_cancel₀ two_ne_zero,one_smul]
        · change 0=(-(Complex.I/2)).im • (p.1-p.1)+(-(Complex.I/2)).re • (p.2- -p.2)
          rw [sub_self,smul_zero,zero_add,show (-(Complex.I/2)).re=0 by norm_num,zero_smul]
      rw [mem_spectralSubspace,he,map_smul,map_sub,show positivePart T a (pairEquiv H p)=0 from hz,
        show positivePart T a (pairEquiv H (p.1,-p.2))=0 from hj,sub_zero,smul_zero]
    have h₃ : ⟪p.1,x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal h₁ hx
    have h₄ : ⟪p.2,x⟫_ℝ=0 := Submodule.inner_right_of_mem_orthogonal h₂ hx
    rw [vectorEmbedding_apply,inner_pairEquiv]
    simp [h₃,h₄]
  have hc : vectorEmbedding x ∈ closure (range P) := by
    have he : (LinearMap.ker (P : Complexification H →ₗ[ℂ] Complexification H))ᗮ=
        (LinearMap.range (P : Complexification H →ₗ[ℂ] Complexification H)).topologicalClosure := by
      have h := ContinuousLinearMap.orthogonal_ker P
      rwa [show adjoint P=P from hP] at h
    rw [he] at horth
    exact horth
  have hpos : ∀ z ∈ closure (range P),
      0 ≤ RCLike.re ⟪(extendOperator T-algebraMap ℝ _ a) z,z⟫_ℂ := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      (RCLike.continuous_re.comp ((extendOperator T-algebraMap ℝ _ a).continuous.inner continuous_id)))
    rintro _ ⟨y,rfl⟩
    have h : P*(extendOperator T-algebraMap ℝ _ a)*P=
        cfc (fun t : ℝ => max (t-a) 0*(t-a)*max (t-a) 0) (extendOperator T) := by
      have hs : extendOperator T-algebraMap ℝ _ a=cfc (fun t : ℝ => t-a) (extendOperator T) := by
        rw [cfc_sub (fun t : ℝ => t) (fun _ : ℝ => a),cfc_id' ℝ (extendOperator T),
          cfc_const a (extendOperator T)]
      rw [hs,cfc_mul (fun t : ℝ => max (t-a) 0*(t-a)) (fun t : ℝ => max (t-a) 0),
        cfc_mul (fun t : ℝ => max (t-a) 0) (fun t : ℝ => t-a)]
      rfl
    have hn : 0 ≤ P*(extendOperator T-algebraMap ℝ _ a)*P := by
      rw [h]
      refine cfc_nonneg fun t _ => ?_
      rcases le_total t a with ht | ht
      · rw [max_eq_right (sub_nonpos.mpr ht),zero_mul,zero_mul]
      · rw [max_eq_left (sub_nonneg.mpr ht)]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht)) (sub_nonneg.mpr ht)
    have hp := (nonneg_iff_isPositive.mp hn).re_inner_nonneg_left y
    change 0 ≤ RCLike.re ⟪P ((extendOperator T-algebraMap ℝ _ a) (P y)),y⟫_ℂ at hp
    change 0 ≤ RCLike.re ⟪(extendOperator T-algebraMap ℝ _ a) (P y),P y⟫_ℂ
    have hs : ⟪P ((extendOperator T-algebraMap ℝ _ a) (P y)),y⟫_ℂ=
        ⟪(extendOperator T-algebraMap ℝ _ a) (P y),P y⟫_ℂ := hP.isSymmetric _ _
    rwa [hs] at hp
  have h := hpos _ hc
  rw [inner_vectorEmbedding_shift] at h
  linarith

include hT in
theorem spectralSubspace_mono {a b : ℝ} (hab : a ≤ b) :
    spectralSubspace T a ≤ spectralSubspace T b := by
  intro x hx
  rw [mem_spectralSubspace] at hx ⊢
  have hA := extendOperator_selfAdjoint hT
  have hsq (c : ℝ) (z : Complexification H) : ‖positivePart T c z‖^2=
      RCLike.re ⟪cfc (fun t : ℝ => max (t-c) 0*max (t-c) 0) (extendOperator T) z,z⟫_ℂ := by
    have hP : IsSelfAdjoint (positivePart T c) := cfc_predicate _ _
    rw [cfc_mul (fun t : ℝ => max (t-c) 0) (fun t : ℝ => max (t-c) 0)]
    change _=RCLike.re ⟪positivePart T c (positivePart T c z),z⟫_ℂ
    have h : ⟪positivePart T c (positivePart T c z),z⟫_ℂ=
        ⟪positivePart T c z,positivePart T c z⟫_ℂ := hP.isSymmetric _ _
    rw [h,inner_self_eq_norm_sq]
  have hle : cfc (fun t : ℝ => max (t-b) 0*max (t-b) 0) (extendOperator T) ≤
      cfc (fun t : ℝ => max (t-a) 0*max (t-a) 0) (extendOperator T) := by
    refine cfc_mono fun t _ => ?_
    have h : max (t-b) 0 ≤ max (t-a) 0 := max_le_max (by linarith) le_rfl
    exact mul_le_mul h h (le_max_right _ _) (le_max_right _ _)
  have hp := (nonneg_iff_isPositive.mp (sub_nonneg.mpr hle)).re_inner_nonneg_left (vectorEmbedding x)
  rw [sub_apply,inner_sub_left,map_sub,← hsq,← hsq,hx,norm_zero,zero_pow two_ne_zero,
    zero_sub,Left.nonneg_neg_iff] at hp
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hp (sq_nonneg _)))

omit [CompleteSpace H] in
theorem abs_inner_le (x : H) : |⟪T x,x⟫_ℝ| ≤ ‖T‖*‖x‖^2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)

include hT in
theorem spectralSubspace_eq_bot {a : ℝ} (ha : a < -‖T‖) : spectralSubspace T a=⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
  have h₁ := inner_le_of_mem hT a hx
  have h₂ := neg_le_of_abs_le (abs_inner_le (T:=T) x)
  have h : ‖x‖^2=0 := by nlinarith [sq_nonneg ‖x‖]
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)

include hT in
theorem spectralSubspace_eq_top {a : ℝ} (ha : ‖T‖<a) : spectralSubspace T a=⊤ := by
  have hz : (spectralSubspace T a)ᗮ=⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have h₁ := le_inner_of_mem_orthogonal hT a hx
    have h₂ := le_of_abs_le (abs_inner_le (T:=T) x)
    have h : ‖x‖^2=0 := by nlinarith [sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
  exact Submodule.orthogonal_eq_bot_iff.mp hz

omit [CompleteSpace H] in
theorem norm_le_of_abs_inner_le {E : Submodule ℝ H} {S : H →L[ℝ] H}
    (hS : ∀ x y : H,⟪S x,y⟫_ℝ=⟪x,S y⟫_ℝ) (hE : ∀ x ∈ E,S x ∈ E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ E,|⟪S x,x⟫_ℝ| ≤ c*‖x‖^2) {y : H} (hy : y ∈ E) : ‖S y‖ ≤ c*‖y‖ := by
  by_cases h0 : ‖S y‖=0
  · rw [h0]
    positivity
  by_cases h1 : ‖y‖=0
  · rw [norm_eq_zero.mp h1,map_zero,norm_zero,mul_zero]
  have hs : 0<‖S y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  have hy0 : 0<‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
  let z := (‖y‖/‖S y‖) • S y
  have hz : z ∈ E := E.smul_mem _ (hE y hy)
  have hzn : ‖z‖=‖y‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ h0]
  have hyz : ⟪S y,z⟫_ℝ=‖y‖*‖S y‖ := by
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hpol : 4*⟪S y,z⟫_ℝ=⟪S (y+z),y+z⟫_ℝ-⟪S (y-z),y-z⟫_ℝ := by
    have h : ⟪S z,y⟫_ℝ=⟪S y,z⟫_ℝ := by rw [hS,real_inner_comm]
    rw [map_add,map_sub,inner_add_left,inner_add_right,inner_add_right,inner_sub_left,
      inner_sub_right,inner_sub_right,h]
    ring
  have hpar : ‖y+z‖^2+‖y-z‖^2=4*‖y‖^2 := by
    have h := parallelogram_law_with_norm ℝ y z
    rw [hzn] at h
    nlinarith [h]
  have h₁ := le_of_abs_le (h _ (E.add_mem hy hz))
  have h₂ := neg_le_of_abs_le (h _ (E.sub_mem hy hz))
  have h₃ : 4*(‖y‖*‖S y‖) ≤ 4*(‖y‖*(c*‖y‖)) := by
    rw [← hyz,hpol]
    nlinarith [hpar]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h₃ four_pos) hy0

include hT in
theorem exists_reducing (x : H) {δ : ℝ} (hδ : 0<δ) :
    ∃ V : Submodule ℝ H,FiniteDimensional ℝ V ∧ x ∈ V ∧
      ∀ v ∈ V,∃ w ∈ V,‖T v-w‖ ≤ δ*‖v‖ := by
  classical
  let M := ‖T‖+1
  have hM : 0<M := by positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2*M/δ)
  have hn0 : 0<(n:ℝ) := lt_trans (by positivity) hn
  let d := 2*M/n
  have hd : 0<d := by positivity
  have hdδ : d ≤ δ := by
    rw [div_le_iff₀ hn0]
    rw [div_lt_iff₀ hδ] at hn
    linarith
  let a (k : ℕ) : ℝ := -M+k*d
  have hmono {j k : ℕ} (h : j ≤ k) : spectralSubspace T (a j) ≤ spectralSubspace T (a k) := by
    refine spectralSubspace_mono hT (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hd.le))
    exact_mod_cast h
  let E (k : ℕ) := spectralSubspace T (a (k+1)) ⊓ (spectralSubspace T (a k))ᗮ
  let P (k : ℕ) := (spectralSubspace T (a k)).starProjection
  let q (k : ℕ) : H := P (k+1) x-P k x
  have hq (k : ℕ) : q k ∈ E k := by
    refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
      (hmono k.le_succ (Submodule.starProjection_apply_mem _ _)),?_⟩
    rw [SetLike.mem_coe,Submodule.mem_orthogonal]
    intro u hu
    change ⟪u,P (k+1) x-P k x⟫_ℝ=0
    have h₁ : ⟪u,P (k+1) x⟫_ℝ=⟪u,x⟫_ℝ := by
      rw [show ⟪u,P (k+1) x⟫_ℝ=⟪P (k+1) u,x⟫_ℝ from
        ((Submodule.starProjection_isSymmetric _) u x).symm,
        Submodule.starProjection_eq_self_iff.mpr (hmono k.le_succ hu)]
    have h₂ : ⟪u,P k x⟫_ℝ=⟪u,x⟫_ℝ := by
      rw [show ⟪u,P k x⟫_ℝ=⟪P k u,x⟫_ℝ from ((Submodule.starProjection_isSymmetric _) u x).symm,
        Submodule.starProjection_eq_self_iff.mpr hu]
    rw [inner_sub_right,h₁,h₂,sub_self]
  have hsum : ∑ k ∈ Finset.range n,q k=x := by
    rw [Finset.sum_range_sub fun k => P k x]
    have htop : spectralSubspace T (a n)=⊤ := by
      refine spectralSubspace_eq_top hT ?_
      have h : (n:ℝ)*d=2*M := mul_div_cancel₀ _ hn0.ne'
      change ‖T‖ < -M+n*d
      rw [h]
      dsimp only [M]
      linarith
    have hbot : spectralSubspace T (a 0)=⊥ := by
      refine spectralSubspace_eq_bot hT ?_
      change -M+((0:ℕ):ℝ)*d < -‖T‖
      rw [Nat.cast_zero,zero_mul,add_zero]
      dsimp only [M]
      linarith
    have h₁ : P n x=x := Submodule.starProjection_eq_self_iff.mpr (by
      rw [htop]
      exact Submodule.mem_top)
    have h₂ : P 0 x=0 := by
      have h : P 0 x ∈ (⊥ : Submodule ℝ H) :=
        (congrArg (fun S : Submodule ℝ H => P 0 x ∈ S) hbot).mp
          (Submodule.starProjection_apply_mem (spectralSubspace T (a 0)) x)
      exact (Submodule.mem_bot ℝ).mp h
    rw [h₁,h₂,sub_zero]
  let V := Submodule.span ℝ (q '' (Finset.range n : Set ℕ))
  have hV : FiniteDimensional ℝ V :=
    FiniteDimensional.span_of_finite ℝ ((Finset.range n).finite_toSet.image q)
  refine ⟨V,hV,?_,fun v hv => ?_⟩
  · rw [← hsum]
    exact Submodule.sum_mem _ fun k hk => Submodule.subset_span ⟨k,hk,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c : ℕ → ℝ,v=∑ k ∈ Finset.range n,c k • q k := by
    change v ∈ Submodule.span ℝ (q '' (Finset.range n : Set ℕ)) at hv
    obtain ⟨c,hcs,hc⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).mp hv
    refine ⟨c,?_⟩
    rw [← hc,Finsupp.linearCombination_apply]
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => ?_
    · exact (Finsupp.mem_supported ℝ c).mp hcs hk
    · change c k • q k=0
      rw [Finsupp.notMem_support_iff.mp hk,zero_smul]
  let t (k : ℕ) : ℝ := a k+d/2
  let y (k : ℕ) := c k • q k
  let z (k : ℕ) := T (y k)-t k • y k
  have hy (k : ℕ) : y k ∈ E k := (E k).smul_mem _ (hq k)
  have hinv (k : ℕ) : ∀ u ∈ E k,T u ∈ E k := by
    intro u hu
    refine ⟨spectralSubspace_invariant _ hu.1,?_⟩
    rw [SetLike.mem_coe,Submodule.mem_orthogonal]
    intro w hw
    have h : ⟪w,T u⟫_ℝ=⟪T w,u⟫_ℝ := (hT.isSymmetric w u).symm
    rw [h]
    exact Submodule.inner_right_of_mem_orthogonal (spectralSubspace_invariant _ hw) hu.2
  have hz (k : ℕ) : z k ∈ E k := (E k).sub_mem (hinv k _ (hy k)) ((E k).smul_mem _ (hy k))
  have hbound (k : ℕ) : ‖z k‖ ≤ δ*‖y k‖ := by
    let S : H →L[ℝ] H := T-t k • ContinuousLinearMap.id ℝ H
    have hS (u w : H) : ⟪S u,w⟫_ℝ=⟪u,S w⟫_ℝ := by
      change ⟪T u-t k • u,w⟫_ℝ=⟪u,T w-t k • w⟫_ℝ
      rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        show ⟪T u,w⟫_ℝ=⟪u,T w⟫_ℝ from hT.isSymmetric u w]
    have h : ‖S (y k)‖ ≤ (d/2)*‖y k‖ := by
      refine norm_le_of_abs_inner_le (E:=E k) hS
        (fun u hu => (E k).sub_mem (hinv k u hu) ((E k).smul_mem _ hu)) (by positivity)
        (fun u hu => ?_) (hy k)
      have h₁ := inner_le_of_mem hT _ hu.1
      have h₂ := le_inner_of_mem_orthogonal hT _ hu.2
      have h₃ : ⟪S u,u⟫_ℝ=⟪T u,u⟫_ℝ-t k*‖u‖^2 := by
        change ⟪T u-t k • u,u⟫_ℝ=_
        rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
      have h₄ : a (k+1)=a k+d := by
        change -M+((k+1 : ℕ):ℝ)*d=(-M+k*d)+d
        push_cast
        ring
      rw [h₄] at h₁
      rw [h₃,abs_le]
      dsimp only [t]
      constructor <;> nlinarith [sq_nonneg ‖u‖]
    exact h.trans (mul_le_mul_of_nonneg_right (le_trans (by linarith) hdδ) (norm_nonneg _))
  have horth {w : ℕ → H} (hw : ∀ k,w k ∈ E k) :
      ‖∑ k ∈ Finset.range n,w k‖^2=∑ k ∈ Finset.range n,‖w k‖^2 := by
    have h (j k : ℕ) (hjk : j<k) : ⟪w j,w k⟫_ℝ=0 :=
      Submodule.inner_right_of_mem_orthogonal (hmono hjk (hw j).1) (hw k).2
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [inner_sum,Finset.sum_eq_single j,real_inner_self_eq_norm_sq]
    · intro k _ hkj
      rcases lt_or_gt_of_ne hkj with hl | hl
      · rw [real_inner_comm]
        exact h k j hl
      · exact h j k hl
    · exact fun hn => (hn hj).elim
  refine ⟨∑ k ∈ Finset.range n,t k • y k,?_,?_⟩
  · exact Submodule.sum_mem _ fun k hk => V.smul_mem _ (V.smul_mem _
      (Submodule.subset_span ⟨k,hk,rfl⟩))
  have he : T v-∑ k ∈ Finset.range n,t k • y k=∑ k ∈ Finset.range n,z k := by
    rw [hc,map_sum,← Finset.sum_sub_distrib]
  rw [he]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ.le (norm_nonneg _))).mp ?_
  rw [mul_pow,horth hz,hc,horth hy,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2

def Diagonalizable (A : H →L[ℝ] H) : Prop :=
  ∃ (ι : Type u) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ),∀ i,A (b i)=μ i • b i

omit [CompleteSpace H] in
theorem exists_hilbertBasis_of_blocks {I : Type u} (A : H →L[ℝ] H)
    (hA : ∀ x y : H,⟪A x,y⟫_ℝ=⟪x,A y⟫_ℝ) (V : I → Submodule ℝ H)
    [∀ i,FiniteDimensional ℝ (V i)] (hinv : ∀ i,∀ x ∈ V i,A x ∈ V i)
    (horth : ∀ i j,i ≠ j → ∀ x ∈ V i,∀ y ∈ V j,⟪x,y⟫_ℝ=0) :
    ∃ (ι : Type u) (b : ι → H) (μ : ι → ℝ),Orthonormal ℝ b ∧ (∀ i,A (b i)=μ i • b i) ∧
      (∀ i,V i ≤ Submodule.span ℝ (range b)) ∧ ∀ j,∃ i,b j ∈ V i := by
  classical
  let S (i : I) : V i →ₗ[ℝ] V i := (A : H →ₗ[ℝ] H).restrict (hinv i)
  have hS (i : I) : (S i).IsSymmetric := fun x y => hA x y
  let e (i : I) := (hS i).eigenvectorBasis (n:=Module.finrank ℝ (V i)) rfl
  let b (j : Σ i,Fin (Module.finrank ℝ (V i))) : H := (e j.1 j.2 : H)
  refine ⟨Σ i,Fin (Module.finrank ℝ (V i)),b,
    fun j => (hS j.1).eigenvalues rfl j.2,⟨fun j => ?_,fun j k hjk => ?_⟩,fun j => ?_,
    fun i => ?_,fun j => ⟨j.1,(e j.1 j.2).property⟩⟩
  · exact (e j.1).orthonormal.1 j.2
  · obtain ⟨i,m⟩ := j
    obtain ⟨i',m'⟩ := k
    by_cases h : i=i'
    · subst i'
      exact (e i).orthonormal.2 fun hm => hjk (congrArg (Sigma.mk i) hm)
    · exact horth i i' h _ (e i m).property _ (e i' m').property
  · exact congrArg Subtype.val ((hS j.1).apply_eigenvectorBasis rfl j.2)
  · intro x hx
    have h := congrArg Subtype.val ((e i).sum_repr ⟨x,hx⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h
    change _=x at h
    rw [← h]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨i,m⟩,rfl⟩)

theorem diagonalizable_of_finite (A : H →L[ℝ] H) (hA : ∀ x y : H,⟪A x,y⟫_ℝ=⟪x,A y⟫_ℝ)
    (V : Submodule ℝ H) [FiniteDimensional ℝ V] (hinv : ∀ x ∈ V,A x ∈ V)
    (hz : ∀ x ∈ Vᗮ,A x=0) : Diagonalizable A := by
  classical
  obtain ⟨w,c,hc⟩ := exists_hilbertBasis ℝ (Vᗮ : Submodule ℝ H)
  obtain ⟨ι,b,μ,hb,he,hspan,hmem⟩ := exists_hilbertBasis_of_blocks (I:=PUnit.{u+1}) A hA
    (fun _ => V) (fun _ => hinv) fun i j h => absurd (Subsingleton.elim i j) h
  let f : ι ⊕ w → H := Sum.elim b fun i => (c i : H)
  have hf : Orthonormal ℝ f := by
    refine ⟨?_,?_⟩
    · rintro (i | i)
      · exact hb.1 i
      · exact c.orthonormal.1 i
    · rintro (i | i) (j | j) h
      · exact hb.2 fun hij => h (by rw [hij])
      · obtain ⟨_,hm⟩ := hmem i
        exact Submodule.inner_right_of_mem_orthogonal hm (c j).property
      · obtain ⟨_,hm⟩ := hmem j
        exact Submodule.inner_left_of_mem_orthogonal hm (c i).property
      · exact c.orthonormal.2 fun hij => h (by rw [hij])
  have htot : (Submodule.span ℝ (range f))ᗮ=⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    have hxV : x ∈ Vᗮ := by
      refine Submodule.orthogonal_le ?_ hx
      refine (hspan PUnit.unit).trans (Submodule.span_mono ?_)
      rintro _ ⟨i,rfl⟩
      exact ⟨Sum.inl i,rfl⟩
    have h₀ (i : w) : ⟪c i,(⟨x,hxV⟩ : ↥Vᗮ)⟫_ℝ=0 := by
      change ⟪(c i : H),x⟫_ℝ=0
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (show (c i : H) ∈ range f from ⟨Sum.inr i,rfl⟩)) hx
    have h₁ : c.repr ⟨x,hxV⟩=0 := by
      ext i
      rw [c.repr_apply_apply]
      exact h₀ i
    exact congrArg Subtype.val ((map_eq_zero_iff c.repr c.repr.injective).mp h₁)
  refine ⟨ι ⊕ w,HilbertBasis.mkOfOrthogonalEqBot hf htot,Sum.elim μ fun _ => 0,?_⟩
  rintro (i | i)
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact he i
  · rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    change A (c i)=(0:ℝ) • (c i : H)
    rw [zero_smul]
    exact hz _ (c i).property

include hT in
theorem exists_reducing_in (W : Submodule ℝ H) [CompleteSpace W] (x : H) {δ : ℝ} (hδ : 0<δ) :
    ∃ U : Submodule ℝ H,U ≤ W ∧ FiniteDimensional ℝ U ∧ W.starProjection x ∈ U ∧
      ∀ v ∈ U,∃ u ∈ U,‖W.starProjection (T v)-u‖ ≤ δ*‖v‖ := by
  let S : W →L[ℝ] W := W.orthogonalProjectionOnto.comp (T.comp W.subtypeL)
  have hS : IsSelfAdjoint S := by
    refine isSelfAdjoint_iff_isSymmetric.mpr fun u v => ?_
    change ⟪(W.orthogonalProjectionOnto (T u) : H),(v:H)⟫_ℝ=
      ⟪(u:H),(W.orthogonalProjectionOnto (T v) : H)⟫_ℝ
    have h₁ : ⟪(W.orthogonalProjectionOnto (T u) : H),(v:H)⟫_ℝ=⟪T u,(v:H)⟫_ℝ := by
      have h := Submodule.starProjection_inner_eq_zero (K:=W) (T u) v v.property
      rw [inner_sub_left,sub_eq_zero] at h
      exact h.symm
    have h₂ : ⟪(u:H),(W.orthogonalProjectionOnto (T v) : H)⟫_ℝ=⟪(u:H),T v⟫_ℝ := by
      have h := Submodule.starProjection_inner_eq_zero (K:=W) (T v) u u.property
      rw [inner_sub_left,sub_eq_zero] at h
      rw [real_inner_comm,real_inner_comm (T v)]
      exact h.symm
    rw [h₁,h₂]
    exact hT.isSymmetric _ _
  obtain ⟨V,hV,hx,h⟩ := exists_reducing hS (W.orthogonalProjectionOnto x) hδ
  refine ⟨V.map W.subtype,W.map_subtype_le V,inferInstance,⟨_,hx,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,hw,hb⟩ := h v hv
  exact ⟨w,⟨w,hw,rfl⟩,hb⟩

structure FiniteStage (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  space : Submodule ℝ H
  finite : FiniteDimensional ℝ space

instance (s : FiniteStage H) : FiniteDimensional ℝ s.space := s.finite

include hT in
theorem exists_next_stage (V : FiniteStage H) (x : H) {δ : ℝ} (hδ : 0<δ) :
    ∃ U : FiniteStage H,U.space ≤ V.spaceᗮ ∧ x-V.space.starProjection x ∈ U.space ∧
      ∀ v ∈ U.space,∃ u ∈ U.space,‖(T v-V.space.starProjection (T v))-u‖ ≤ δ*‖v‖ := by
  obtain ⟨U,h₁,h₂,h₃,h₄⟩ := exists_reducing_in hT V.spaceᗮ x hδ
  have hp (y : H) : V.spaceᗮ.starProjection y=y-V.space.starProjection y :=
    Submodule.starProjection_orthogonal_val y
  refine ⟨⟨U,h₂⟩,h₁,?_,fun v hv => ?_⟩
  · rwa [← hp]
  · obtain ⟨u,hu,hb⟩ := h₄ v hv
    exact ⟨u,hu,by rwa [← hp]⟩

include hT in
theorem weyl_vonNeumann [SeparableSpace H] {ε : ℝ} (hε : 0<ε) :
    ∃ (D : H →L[ℝ] H) (K : ℕ → H →L[ℝ] H),Diagonalizable D ∧ IsSelfAdjoint D ∧
      (∀ n,Diagonalizable (K n)) ∧ (∀ n,IsSelfAdjoint (K n)) ∧ Summable (fun n => ‖K n‖) ∧
      ∑' n,‖K n‖ ≤ ε ∧ HasSum K (T-D) := by
  classical
  let e := denseSeq H
  let δ (n : ℕ) : ℝ := ε/4*(1/2)^n
  have hδ (n : ℕ) : 0<δ n := by positivity
  choose next hnext using fun (n : ℕ) (V : FiniteStage H) => exists_next_stage hT V (e n) (hδ n)
  obtain ⟨V,hV0,hV⟩ : ∃ V : ℕ → FiniteStage H,(V 0).space=⊥ ∧
      ∀ n,(V (n+1)).space=(V n).space ⊔ (next n (V n)).space := by
    refine ⟨Nat.rec (motive:=fun _ => FiniteStage H) ⟨⊥,finiteDimensional_bot ℝ H⟩
      fun m W => ⟨W.space ⊔ (next m W).space,Submodule.finiteDimensional_sup _ _⟩,rfl,fun _ => rfl⟩
  let U (n : ℕ) : FiniteStage H := next n (V n)
  have hmono {m n : ℕ} (h : m ≤ n) : (V m).space ≤ (V n).space := by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_sup_left.trans_eq (hV _).symm)
  have hUV (n : ℕ) : (U n).space ≤ (V n).spaceᗮ := (hnext n (V n)).1
  have hUnext (n : ℕ) : (U n).space ≤ (V (n+1)).space := le_sup_right.trans_eq (hV n).symm
  have horth {m n : ℕ} (h : m ≠ n) {x y : H} (hx : x ∈ (U m).space) (hy : y ∈ (U n).space) :
      ⟪x,y⟫_ℝ=0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Submodule.inner_right_of_mem_orthogonal (hmono h (hUnext m hx)) (hUV n hy)
    · exact Submodule.inner_left_of_mem_orthogonal (hmono h (hUnext n hy)) (hUV m hx)
  let P (n : ℕ) : H →L[ℝ] H := (V n).space.starProjection
  let Q (n : ℕ) : H →L[ℝ] H := (U n).space.starProjection
  have hPm (n : ℕ) (x : H) : P n x ∈ (V n).space := (V n).space.starProjection_apply_mem x
  have he (n : ℕ) : e n ∈ (V (n+1)).space := by
    have h := (V (n+1)).space.add_mem (hmono n.le_succ (hPm n (e n)))
      (hUnext n (hnext n (V n)).2.1)
    change P n (e n)+(e n-P n (e n)) ∈ (V (n+1)).space at h
    rwa [add_sub_cancel] at h
  have hPsucc (n : ℕ) (x : H) : P (n+1) x=P n x+Q n x := by
    refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
    · exact (V (n+1)).space.add_mem (hmono n.le_succ ((V n).space.starProjection_apply_mem x))
        (hUnext n ((U n).space.starProjection_apply_mem x))
    · rw [hV,← Submodule.inf_orthogonal]
      refine ⟨?_,?_⟩
      · rw [show x-(P n x+Q n x)=(x-P n x)-Q n x by abel]
        exact Submodule.sub_mem _ ((V n).space.sub_starProjection_mem_orthogonal x)
          (hUV n ((U n).space.starProjection_apply_mem x))
      · rw [show x-(P n x+Q n x)=(x-Q n x)-P n x by abel]
        refine Submodule.sub_mem _ ((U n).space.sub_starProjection_mem_orthogonal x) ?_
        rw [Submodule.mem_orthogonal]
        intro u hu
        exact Submodule.inner_left_of_mem_orthogonal ((V n).space.starProjection_apply_mem x)
          (hUV n hu)
  let C (n : ℕ) : H →L[ℝ] H := ((1-P (n+1)).comp T).comp (Q n)
  have hC (n : ℕ) : ‖C n‖ ≤ δ n := by
    refine opNorm_le_bound _ (hδ n).le fun x => ?_
    obtain ⟨u,hu,hb⟩ := (hnext n (V n)).2.2 (Q n x) ((U n).space.starProjection_apply_mem x)
    have h₁ : C n x=(T (Q n x)-P n (T (Q n x)))-Q n (T (Q n x)-P n (T (Q n x))) := by
      change T (Q n x)-P (n+1) (T (Q n x))=_
      have h₀ : Q n (P n (T (Q n x)))=0 :=
        (Submodule.starProjection_apply_eq_zero_iff _).mpr (by
          rw [Submodule.mem_orthogonal]
          intro w hw
          exact Submodule.inner_left_of_mem_orthogonal
            ((V n).space.starProjection_apply_mem _) (hUV n hw))
      rw [hPsucc,map_sub,h₀,sub_zero]
      abel
    have h₂ : (U n).space.starProjection u=u := Submodule.starProjection_eq_self_iff.mpr hu
    let w := (T (Q n x)-P n (T (Q n x)))-u
    have h₃ : C n x=w-Q n w := by
      have hw : w-Q n w=(T (Q n x)-P n (T (Q n x)))-Q n (T (Q n x)-P n (T (Q n x))) := by
        dsimp only [w]
        rw [map_sub (Q n) (T (Q n x)-P n (T (Q n x))) u,show Q n u=u from h₂]
        abel
      rw [h₁,hw]
    have h₄ : ‖w-Q n w‖ ≤ ‖w‖ := by
      have h := (U n).spaceᗮ.norm_starProjection_apply_le w
      rwa [Submodule.starProjection_orthogonal_val] at h
    rw [h₃]
    exact h₄.trans (hb.trans (mul_le_mul_of_nonneg_left
      ((U n).space.norm_starProjection_apply_le x) (hδ n).le))
  let K (n : ℕ) : H →L[ℝ] H := C n+adjoint (C n)
  have hKsa (n : ℕ) : IsSelfAdjoint (K n) := by
    have h := IsSelfAdjoint.add_star_self (C n)
    rwa [star_eq_adjoint] at h
  have hKn (n : ℕ) : ‖K n‖ ≤ ε/2*(1/2)^n := by
    refine (norm_add_le _ _).trans ?_
    have h : ‖adjoint (C n)‖=‖C n‖ := adjoint.norm_map _
    rw [h]
    refine (add_le_add (hC n) (hC n)).trans (le_of_eq ?_)
    dsimp only [δ]
    ring
  have hgeo : HasSum (fun n : ℕ => ε/2*(1/2:ℝ)^n) ε := by
    have h := hasSum_geometric_two.mul_left (ε/2)
    rwa [div_mul_cancel₀ ε two_ne_zero] at h
  have hsum : Summable fun n => ‖K n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hKn hgeo.summable
  have hKs : Summable K := Summable.of_norm hsum
  let D := T-∑' n,K n
  have hD : IsSelfAdjoint D := by
    refine hT.sub ?_
    change star (∑' n,K n)=∑' n,K n
    rw [tsum_star]
    exact tsum_congr fun n => (hKsa n).star_eq
  have hQz {m n : ℕ} (h : m ≠ n) {v : H} (hv : v ∈ (U m).space) : Q n v=0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr (by
      rw [Submodule.mem_orthogonal]
      intro w hw
      exact horth (Ne.symm h) hw hv)
  have hPU {m n : ℕ} (h : n ≤ m) {v : H} (hv : v ∈ (U m).space) : P n v=0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).mpr
      (Submodule.orthogonal_le (hmono h) (hUV m hv))
  have hPP (n : ℕ) (x : H) : ∑ k ∈ Finset.range n,Q k x=P n x := by
    induction n with
    | zero =>
      have h : P 0 x=0 := by
        have h : P 0 x ∈ (⊥ : Submodule ℝ H) :=
          (congrArg (fun S : Submodule ℝ H => P 0 x ∈ S) hV0).mp (hPm 0 x)
        exact (Submodule.mem_bot ℝ).mp h
      rw [Finset.sum_range_zero,h]
    | succ n ih => rw [Finset.sum_range_succ,ih,hPsucc]
  have hadj (n : ℕ) (x : H) : adjoint (C n) x=Q n (T (x-P (n+1) x)) := by
    refine ext_inner_right ℝ fun y => ?_
    rw [adjoint_inner_left]
    change ⟪x,(1-P (n+1)) (T (Q n y))⟫_ℝ=⟪Q n (T (x-P (n+1) x)),y⟫_ℝ
    have h₁ : ⟪x,(1-P (n+1)) (T (Q n y))⟫_ℝ=⟪x-P (n+1) x,T (Q n y)⟫_ℝ := by
      change ⟪x,T (Q n y)-P (n+1) (T (Q n y))⟫_ℝ=_
      rw [inner_sub_right,inner_sub_left,
        show ⟪x,P (n+1) (T (Q n y))⟫_ℝ=⟪P (n+1) x,T (Q n y)⟫_ℝ from
          ((Submodule.starProjection_isSymmetric _) _ _).symm]
    rw [h₁,show ⟪x-P (n+1) x,T (Q n y)⟫_ℝ=⟪T (x-P (n+1) x),Q n y⟫_ℝ from
      (hT.isSymmetric _ _).symm]
    exact ((Submodule.starProjection_isSymmetric _) _ _).symm
  have hDU (m : ℕ) : ∀ v ∈ (U m).space,D v ∈ (U m).space := by
    intro v hv
    have h₀ : (∑' n,K n) v=∑' n,K n v :=
      (ContinuousLinearMap.apply ℝ H v).map_tsum hKs
    have h₁ (n : ℕ) (hn : n ∉ Finset.range (m+1)) : K n v=0 := by
      rw [Finset.mem_range,not_lt] at hn
      have hnm : m ≠ n := by omega
      change C n v+adjoint (C n) v=0
      have h₂ : C n v=0 := by
        change (1-P (n+1)) (T (Q n v))=0
        rw [hQz hnm hv,map_zero,map_zero]
      have h₃ : adjoint (C n) v=0 := by
        rw [hadj,show P (n+1) v=v from Submodule.starProjection_eq_self_iff.mpr
          (hmono (show m+1 ≤ n+1 by omega) (hUnext m hv)),sub_self,map_zero,map_zero]
      rw [h₂,h₃,add_zero]
    have h₂ : ∑ n ∈ Finset.range (m+1),C n v=C m v := by
      refine Finset.sum_eq_single_of_mem m (Finset.self_mem_range_succ m) fun n _ hn => ?_
      change (1-P (n+1)) (T (Q n v))=0
      rw [hQz (Ne.symm hn) hv,map_zero,map_zero]
    have h₃ : ∑ n ∈ Finset.range (m+1),adjoint (C n) v=P m (T v) := by
      rw [Finset.sum_range_succ]
      have h₄ : adjoint (C m) v=0 := by
        rw [hadj,show P (m+1) v=v from Submodule.starProjection_eq_self_iff.mpr (hUnext m hv),
          sub_self,map_zero,map_zero]
      have h₅ (n : ℕ) (hn : n ∈ Finset.range m) : adjoint (C n) v=Q n (T v) := by
        have hnm : n+1 ≤ m := Finset.mem_range.mp hn
        rw [hadj,hPU (m:=m) (n:=n+1) hnm hv,sub_zero]
      rw [h₄,add_zero,Finset.sum_congr rfl h₅,hPP]
    have h₄ : D v=Q m (T v) := by
      have h₅ : C m v=T v-P (m+1) (T v) := by
        change T (Q m v)-P (m+1) (T (Q m v))=_
        rw [show Q m v=v from Submodule.starProjection_eq_self_iff.mpr hv]
      change T v-(∑' n,K n) v=_
      rw [h₀,tsum_eq_sum h₁,show ∑ n ∈ Finset.range (m+1),K n v=
        ∑ n ∈ Finset.range (m+1),C n v+∑ n ∈ Finset.range (m+1),adjoint (C n) v from
        Finset.sum_add_distrib,h₂,h₃,h₅,hPsucc]
      abel
    rw [h₄]
    exact (U m).space.starProjection_apply_mem _
  have hDdiag : Diagonalizable D := by
    obtain ⟨ι,b,μ,hb,heig,hspan,_⟩ := exists_hilbertBasis_of_blocks (I:=ULift.{u} ℕ) D
      (fun x y => hD.isSymmetric x y) (fun n => (U n.down).space) (fun n => hDU n.down)
      (fun m n h x hx y hy => horth (fun hmn => h (ULift.down_injective hmn)) hx hy)
    have hVspan (n : ℕ) : (V n).space ≤ Submodule.span ℝ (range b) := by
      induction n with
      | zero => exact hV0.le.trans bot_le
      | succ n ih => exact (hV n).le.trans (sup_le ih (hspan ⟨n⟩))
    have htot : (Submodule.span ℝ (range b))ᗮ=⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
      have h₀ (n : ℕ) : ⟪e n,x⟫_ℝ=0 :=
        Submodule.inner_right_of_mem_orthogonal (hVspan (n+1) (he n)) hx
      have h₁ : (fun y : H => ⟪y,x⟫_ℝ)=fun _ => 0 :=
        (denseRange_denseSeq H).equalizer (continuous_id.inner continuous_const) continuous_const
          (funext h₀)
      exact inner_self_eq_zero.mp (congrFun h₁ x)
    refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot hb htot,μ,fun i => ?_⟩
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    exact heig i
  have hKdiag (n : ℕ) : Diagonalizable (K n) := by
    let W : Submodule ℝ H := (U n).space ⊔ (U n).space.map (C n : H →ₗ[ℝ] H)
    have hW : FiniteDimensional ℝ W := inferInstance
    have hCW (x : H) : C n x ∈ W := by
      refine Submodule.mem_sup_right ⟨Q n x,(U n).space.starProjection_apply_mem x,?_⟩
      change (1-P (n+1)) (T (Q n (Q n x)))=(1-P (n+1)) (T (Q n x))
      rw [show Q n (Q n x)=Q n x from Submodule.starProjection_eq_self_iff.mpr
        ((U n).space.starProjection_apply_mem x)]
    have hCs (x : H) : adjoint (C n) x ∈ W := by
      rw [hadj]
      exact Submodule.mem_sup_left ((U n).space.starProjection_apply_mem _)
    refine diagonalizable_of_finite (K n) (fun x y => (hKsa n).isSymmetric x y) W
      (fun x _ => W.add_mem (hCW x) (hCs x)) fun x hx => ?_
    refine (inner_self_eq_zero (𝕜:=ℝ)).mp ?_
    have h : ⟪K n x,K n x⟫_ℝ=⟪x,K n (K n x)⟫_ℝ := (hKsa n).isSymmetric _ _
    rw [h]
    exact Submodule.inner_left_of_mem_orthogonal (W.add_mem (hCW _) (hCs _)) hx
  refine ⟨D,K,hDdiag,hD,hKdiag,hKsa,hsum,?_,?_⟩
  · exact (hsum.tsum_le_tsum hKn hgeo.summable).trans_eq hgeo.tsum_eq
  · rw [show T-D=∑' n,K n from sub_sub_cancel _ _]
    exact hKs.hasSum

end WeylVonNeumann

end Bost.Amenable.HigsonKasparov
