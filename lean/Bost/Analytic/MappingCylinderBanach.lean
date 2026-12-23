module

public import Bost.Analytic.KasparovPathAction
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open scoped unitInterval

namespace Bost.Analytic

variable {𝕜 A B : Type*} [RCLike 𝕜]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    [NonUnitalNormedRing B] [NormedSpace 𝕜 B]
    [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]

def mappingCylinder (f : A →ₙₐ[𝕜] B) : NonUnitalSubalgebra 𝕜 (A × C(I,B)) where
  carrier := {x | x.2 1=f x.1}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change x.2 1=f x.1 at hx
    change y.2 1=f y.1 at hy
    change x.2 1+y.2 1=f (x.1+y.1)
    rw [hx,hy,map_add]
  mul_mem' := by
    intro x y hx hy
    change x.2 1=f x.1 at hx
    change y.2 1=f y.1 at hy
    change x.2 1*y.2 1=f (x.1*y.1)
    rw [hx,hy,map_mul]
  smul_mem' r := by
    intro x hx
    change x.2 1=f x.1 at hx
    change r • x.2 1=f (r • x.1)
    rw [hx,map_smul]

variable (f : A →ₙₐ[𝕜] B)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem mappingCylinder_closed (hf : Continuous f) : IsClosed (mappingCylinder f : Set (A × C(I,B))) :=
  isClosed_eq ((continuous_eval_const (1 : I)).comp continuous_snd) (hf.comp continuous_fst)

namespace MappingCylinder

def project : ↥(mappingCylinder f) →ₙₐ[𝕜] A where
  toFun x := x.val.1
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def const : A →ₙₐ[𝕜] ↥(mappingCylinder f) where
  toFun a := ⟨(a,ContinuousMap.const I (f a)),rfl⟩
  map_mul' a b := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => map_mul f a b))
  map_zero' := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => map_zero f))
  map_add' a b := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => map_add f a b))
  map_smul' r a := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => map_smul f r a))

def head : ↥(mappingCylinder f) →ₙₐ[𝕜] B where
  toFun x := x.val.2 0
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem project_const (a : A) : project f (const f a)=a := rfl
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem head_const (a : A) : head f (const f a)=f a := rfl

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem project_norm_le (x : mappingCylinder f) : ‖project f x‖ ≤ ‖x‖ :=
  le_max_left _ _

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem head_norm_le (x : mappingCylinder f) : ‖head f x‖ ≤ ‖x‖ :=
  (x.val.2.norm_coe_le_norm 0).trans (le_max_right _ _)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem const_norm_eq (hf : ∀ a, ‖f a‖ ≤ ‖a‖) (a : A) : ‖const f a‖=‖a‖ := by
  change max ‖a‖ ‖ContinuousMap.const I (f a)‖=‖a‖
  exact max_eq_left ((ContinuousMap.norm_le _ (norm_nonneg a)).mpr (fun _ => hf a))

def cone : NonUnitalSubalgebra 𝕜 ↥(mappingCylinder f) where
  carrier := {x | head f x=0}
  zero_mem' := map_zero (head f)
  add_mem' := by
    intro x y hx hy
    change head f x=0 at hx
    change head f y=0 at hy
    change head f (x+y)=0
    rw [map_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx _
    change head f x=0 at hx
    change head f (x*y)=0
    rw [map_mul,hx,zero_mul]
  smul_mem' r := by
    intro x hx
    change head f x=0 at hx
    change head f (r • x)=0
    rw [map_smul,hx,smul_zero]

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem cone_closed : IsClosed (cone f : Set ↥(mappingCylinder f)) :=
  isClosed_singleton.preimage ((continuous_eval_const (0 : I)).comp
    (continuous_snd.comp continuous_subtype_val))

def coneInclusion : ↥(cone f) →ₙₐ[𝕜] ↥(mappingCylinder f) :=
  NonUnitalSubalgebraClass.subtype (cone f)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem coneInclusion_isometry : Isometry (coneInclusion f) := isometry_subtype_coe
omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem head_coneInclusion (x : cone f) : head f (coneInclusion f x)=0 := x.property

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem exists_coneInclusion_preimage (x : mappingCylinder f) (hx : head f x=0) :
    ∃ y : cone f, coneInclusion f y=x := ⟨⟨x,hx⟩,rfl⟩

def endpointWeight : C(I,𝕜) :=
  ⟨fun t => ((1-t.val : ℝ) : 𝕜),RCLike.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)⟩

theorem endpointWeight_norm_le (t : I) : ‖endpointWeight (𝕜 := 𝕜) t‖ ≤ 1 := by
  change ‖((1-t.val : ℝ) : 𝕜)‖ ≤ 1
  rw [RCLike.norm_ofReal,abs_of_nonneg (sub_nonneg.mpr t.2.2)]
  exact sub_le_self _ t.2.1

def headSection : B →L[𝕜] ↥(mappingCylinder f) :=
  let l : B →ₗ[𝕜] ↥(mappingCylinder f) :=
    { toFun := fun b => ⟨(0,⟨fun t => endpointWeight (𝕜 := 𝕜) t • b,
        (endpointWeight (𝕜 := 𝕜)).continuous.smul continuous_const⟩),by
          change endpointWeight (𝕜 := 𝕜) 1 • b=f 0
          simp [endpointWeight]⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (zero_add 0).symm
        (ContinuousMap.ext fun t => smul_add (endpointWeight (𝕜 := 𝕜) t) x y))
      map_smul' := fun r x => Subtype.ext (Prod.ext (smul_zero r).symm
        (ContinuousMap.ext fun t => smul_comm (endpointWeight (𝕜 := 𝕜) t) r x)) }
  l.mkContinuous 1 fun b => by
    change max (‖(0 : A)‖) ‖(l b).val.2‖ ≤ 1*‖b‖
    rw [norm_zero,one_mul]
    refine max_le (norm_nonneg b) ((ContinuousMap.norm_le _ (norm_nonneg b)).mpr fun t => ?_)
    change ‖endpointWeight (𝕜 := 𝕜) t • b‖ ≤ ‖b‖
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (endpointWeight_norm_le (𝕜 := 𝕜) t)
      (norm_nonneg b)).trans_eq (one_mul _)

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
@[simp] theorem head_headSection (b : B) : head f (headSection f b)=b := by
  change endpointWeight (𝕜 := 𝕜) 0 • b=b
  simp [endpointWeight]

def slidingParameter (t s : I) : I :=
  ⟨t.val+(1-t.val)*s.val,add_nonneg t.2.1 (mul_nonneg (sub_nonneg.mpr t.2.2) s.2.1),by
    have h := mul_le_of_le_one_right (sub_nonneg.mpr t.2.2) s.2.2
    linarith⟩

theorem slidingParameter_continuous : Continuous fun p : I × I => slidingParameter p.1 p.2 :=
  (((continuous_subtype_val.comp continuous_fst).add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)))).subtype_mk _

theorem slidingParameter_at_one (t : I) : slidingParameter t 1=1 := by
  apply Subtype.ext
  change t.val+(1-t.val)*1=1
  ring

def slide (t : I) : ↥(mappingCylinder f) →ₙₐ[𝕜] ↥(mappingCylinder f) where
  toFun x := ⟨(x.val.1,x.val.2.comp
    ⟨slidingParameter t,slidingParameter_continuous.comp (continuous_const.prodMk continuous_id)⟩),by
      change x.val.2 (slidingParameter t 1)=f x.val.1
      rw [slidingParameter_at_one]
      exact x.property⟩
  map_mul' _ _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))
  map_zero' := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))
  map_add' _ _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => rfl))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem slide_norm_le (t : I) (x : mappingCylinder f) : ‖slide f t x‖ ≤ ‖x‖ := by
  change max ‖x.val.1‖ ‖(slide f t x).val.2‖ ≤ max ‖x.val.1‖ ‖x.val.2‖
  refine max_le (le_max_left _ _) (((ContinuousMap.norm_le _ (norm_nonneg x.val.2)).mpr
    (fun s => x.val.2.norm_coe_le_norm (slidingParameter t s))).trans (le_max_right _ _))

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem slide_zero (x : mappingCylinder f) : slide f 0 x=x := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
  change x.val.2 (slidingParameter 0 s)=x.val.2 s
  congr 1
  apply Subtype.ext
  change 0+(1-0)*s.val=s.val
  simp

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem slide_one (x : mappingCylinder f) : slide f 1 x=const f (project f x) := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun s => ?_)
  change x.val.2 (slidingParameter 1 s)=f x.val.1
  have hs : slidingParameter 1 s=1 := by
    apply Subtype.ext
    change 1+(1-1)*s.val=1
    simp
  rw [hs]
  exact x.property

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] in
theorem slide_continuous : Continuous fun p : I × ↥(mappingCylinder f) => slide f p.1 p.2 := by
  apply Continuous.subtype_mk
  refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous fun p : (I × ↥(mappingCylinder f)) × I => slidingParameter p.1.1 p.2 :=
    slidingParameter_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk h)

end MappingCylinder

end Bost.Analytic
