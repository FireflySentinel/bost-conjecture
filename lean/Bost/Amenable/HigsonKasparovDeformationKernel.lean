module

public import Bost.Amenable.HigsonKasparovDeformationEvaluation

@[expose] public noncomputable section

open Set Filter Topology Metric ContinuousLinearMap MeasureTheory
open scoped ZeroAtInfty BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

abbrev ClosedTime := Set.Icc (0:ℝ) 1

def initialTime : ClosedTime := ⟨0,by norm_num⟩
def finalTime : ClosedTime := ⟨1,by norm_num⟩
def closedTime (a : Time) : ClosedTime := ⟨a,a.property.1.le,a.property.2⟩

local instance : Nonempty ClosedTime := ⟨initialTime⟩

theorem closedTime_tendsto_initial :
    Tendsto closedTime zeroFilter (𝓝 initialTime) :=
  tendsto_subtype_rng.mpr time_tendsto_zero

theorem eventually_near_zero {p : Time → Prop} (hp : ∀ᶠ a in zeroFilter,p a) :
    ∃ δ > 0, ∀ a : Time, (a:ℝ) < δ → p a := by
  obtain ⟨δ,hδ,hball⟩ := (Metric.nhds_basis_ball.comap ((↑) : Time → ℝ)).eventually_iff.mp hp
  refine ⟨δ,hδ,fun a ha => hball (x:=a) ?_⟩
  change dist (a:ℝ) 0 < δ
  simpa only [Real.dist_eq,sub_zero,abs_of_pos a.property.1] using ha

variable {B : Type*} [NormedAddCommGroup B]

def extensionValue (f : Time →ᵇ B) (a : ClosedTime) : B :=
  if h : 0 < (a:ℝ) then f ⟨a,h,a.property.2⟩ else 0

theorem extensionValue_initial (f : Time →ᵇ B) : extensionValue f initialTime=0 := by
  simp [extensionValue,initialTime]

theorem extensionValue_positive (f : Time →ᵇ B) (a : Time) :
    extensionValue f (closedTime a)=f a := by
  exact dite_eq_left a.property.1

theorem continuous_extensionValue (f : Time →ᵇ B)
    (hf : Tendsto (fun a : Time => f a) zeroFilter (𝓝 0)) :
    Continuous (extensionValue f) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  by_cases ha : 0 < (a:ℝ)
  · let a' : Time := ⟨a,ha,a.property.2⟩
    obtain ⟨δ,hδ,hclose⟩ :=
      Metric.continuousAt_iff.mp (f.continuous.continuousAt : ContinuousAt f a') ε hε
    refine ⟨min δ (a:ℝ),lt_min hδ ha,fun b hb => ?_⟩
    have hb' : 0 < (b:ℝ) := by
      have hd : |(b:ℝ)-(a:ℝ)| < (a:ℝ) := by
        rw [← Real.dist_eq]
        exact (show dist (b:ℝ) (a:ℝ) < min δ (a:ℝ) from hb).trans_le (min_le_right _ _)
      have h := (abs_lt.mp hd).1
      linarith
    have hd : dist (⟨b,hb',b.property.2⟩ : Time) a' < δ :=
      (show dist (b:ℝ) (a:ℝ) < min δ (a:ℝ) from hb).trans_le (min_le_left _ _)
    simpa only [extensionValue,dite_eq_left ha,dite_eq_left hb'] using hclose hd
  · have ha' : a=initialTime := Subtype.ext (le_antisymm (le_of_not_gt ha) a.property.1)
    subst a
    rw [extensionValue_initial]
    obtain ⟨δ,hδ,hnear⟩ := eventually_near_zero (Metric.tendsto_nhds.mp hf ε hε)
    refine ⟨δ,hδ,fun b hb => ?_⟩
    by_cases hb' : 0 < (b:ℝ)
    · rw [extensionValue,dite_eq_left hb']
      apply hnear ⟨b,hb',b.property.2⟩
      have hd : dist (b:ℝ) 0 < δ := hb
      simpa only [Real.dist_eq,sub_zero,abs_of_pos hb'] using hd
    · rw [extensionValue,dite_eq_right hb',dist_self]
      exact hε

def extensionMap (f : Time →ᵇ B) (hf : Tendsto (fun a : Time => f a) zeroFilter (𝓝 0)) :
    C(ClosedTime,B) :=
  ⟨extensionValue f,continuous_extensionValue f hf⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def deformationKernel : NonUnitalStarSubalgebra ℂ (DeformationAlgebra E) where
  carrier := {x | evaluationZero x=0}
  zero_mem' := map_zero evaluationZero
  add_mem' := by
    intro x y hx hy
    change evaluationZero x=0 at hx
    change evaluationZero y=0 at hy
    change evaluationZero (x+y)=0
    rw [map_add,hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy
    change evaluationZero x=0 at hx
    change evaluationZero y=0 at hy
    change evaluationZero (x*y)=0
    rw [map_mul,hx,hy,mul_zero]
  smul_mem' := by
    intro c x hx
    change evaluationZero x=0 at hx
    change evaluationZero (c • x)=0
    rw [map_smul,hx,smul_zero]
  star_mem' := by
    intro x hx
    change evaluationZero x=0 at hx
    change evaluationZero (star x)=0
    rw [map_star,hx,star_zero]

abbrev Kernel := (deformationKernel : NonUnitalStarSubalgebra ℂ (DeformationAlgebra E))

theorem kernel_tendsto_zero (x : Kernel (E:=E)) :
    Tendsto (fun a => x.val.val.2 a) zeroFilter (𝓝 0) :=
  ((zero_fiber_iff x.property).mp x.val.property).2

abbrev CompactOps := compactOperators E

def compactCone : NonUnitalStarSubalgebra ℂ C(ClosedTime,CompactOps (E:=E)) where
  carrier := {f | f initialTime=0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x initialTime=0 at hx
    change y initialTime=0 at hy
    change x initialTime+y initialTime=0
    rw [hx,hy,add_zero]
  mul_mem' := by
    intro x y hx hy
    change x initialTime=0 at hx
    change y initialTime=0 at hy
    change x initialTime*y initialTime=0
    rw [hx,hy,mul_zero]
  smul_mem' := by
    intro c x hx
    change x initialTime=0 at hx
    change c • x initialTime=0
    rw [hx,smul_zero]
  star_mem' := by
    intro x hx
    change x initialTime=0 at hx
    change star (x initialTime)=0
    rw [hx,star_zero]

abbrev Cone := (compactCone : NonUnitalStarSubalgebra ℂ C(ClosedTime,CompactOps (E:=E)))

instance coneContinuousStar : ContinuousStar (Cone (E:=E)) :=
  ⟨(continuous_star.comp continuous_subtype_val).subtype_mk _⟩

theorem kernelExtensionCompact (x : Kernel (E:=E)) (a : ClosedTime) :
    IsCompactOperator (extensionValue x.val.val.2 a : Operators E) := by
  by_cases h : 0 < (a:ℝ)
  · rw [extensionValue,dite_eq_left h]
    exact deformation_compact x.val.property ⟨a,h,a.property.2⟩
  · rw [extensionValue,dite_eq_right h]
    exact isCompactOperator_zero

def kernelExtension (x : Kernel (E:=E)) : C(ClosedTime,CompactOps (E:=E)) :=
  ⟨fun a => ⟨extensionValue x.val.val.2 a,kernelExtensionCompact x a⟩,
    (continuous_extensionValue x.val.val.2 (kernel_tendsto_zero x)).subtype_mk _⟩

def kernelToCone (x : Kernel (E:=E)) : Cone (E:=E) :=
  ⟨kernelExtension x,Subtype.ext (extensionValue_initial x.val.val.2)⟩

def conePositive (f : Cone (E:=E)) : Time →ᵇ Operators E :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun a => (f.val (closedTime a)).val,
      continuous_subtype_val.comp (f.val.continuous.comp
        (continuous_subtype_val.subtype_mk _))⟩
    (2*‖f‖) fun a b => by
      rw [dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (f.val.norm_coe_le_norm _) (f.val.norm_coe_le_norm _))

theorem conePositive_tendsto_zero (f : Cone (E:=E)) :
    Tendsto (fun a => conePositive f a) zeroFilter (𝓝 0) := by
  have ht := (f.val.continuous.tendsto initialTime).comp closedTime_tendsto_initial
  change Tendsto (fun a => f.val (closedTime a)) zeroFilter (𝓝 (f.val initialTime)) at ht
  rw [show f.val initialTime=0 from f.property] at ht
  exact (continuous_subtype_val.tendsto (0 : CompactOps (E:=E))).comp ht

def coneToKernel (f : Cone (E:=E)) : Kernel (E:=E) :=
  ⟨⟨(0,conePositive f),vanishing_in_deformation _ ⟨rfl,conePositive_tendsto_zero f⟩
    (fun a => (f.val (closedTime a)).property)⟩,rfl⟩

theorem coneToKernel_kernelToCone (x : Kernel (E:=E)) : coneToKernel (kernelToCone x)=x := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact x.property.symm
  · apply BoundedContinuousFunction.ext
    intro a
    change extensionValue x.val.val.2 (closedTime a)=x.val.val.2 a
    exact extensionValue_positive _ _

theorem kernelToCone_coneToKernel (f : Cone (E:=E)) : kernelToCone (coneToKernel f)=f := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro a
  apply Subtype.ext
  change extensionValue (conePositive f) a=(f.val a).val
  by_cases ha : 0 < (a:ℝ)
  · rw [extensionValue,dite_eq_left ha]
    rfl
  · have he : a=initialTime := Subtype.ext (le_antisymm (le_of_not_gt ha) a.property.1)
    subst a
    rw [extensionValue_initial,show f.val initialTime=0 from f.property]
    rfl

theorem kernelToCone_apply (x : Kernel (E:=E)) (a : ClosedTime) :
    ((kernelToCone x).val a).val = extensionValue x.val.val.2 a := rfl

def kernelConeEquiv : Kernel (E:=E) ≃⋆ₐ[ℂ] Cone (E:=E) where
  toFun := kernelToCone
  invFun := coneToKernel
  left_inv := coneToKernel_kernelToCone
  right_inv := kernelToCone_coneToKernel
  map_mul' x y := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change extensionValue (x*y).val.val.2 a=
      extensionValue x.val.val.2 a*extensionValue y.val.val.2 a
    by_cases h : 0 < (a:ℝ)
    · simp only [extensionValue,dite_eq_left h]
      rfl
    · simp only [extensionValue,dite_eq_right h,mul_zero]
  map_add' x y := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change extensionValue (x+y).val.val.2 a=
      extensionValue x.val.val.2 a+extensionValue y.val.val.2 a
    by_cases h : 0 < (a:ℝ)
    · simp only [extensionValue,dite_eq_left h]
      rfl
    · simp only [extensionValue,dite_eq_right h,add_zero]
  map_smul' c x := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change extensionValue (c • x).val.val.2 a=c • extensionValue x.val.val.2 a
    by_cases h : 0 < (a:ℝ)
    · simp only [extensionValue,dite_eq_left h]
      rfl
    · simp only [extensionValue,dite_eq_right h]
      exact (smul_zero (A:=Operators E) c).symm
  map_star' x := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    change extensionValue (star x).val.val.2 a=star (extensionValue x.val.val.2 a)
    by_cases h : 0 < (a:ℝ)
    · simp only [extensionValue,dite_eq_left h]
      rfl
    · simp only [extensionValue,dite_eq_right h]
      exact (star_zero (Operators E)).symm

end Bost.Amenable.HigsonKasparov.Deformation
