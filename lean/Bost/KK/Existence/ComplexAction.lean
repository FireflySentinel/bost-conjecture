module

public import Bost.KK.Existence.ComplexOperator
public import Bost.Analytic.CrossedInvolution
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section

namespace Bost.KK.Existence

open Complex Analytic

namespace RealForm

variable {A : Type*} [NonUnitalNormedRing A] [StarRing A] [NormedSpace ℝ A]
  {A' : Type*} [NonUnitalCStarAlgebra A'] (R : RealForm A A')
  {D : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]

structure LiftData (f : A → D) : Prop where
  map_add (a b : A) : f (a + b) = f a + f b
  map_smul (r : ℝ) (a : A) : f (r • a) = (r : ℂ) • f a
  map_mul (a b : A) : f (a * b) = f a * f b

def liftFun (f : A → D) (x : A') : D := f (R.re x) + I • f (R.im x)

variable {f : A → D} (hf : LiftData f)

omit [StarRing A] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
include hf in
theorem LiftData.map_zero : f 0 = 0 := by
  have h := hf.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

def LiftData.addHom : A →+ D := AddMonoidHom.mk' f hf.map_add

omit [StarRing A] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
include hf in
theorem LiftData.map_sub (a b : A) : f (a - b) = f a - f b := _root_.map_sub hf.addHom a b

omit [StarRing A] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
include hf in
theorem LiftData.map_neg (a : A) : f (-a) = -f a := _root_.map_neg hf.addHom a

omit [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
theorem liftFun_mk (a b : A) : R.liftFun f (R.ι a + I • R.ι b) = f a + I • f b := by
  rw [liftFun, R.re_mk, R.im_mk]

include hf in
omit [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] in
theorem liftFun_ι (a : A) : R.liftFun f (R.ι a) = f a := by
  rw [liftFun, R.re_ι, R.im_ι, hf.map_zero, smul_zero, add_zero]

def lift : A' →ₙₐ[ℂ] D where
  toFun := R.liftFun f
  map_smul' c x := by
    simp only [liftFun, R.re_smul, R.im_smul, hf.map_sub, hf.map_add, hf.map_smul, MonoidHom.id_apply]
    conv_rhs => rw [show c = (c.re : ℂ) + (c.im : ℂ) * I from (Complex.re_add_im c).symm]
    simp only [add_smul, smul_add, smul_smul]
    match_scalars <;> apply Complex.ext <;> simp
  map_zero' := by
    simp only [liftFun, map_zero, hf.map_zero, smul_zero, add_zero]
  map_add' x y := by
    simp only [liftFun, map_add, hf.map_add, smul_add]
    abel
  map_mul' x y := by
    simp only [liftFun, R.re_mul, R.im_mul, hf.map_sub, hf.map_add, hf.map_mul, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, I_mul_I, smul_add, neg_one_smul]
    abel

@[simp] theorem lift_apply (x : A') : R.lift hf x = f (R.re x) + I • f (R.im x) := rfl

theorem lift_ι (a : A) : R.lift hf (R.ι a) = f a := R.liftFun_ι hf a

theorem lift_star [StarRing D] [StarModule ℂ D] (hs : ∀ a, f (star a) = star (f a)) (x : A') :
    R.lift hf (star x) = star (R.lift hf x) := by
  rw [lift_apply, lift_apply, R.re_star, R.im_star, hf.map_neg, hs, hs, star_add, star_smul,
    Complex.star_def, conj_I, smul_neg, neg_smul]

end RealForm

namespace RealForm

variable {A A' D : Type*} [NormedRing A] [NormedAlgebra ℝ A] [StarRing A]
  [CStarAlgebra A'] [Ring D] [Algebra ℂ D] [StarRing D] [StarModule ℂ D]
  (R : RealForm A A') {f : A → D} (hf : LiftData f)
  (hι : R.ι 1=1) (h1 : f 1=1) (hs : ∀ a, f (star a)=star (f a))

def liftUnital : A' →⋆ₐ[ℂ] D where
  toFun := R.lift hf
  map_mul' := map_mul (R.lift hf)
  map_zero' := map_zero (R.lift hf)
  map_add' := map_add (R.lift hf)
  map_one' := by rw [← hι,R.lift_ι hf,h1]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,map_smul,← hι,R.lift_ι hf,h1,Algebra.algebraMap_eq_smul_one]
  map_star' := R.lift_star hf hs

theorem liftUnital_ι (a : A) : R.liftUnital hf hι h1 hs (R.ι a)=f a := R.lift_ι hf a

end RealForm

variable {G : Type*} [Group G]
  {B : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℝ B] [StarModule ℝ B]
  {B' : Type*} [NonUnitalCStarAlgebra B'] [PartialOrder B'] [StarOrderedRing B']
  (R : RealForm B B')

namespace ComplexAction

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem liftData_act (β : IsometricAction ℝ G B) (g : G) :
    RealForm.LiftData (fun b : B => R.ι (β g b)) where
  map_add a b := by rw [map_add, map_add]
  map_smul r a := by rw [IsometricAction.map_smul, R.ι_smul]
  map_mul a b := by rw [map_mul, map_mul]

def actHom (β : IsometricAction ℝ G B) (g : G) : B' →ₙₐ[ℂ] B' := R.lift (liftData_act R β g)

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem actHom_apply (β : IsometricAction ℝ G B) (g : G) (x : B') :
    actHom R β g x = R.ι (β g (R.re x)) + I • R.ι (β g (R.im x)) := rfl

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem re_actHom (β : IsometricAction ℝ G B) (g : G) (x : B') :
    R.re (actHom R β g x) = β g (R.re x) := R.re_mk _ _

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem im_actHom (β : IsometricAction ℝ G B) (g : G) (x : B') :
    R.im (actHom R β g x) = β g (R.im x) := R.im_mk _ _

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem actHom_ι (β : IsometricAction ℝ G B) (g : G) (b : B) :
    actHom R β g (R.ι b) = R.ι (β g b) := R.lift_ι _ b

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem actHom_mul (β : IsometricAction ℝ G B) (g h : G) (x : B') :
    actHom R β (g * h) x = actHom R β g (actHom R β h x) :=
  R.ext (by rw [re_actHom, re_actHom, re_actHom, IsometricAction.mul_apply])
    (by rw [im_actHom, im_actHom, im_actHom, IsometricAction.mul_apply])

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem actHom_one (β : IsometricAction ℝ G B) (x : B') : actHom R β 1 x = x :=
  R.ext (by rw [re_actHom, IsometricAction.one_apply])
    (by rw [im_actHom, IsometricAction.one_apply])

def actEquiv (β : IsometricAction ℝ G B) (g : G) : B' ≃+* B' where
  toFun := actHom R β g
  invFun := actHom R β g⁻¹
  left_inv x := by rw [← actHom_mul, inv_mul_cancel, actHom_one]
  right_inv x := by rw [← actHom_mul, mul_inv_cancel, actHom_one]
  map_mul' := map_mul (actHom R β g)
  map_add' := map_add (actHom R β g)

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem actHom_star (β : IsometricAction ℝ G B) [β.PreservesStar] (g : G) (x : B') :
    actHom R β g (star x) = star (actHom R β g x) :=
  R.lift_star (liftData_act R β g) (fun a => by
    rw [IsometricAction.PreservesStar.map_star, map_star]) x

def actStarHom (β : IsometricAction ℝ G B) [β.PreservesStar] (g : G) : B' →⋆ₙₐ[ℂ] B' :=
  { actHom R β g with map_star' := actHom_star R β g }

def complexifyAction (β : IsometricAction ℝ G B) [β.PreservesStar] : IsometricAction ℂ G B' where
  toMonoidHom :=
    { toFun := actEquiv R β
      map_one' := RingEquiv.ext fun x => actHom_one R β x
      map_mul' g h := RingEquiv.ext fun x => actHom_mul R β g h x }
  norm_toMonoidHom g x := by
    have hinj : Function.Injective (actStarHom R β g) := fun x y h => by
      have h' := congrArg (actHom R β g⁻¹) h
      change actHom R β g⁻¹ (actHom R β g x) = actHom R β g⁻¹ (actHom R β g y) at h'
      rwa [← actHom_mul, ← actHom_mul, inv_mul_cancel, actHom_one, actHom_one] at h'
    exact NonUnitalStarAlgHom.norm_map (actStarHom R β g) hinj x
  smul_toMonoidHom g c x := map_smul (actHom R β g) c x

variable (β : IsometricAction ℝ G B) [β.PreservesStar]

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem complexifyAction_apply (g : G) (x : B') :
    complexifyAction R β g x = actHom R β g x := rfl

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem complexifyAction_ι (g : G) (b : B) :
    complexifyAction R β g (R.ι b) = R.ι (β g b) := actHom_ι R β g b

instance : (complexifyAction R β).PreservesStar :=
  ⟨fun g a => actHom_star R β g a⟩

omit [CStarRing B] [StarModule ℝ B] [PartialOrder B'] [StarOrderedRing B'] in
theorem stronglyContinuous [TopologicalSpace G] [β.StronglyContinuous] :
    (complexifyAction R β).StronglyContinuous := by
  have hι : Continuous R.ι :=
    (AddMonoidHomClass.isometry_of_norm R.ι R.norm_ι).continuous
  refine ⟨fun x => ?_⟩
  change Continuous fun g => R.ι (β g (R.re x)) + I • R.ι (β g (R.im x))
  exact (hι.comp (IsometricAction.StronglyContinuous.continuous_orbit _)).add
    ((hι.comp (IsometricAction.StronglyContinuous.continuous_orbit _)).const_smul I)

end ComplexAction

end Bost.KK.Existence
