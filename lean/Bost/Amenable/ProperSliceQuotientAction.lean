module

public import Bost.Amenable.ProperSliceQuotient
public import Bost.LocallyCompact.HaarConvolution
public import Bost.Analytic.CrossedInvolution

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open scoped NNReal CStarAlgebra

namespace Bost.Amenable.HigsonKasparov.SliceIdeal

variable {A G : Type*} [NonUnitalCStarAlgebra A] [Group G]
    (J : SliceIdeal A) (α : IsometricAction ℂ G A)
    (hJ : ∀ g a, J.fiberHom a=0 → J.fiberHom (α g a)=0)

def fiberActionRaw (g : G) (x : J.Fiber) : J.Fiber :=
  J.fiberHom (α g (J.fiberHom_surjective x).choose)

include hJ in
theorem fiberActionRaw_mk (g : G) (a : A) : J.fiberActionRaw α g (J.fiberHom a) = J.fiberHom (α g a) := by
  let b := (J.fiberHom_surjective (J.fiberHom a)).choose
  have hb : J.fiberHom b=J.fiberHom a := (J.fiberHom_surjective (J.fiberHom a)).choose_spec
  have he : J.fiberHom (b-a)=0 := by rw [map_sub,hb,sub_self]
  have h := hJ g _ he
  rw [map_sub,map_sub] at h
  exact sub_eq_zero.mp h

include hJ in
theorem fiberActionRaw_norm_le (g : G) (x : J.Fiber) : ‖J.fiberActionRaw α g x‖ ≤ ‖x‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨a,rfl,ha⟩ := J.fiberHom_norm_lt_rep x hε
  rw [J.fiberActionRaw_mk α hJ]
  exact (J.fiberHom_norm_le _).trans ((α.norm_apply g a).le.trans ha.le)

include hJ in
theorem fiberActionRaw_one (x : J.Fiber) : J.fiberActionRaw α 1 x=x := by
  obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
  rw [J.fiberActionRaw_mk α hJ,α.one_apply]

include hJ in
theorem fiberActionRaw_mul (g h : G) (x : J.Fiber) :
    J.fiberActionRaw α (g*h) x=J.fiberActionRaw α g (J.fiberActionRaw α h x) := by
  obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
  rw [J.fiberActionRaw_mk α hJ,J.fiberActionRaw_mk α hJ,J.fiberActionRaw_mk α hJ,α.mul_apply]

include hJ in
theorem fiberActionRaw_norm (g : G) (x : J.Fiber) : ‖J.fiberActionRaw α g x‖=‖x‖ := by
  apply le_antisymm (J.fiberActionRaw_norm_le α hJ g x)
  have h := J.fiberActionRaw_norm_le α hJ g⁻¹ (J.fiberActionRaw α g x)
  rwa [← J.fiberActionRaw_mul α hJ,inv_mul_cancel,J.fiberActionRaw_one α hJ] at h

include hJ in
def fiberActionEquiv (g : G) : J.Fiber ≃+* J.Fiber where
  toFun := J.fiberActionRaw α g
  invFun := J.fiberActionRaw α g⁻¹
  left_inv x := by rw [← J.fiberActionRaw_mul α hJ,inv_mul_cancel,J.fiberActionRaw_one α hJ]
  right_inv x := by rw [← J.fiberActionRaw_mul α hJ,mul_inv_cancel,J.fiberActionRaw_one α hJ]
  map_add' x y := by
    obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
    obtain ⟨b,rfl⟩ := J.fiberHom_surjective y
    rw [← map_add,J.fiberActionRaw_mk α hJ,map_add,map_add,J.fiberActionRaw_mk α hJ,J.fiberActionRaw_mk α hJ]
  map_mul' x y := by
    obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
    obtain ⟨b,rfl⟩ := J.fiberHom_surjective y
    rw [← map_mul,J.fiberActionRaw_mk α hJ,map_mul,map_mul,J.fiberActionRaw_mk α hJ,J.fiberActionRaw_mk α hJ]

def fiberAction : IsometricAction ℂ G J.Fiber where
  toMonoidHom :=
    { toFun := J.fiberActionEquiv α hJ
      map_one' := RingEquiv.ext fun x => J.fiberActionRaw_one α hJ x
      map_mul' g h := RingEquiv.ext fun x => J.fiberActionRaw_mul α hJ g h x }
  norm_toMonoidHom g x := J.fiberActionRaw_norm α hJ g x
  smul_toMonoidHom g r x := by
    obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
    change J.fiberActionRaw α g (r • J.fiberHom a)=r • J.fiberActionRaw α g (J.fiberHom a)
    rw [← map_smul,J.fiberActionRaw_mk α hJ,α.map_smul,map_smul,J.fiberActionRaw_mk α hJ]

theorem fiberAction_mk (g : G) (a : A) : J.fiberAction α hJ g (J.fiberHom a)=J.fiberHom (α g a) :=
  J.fiberActionRaw_mk α hJ g a

instance fiberAction_preservesStar [α.PreservesStar] : (J.fiberAction α hJ).PreservesStar where
  map_star g x := by
    obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
    rw [← map_star,J.fiberAction_mk,IsometricAction.PreservesStar.map_star (α := α),map_star,J.fiberAction_mk]

instance fiberAction_stronglyContinuous [TopologicalSpace G] [α.StronglyContinuous] :
    (J.fiberAction α hJ).StronglyContinuous where
  continuous_orbit x := by
    obtain ⟨a,rfl⟩ := J.fiberHom_surjective x
    have he : (fun g => J.fiberAction α hJ g (J.fiberHom a)) = fun g => J.fiberHom (α g a) :=
      funext fun g => J.fiberAction_mk α hJ g a
    rw [he]
    exact ((J.fiberHom : A →ₗ[ℂ] J.Fiber).mkContinuous 1
      (fun a => (J.fiberHom_norm_le a).trans_eq (one_mul _).symm)).continuous.comp
      (IsometricAction.StronglyContinuous.continuous_orbit (α := α) a)

end Bost.Amenable.HigsonKasparov.SliceIdeal
