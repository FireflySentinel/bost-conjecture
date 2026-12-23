module

public import Bost.KK.Pair

@[expose] public noncomputable section

open CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement KK.Group

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X Y : Obj.{u} 𝕜 G)

def prodAction : IsometricAction 𝕜 G (X.alg.carrier × Y.alg.carrier) where
  toMonoidHom :=
    { toFun := fun g => RingEquiv.prodCongr (X.alg.action g) (Y.alg.action g)
      map_one' := RingEquiv.ext fun a => Prod.ext (X.alg.action.one_apply a.1) (Y.alg.action.one_apply a.2)
      map_mul' g h := RingEquiv.ext fun a =>
        Prod.ext (X.alg.action.mul_apply g h a.1) (Y.alg.action.mul_apply g h a.2) }
  smul_toMonoidHom g t a := Prod.ext (X.alg.action.map_smul g t a.1) (Y.alg.action.map_smul g t a.2)
  norm_toMonoidHom g a := by
    change ‖(X.alg.action g a.1, Y.alg.action g a.2)‖ = ‖a‖
    rw [Prod.norm_def, Prod.norm_def, X.alg.action.norm_apply, Y.alg.action.norm_apply]

abbrev prodObj : Obj.{u} 𝕜 G where
  alg := { carrier := X.alg.carrier × Y.alg.carrier, action := prodAction X Y }
  admissible := ⟨⟨fun g a => Prod.ext (IsometricAction.PreservesStar.map_star g a.1)
    (IsometricAction.PreservesStar.map_star g a.2)⟩,
    MeyerNest.Cone.isCStar_prod X.admissible.2.1 Y.admissible.2.1,inferInstance⟩
  continuous := ⟨fun a => (IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) a.1).prodMk
    (IsometricAction.StronglyContinuous.continuous_orbit (α := Y.alg.action) a.2)⟩

def prodInl : EquivHom X (prodObj X Y) where
  toHom :=
    { toFun := fun a => (a,0)
      map_zero' := rfl
      map_add' _ _ := Prod.ext rfl (zero_add _).symm
      map_mul' _ _ := Prod.ext rfl (zero_mul _).symm
      map_smul' r _ := Prod.ext rfl (smul_zero r).symm
      map_star' _ := Prod.ext rfl (star_zero _).symm }
  equivariant g _ := Prod.ext rfl (map_zero (Y.alg.action g)).symm

def prodInr : EquivHom Y (prodObj X Y) where
  toHom :=
    { toFun := fun b => (0,b)
      map_zero' := rfl
      map_add' _ _ := Prod.ext (zero_add _).symm rfl
      map_mul' _ _ := Prod.ext (zero_mul _).symm rfl
      map_smul' r _ := Prod.ext (smul_zero r).symm rfl
      map_star' _ := Prod.ext (star_zero _).symm rfl }
  equivariant g _ := Prod.ext (map_zero (X.alg.action g)).symm rfl

def prodFst : EquivHom (prodObj X Y) X where
  toHom :=
    { toFun := Prod.fst
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

def prodSnd : EquivHom (prodObj X Y) Y where
  toHom :=
    { toFun := Prod.snd
      map_zero' := rfl
      map_add' _ _ := rfl
      map_mul' _ _ := rfl
      map_smul' _ _ := rfl
      map_star' _ := rfl }
  equivariant _ _ := rfl

def prodLift {Z : Obj.{u} 𝕜 G} (f : EquivHom Z X) (g : EquivHom Z Y) : EquivHom Z (prodObj X Y) where
  toHom :=
    { toFun := fun z => (f.toHom z,g.toHom z)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_mul' _ _ := Prod.ext (map_mul _ _ _) (map_mul _ _ _)
      map_smul' _ _ := Prod.ext (map_smul _ _ _) (map_smul _ _ _)
      map_star' _ := Prod.ext (map_star _ _) (map_star _ _) }
  equivariant k z := Prod.ext (f.equivariant k z) (g.equivariant k z)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem prod_inl_fst : ofHom (prodInl X Y) ≫ ofHom (prodFst X Y) = 𝟙 X := by
  rw [← ofHom_comp,← ofHom_id]; congr 1

theorem prod_inr_snd : ofHom (prodInr X Y) ≫ ofHom (prodSnd X Y) = 𝟙 Y := by
  rw [← ofHom_comp,← ofHom_id]; congr 1

theorem prod_inl_snd : ofHom (prodInl X Y) ≫ ofHom (prodSnd X Y) = 0 := by
  rw [← ofHom_comp,← ofHom_zero X Y]; congr 1

theorem prod_inr_fst : ofHom (prodInr X Y) ≫ ofHom (prodFst X Y) = 0 := by
  rw [← ofHom_comp,← ofHom_zero Y X]; congr 1

theorem prod_sum : ofHom (prodFst X Y) ≫ ofHom (prodInl X Y) +
    ofHom (prodSnd X Y) ≫ ofHom (prodInr X Y) = 𝟙 (prodObj X Y) := by
  let W := prodObj X Y
  let : Fact (IsCStar 𝕜 W.alg.carrier) := ⟨W.admissible.2.1⟩
  let f := (prodFst X Y).comp (prodInl X Y)
  let g := (prodSnd X Y).comp (prodInr X Y)
  let h := EquivHom.id W
  let z := EquivHom.zero W W
  let M := selfHilbertModule (𝕜 := 𝕜) (B := W.alg.carrier)
  let e := sumCoordL M M
  let r : ((X.alg.carrier × Y.alg.carrier) × (X.alg.carrier × Y.alg.carrier)) ≃L[𝕜]
      ((X.alg.carrier × Y.alg.carrier) × (X.alg.carrier × Y.alg.carrier)) :=
    { toFun := fun x => ((x.1.1,x.2.2),(x.2.1,x.1.2))
      invFun := fun x => ((x.1.1,x.2.2),(x.2.1,x.1.2))
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : CycleEquiv (sumCycleC (selfCycle f) (selfCycle g)).toKasparovCycle
      (sumCycleC (selfCycle h) (selfCycle z)).toKasparovCycle := by
    refine ⟨e.trans (r.trans e.symm),fun _ _=>rfl,?_ ,fun _ _=>rfl,fun _=>rfl,?_ ,fun _=>rfl⟩
    · intro a b
      exact Prod.ext rfl (add_comm (star a.2.2 * b.2.2) (star a.1.2 * b.1.2))
    · intro a b
      rfl
  have hq := homSum f g h z hc
  rw [ofHom_id,ofHom_zero,add_zero,ofHom_comp,ofHom_comp] at hq
  exact hq

end Bost.KK.Factorization
