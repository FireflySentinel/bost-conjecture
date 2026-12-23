module

public import Bost.Proper.Skeleton

@[expose] public section

noncomputable section

open scoped Classical
open Topology

namespace Bost.Proper.Flag

variable {G : Type*} [Group G]

abbrev OrbitFlags (S : Flag G) := {T : Flag G // ∃ g : G, g • S = T}

variable (S : Flag G)

instance : MulAction G S.OrbitFlags where
  smul g T := ⟨g • T.val, by
    obtain ⟨h, he⟩ := T.property
    exact ⟨g * h, by rw [mul_smul, he]⟩⟩
  one_smul T := Subtype.ext (one_smul G T.val)
  mul_smul g h T := Subtype.ext (mul_smul g h T.val)

def orbitBase : S.OrbitFlags := ⟨S, ⟨1, one_smul G S⟩⟩

def orbitRep (T : S.OrbitFlags) : G := T.property.choose

@[simp] theorem orbitRep_smul (T : S.OrbitFlags) : S.orbitRep T • S = T.val := T.property.choose_spec

theorem transitive_orbitBase (T : S.OrbitFlags) : S.orbitRep T • S.orbitBase = T :=
  Subtype.ext (S.orbitRep_smul T)

theorem finite_orbitBase_stabilizer (hS : S.sets.Nonempty) :
    Finite (MulAction.stabilizer G S.orbitBase) := by
  have hFinite : Finite (MulAction.stabilizer G S) := stabilizer_finite_of_nonempty hS
  refine Finite.of_injective (fun g : MulAction.stabilizer G S.orbitBase =>
    (⟨g.val,congrArg Subtype.val g.property⟩ : MulAction.stabilizer G S)) ?_
  intro g h e
  exact Subtype.ext (congrArg (fun g : MulAction.stabilizer G S => g.val) e)

def orbitShapeEquiv (T : S.OrbitFlags) : S.Interior ≃ₜ T.val.Interior :=
  S.orbitRep_smul T ▸ interiorShift (S.orbitRep T) S

private theorem point_castInteriorEquiv {U V W : Flag G} (h : V = W)
    (e : U.Interior ≃ₜ V.Interior) (z : U.Interior) :
    W.point ((h ▸ e : U.Interior ≃ₜ W.Interior) z).val = V.point (e z).val := by
  subst W
  rfl

theorem orbitShapeEquiv_point (T : S.OrbitFlags) (z : S.Interior) :
    T.val.point (S.orbitShapeEquiv T z).val = S.orbitRep T • S.point z.val := by
  exact (point_castInteriorEquiv (S.orbitRep_smul T) (interiorShift (S.orbitRep T) S) z).trans
    (S.point_shift _ z.val)

def orbitCellsHomeomorph : S.OrbitFlags × S.Interior ≃ₜ (Σ T : S.OrbitFlags, T.val.Interior) where
  toFun x := ⟨x.1, S.orbitShapeEquiv x.1 x.2⟩
  invFun x := (x.1, (S.orbitShapeEquiv x.1).symm x.2)
  left_inv x := Prod.ext rfl ((S.orbitShapeEquiv x.1).symm_apply_apply x.2)
  right_inv x := congrArg (Sigma.mk x.1) ((S.orbitShapeEquiv x.1).apply_symm_apply x.2)
  continuous_toFun := continuous_prod_of_discrete_left.mpr fun T =>
    continuous_sigmaMk.comp (S.orbitShapeEquiv T).continuous
  continuous_invFun := continuous_sigma fun T => continuous_const.prodMk (S.orbitShapeEquiv T).symm.continuous

def orbitCellPoint (x : S.OrbitFlags × S.Interior) : Simplex G :=
  x.1.val.point (S.orbitCellsHomeomorph x).2.val

@[simp] theorem orbitCellPoint_eq (T : S.OrbitFlags) (z : S.Interior) :
    S.orbitCellPoint (T,z) = S.orbitRep T • S.point z.val :=
  orbitShapeEquiv_point S T z

theorem orbitCellPoint_smul (g : G) (T : S.OrbitFlags) (z : S.Interior) :
    S.orbitCellPoint (g • T,z) = g • S.orbitCellPoint (T,z) := by
  let k := (S.orbitRep (g • T))⁻¹ * (g * S.orbitRep T)
  have hprod : S.orbitRep (g • T) * k = g * S.orbitRep T := mul_inv_cancel_left _ _
  have hk : k • S = S := by
    apply (MulAction.injective (S.orbitRep (g • T)))
    change S.orbitRep (g • T) • (k • S) = S.orbitRep (g • T) • S
    rw [← mul_smul, hprod]
    rw [mul_smul, orbitRep_smul, orbitRep_smul]
    rfl
  have hp : k • S.point z.val = S.point z.val := S.fixes_cell hk z.val
  rw [orbitCellPoint_eq, orbitCellPoint_eq]
  calc
    S.orbitRep (g • T) • S.point z.val = S.orbitRep (g • T) • (k • S.point z.val) :=
      congrArg (S.orbitRep (g • T) • ·) hp.symm
    _ = g • (S.orbitRep T • S.point z.val) := by rw [← mul_smul, hprod, mul_smul]

end Bost.Proper.Flag
