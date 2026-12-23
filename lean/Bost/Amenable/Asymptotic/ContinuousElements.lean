module

public import Definitions.Analytic.CrossedInvolution
public import Definitions.LocallyCompact.StronglyContinuous
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

noncomputable section
open Set Filter Topology

namespace Bost.Asymptotic

variable {G M : Type*} [Group G] [TopologicalSpace G] [CStarAlgebra M]
  (αM : IsometricAction ℂ G M) [αM.PreservesStar]

def contElems : StarSubalgebra ℂ M where
  carrier := {m | Continuous fun g : G => αM g m}
  mul_mem' {x y} hx hy := (Continuous.mul hx hy).congr fun g => (map_mul (αM g) x y).symm
  add_mem' {x y} hx hy := (Continuous.add hx hy).congr fun g => (map_add (αM g) x y).symm
  algebraMap_mem' c := (continuous_const (y := algebraMap ℂ M c)).congr fun g => by
    change algebraMap ℂ M c = αM g (algebraMap ℂ M c)
    rw [Algebra.algebraMap_eq_smul_one, αM.smul_toMonoidHom, map_one]
  star_mem' {x} hx :=
    (Continuous.star hx).congr fun g => (IsometricAction.PreservesStar.map_star (α := αM) g x).symm

instance isClosed_contElems : IsClosed (contElems αM : Set M) := by
  refine isClosed_of_closure_subset fun m hm => ?_
  refine continuous_of_uniform_approx_of_continuous fun V hV => ?_
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_uniformity_dist.mp hV
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hm ε hε
  refine ⟨fun g => αM g y, hy, fun g => hsub ?_⟩
  rwa [dist_eq_norm, ← map_sub, αM.norm_toMonoidHom, ← dist_eq_norm]

variable [ContinuousMul G]

def contElemsTranslate (g : G) (x : contElems αM) : contElems αM :=
  ⟨αM g x.val, by
    have h : Continuous fun k : G => αM k x.val := x.property
    refine (h.comp (continuous_mul_const g)).congr fun k => ?_
    exact DFunLike.congr_fun (map_mul αM.toMonoidHom k g) x.val⟩

theorem contElemsTranslate_mul (g h : G) (x : contElems αM) :
    contElemsTranslate αM (g * h) x = contElemsTranslate αM g (contElemsTranslate αM h x) :=
  Subtype.ext (DFunLike.congr_fun (map_mul αM.toMonoidHom g h) x.val)

theorem contElemsTranslate_one (x : contElems αM) : contElemsTranslate αM 1 x = x :=
  Subtype.ext (DFunLike.congr_fun (map_one αM.toMonoidHom) x.val)

def contElemsEquiv (g : G) : contElems αM ≃+* contElems αM where
  toFun := contElemsTranslate αM g
  invFun := contElemsTranslate αM g⁻¹
  left_inv x := by rw [← contElemsTranslate_mul, inv_mul_cancel, contElemsTranslate_one]
  right_inv x := by rw [← contElemsTranslate_mul, mul_inv_cancel, contElemsTranslate_one]
  map_mul' x y := Subtype.ext (map_mul (αM g) x.val y.val)
  map_add' x y := Subtype.ext (map_add (αM g) x.val y.val)

def contElemsAction : IsometricAction ℂ G (contElems αM) where
  toMonoidHom :=
    { toFun := contElemsEquiv αM
      map_one' := RingEquiv.ext (contElemsTranslate_one αM)
      map_mul' g h := RingEquiv.ext (contElemsTranslate_mul αM g h) }
  norm_toMonoidHom g x := αM.norm_toMonoidHom g x.val
  smul_toMonoidHom g c x := Subtype.ext (αM.smul_toMonoidHom g c x.val)

instance : (contElemsAction αM).PreservesStar where
  map_star g x := Subtype.ext (IsometricAction.PreservesStar.map_star (α := αM) g x.val)

instance : (contElemsAction αM).StronglyContinuous where
  continuous_orbit x := x.property.subtype_mk _

end Bost.Asymptotic
