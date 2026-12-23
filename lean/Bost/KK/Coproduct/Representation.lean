module

public import Bost.KK.Coproduct.Object
public import Bost.KK.Coproduct.Continuous
public import Bost.KK.Coproduct.Blocks
public import Bost.KK.Coproduct.Generation

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)


abbrev modules (i : ι) : EquivariantHilbertModule.{u} Y.alg.action := (c i).E

abbrev carriers (i : ι) : HilbertModule.{0,u,u} 𝕜 Y.alg.carrier := (c i).E.hilbert

local notation "A" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

def repAdj (a : A) (i : ι) : ((M) i).adjointable :=
  ⟨(c i).representation ((πHom X i).toHom a), (c i).representation (star ((πHom X i).toHom a)),
    (c i).representation_star _⟩

omit [Fact (IsCStar 𝕜 Y.alg.carrier)] in
theorem rep_bound (a : A) (i : ι) : ‖repAdj c a i‖ ≤ ‖a‖ :=
  ((c i).representation_bound _).trans ((πHom X i).norm_le _)

def rep (a : A) : (H).V →L[𝕜] (H).V :=
  operator M ‖a‖ (norm_nonneg _) (repAdj c a) (rep_bound c a)

theorem rep_inj (a : A) (i : ι) (x : ((M) i).V) :
    rep c a (inj M i x) = inj M i ((c i).representation ((πHom X i).toHom a) x) :=
  operator_inj M _ _ _ _ i x

def representation : A →ₙₐ[𝕜] ((H).V →L[𝕜] (H).V) where
  toFun := rep c
  map_zero' := by
    apply ext M
    intro i x
    rw [rep_inj, map_zero, map_zero, zero_apply, map_zero]
    rfl
  map_add' a b := by
    apply ext M
    intro i x
    rw [add_apply, rep_inj, rep_inj, rep_inj,
      map_add, map_add, add_apply, map_add]
  map_mul' a b := by
    apply ext M
    intro i x
    rw [mul_apply_eq_comp, rep_inj, rep_inj, rep_inj,
      map_mul, map_mul, mul_apply_eq_comp]
  map_smul' r a := by
    apply ext M
    intro i x
    change rep c (r • a) (inj M i x) = r • rep c a (inj M i x)
    rw [rep_inj, rep_inj, map_smul, map_smul, smul_apply, map_smul]

theorem representation_inj (a : A) (i : ι) (x : ((M) i).V) :
    representation c a (inj M i x) = inj M i ((c i).representation ((πHom X i).toHom a) x) :=
  rep_inj c a i x

theorem representation_star (a : A) :
    (H).IsAdjoint (representation c a) (representation c (star a)) := by
  apply ext_inner M
  intro i j x y
  rw [representation_inj, representation_inj]
  by_cases e : i = j
  · subst j
    rw [inj_inner, inj_inner, map_star]
    exact (c i).representation_star _ x y
  · rw [inj_inner_ne M e, inj_inner_ne M e]

theorem representation_bound (a : A) : ‖representation c a‖ ≤ ‖a‖ :=
  operator_norm M ‖a‖ (norm_nonneg _) (repAdj c a) (rep_bound c a)

theorem representation_equivariant (g : G) (a : A) :
    (W).translateMap g (representation c a) = representation c ((obj X).alg.action g a) := by
  apply ext M
  intro i x
  rw [EquivariantHilbertModule.translateMap_apply, act_inj, representation_inj, act_inj,
    representation_inj, (πHom X i).equivariant, ← (c i).representation_equivariant]
  rfl

end Bost.KK.Coproduct
