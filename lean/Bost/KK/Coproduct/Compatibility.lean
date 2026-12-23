module

public import Bost.KK.Coproduct.Normalize
public import Bost.KK.Coproduct.Cycle
public import Bost.KK.Gluing.CycleMap

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact Gluing CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)

local notation "A" => GAlgebra.carrier (Obj.alg (obj X))
local notation "M" => carriers c
local notation "H" => moduleSum M
local notation "W" => equivariant (modules c)

section Normalization

variable {R S T : Obj.{u} 𝕜 G} {f : EquivHom S T}
  {x : R.Cycle S} {y : R.Cycle T} (hx : star x.operator = x.operator)
  (hy : star y.operator = y.operator) (L : CycleMap f x y)

def normalizeMap : CycleMap f (normalize x hx) (normalize y hy) where
  map := L.map
  right := L.right
  inner := L.inner
  action := L.action
  grading := L.grading
  rep := L.rep
  operator u := by
    have : Fact (IsCStar 𝕜 S.alg.carrier) := ⟨S.admissible.2.1⟩
    have : Fact (IsCStar 𝕜 T.alg.carrier) := ⟨T.admissible.2.1⟩
    change L.map ((normalize x hx).operator.val u) = (normalize y hy).operator.val (L.map u)
    rw [normalize_op, normalize_op]
    exact transform_intertwine hx hy L.map L.operator u

end Normalization

variable (hc : ∀ i, star (c i).operator = (c i).operator)
  (kc : ∀ i, ‖(c i).operator‖ ≤ 1)

abbrev familyN (i : ι) : (X i).Cycle Y := normalize (c i) (hc i)

omit [Countable ι] [Fact (IsCStar 𝕜 Y.alg.carrier)] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem boundN (i : ι) : ‖(familyN c hc i).operator‖ ≤ 1 := normalize_bound (c i) (hc i)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem normalize_summed_op :
    (cycle (familyN c hc) zero_le_one (boundN c hc)).operator.val =
    (normalize (cycle c zero_le_one kc) (cycle_selfAdjoint c zero_le_one kc hc)).operator.val := by
  rw [normalize_op]
  apply ext M
  intro i x
  have h := op_inj (familyN c hc) zero_le_one (boundN c hc) i x
  have he : (familyN c hc i).operator = transform (c i).operator := normalize_op (c i) (hc i)
  rw [he] at h
  refine h.trans ?_
  exact transform_intertwine (hc i) (cycle_selfAdjoint c zero_le_one kc hc)
    (inj M i) (fun y => (op_inj c zero_le_one kc i y).symm) x

theorem normalized_class :
    cls (cycle (familyN c hc) zero_le_one (boundN c hc)) = cls (cycle c zero_le_one kc) := by
  let w := cycle c zero_le_one kc
  have hw := cycle_selfAdjoint c zero_le_one kc hc
  refine Eq.trans ?_ (normalize_class w hw)
  apply Group.CycleEquiv.mk_eq
  exact {
    map := ContinuousLinearEquiv.refl 𝕜 (H).V
    right := fun _ _ => rfl
    inner := fun _ _ => rfl
    action := fun _ _ => rfl
    grading := fun _ => rfl
    representation := fun _ _ => rfl
    operator := fun z => DFunLike.congr_fun (normalize_summed_op c hc kc) z }

end Bost.KK.Coproduct
