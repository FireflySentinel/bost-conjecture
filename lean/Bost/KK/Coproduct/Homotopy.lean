module

public import Bost.KK.Coproduct.Compatibility
public import Bost.KK.Coproduct.CycleMap
public import Bost.KK.Gluing.Paste

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic Statement LocallyCompact Gluing CategoryTheory

universe u v


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {ι : Type} [Countable ι] {X : ι → Obj.{u} 𝕜 G} {Y : Obj.{u} 𝕜 G}
  [Fact (IsCStar 𝕜 Y.alg.carrier)] (c : ∀ i, (X i).Cycle Y)


open scoped unitInterval

variable (hc : ∀ i, star (c i).operator = (c i).operator)
  (kc : ∀ i, ‖(c i).operator‖ ≤ 1)

abbrev normalizedSum :=
  cycle (familyN c hc) zero_le_one (boundN c hc)

section Evaluation

variable (w : ∀ i, (X i).Cycle Y.path)
  (hw : ∀ i, star (w i).operator = (w i).operator) {t : I}
  (L : ∀ i, CycleMap (Y.ev t) (w i) (c i)) (hL : ∀ i, Function.Surjective (L i).map)

local instance pathStar : Fact (IsCStar 𝕜 Y.path.alg.carrier) := ⟨Y.path.admissible.2.1⟩

def normalizedEvaluation :
    KasparovFiberEvaluation (normalizedSum w hw).toKasparovCycle t
      (normalizedSum c hc).toKasparovCycle := by
  let U : ∀ i, CycleMap (Y.ev t) (familyN w hw i) (familyN c hc i) :=
    fun i => normalizeMap (hw i) (hc i) (L i)
  let T := cycleMap (familyN w hw) (familyN c hc) U (boundN w hw) (boundN c hc)
  exact {
    map := T.map
    dense := summed_dense (familyN w hw) (familyN c hc) U hL
    right := fun x b => T.right b x
    inner := T.inner
    action := T.action
    grading := T.grading
    representation := T.rep
    operator := T.operator }

end Evaluation

include hc in
theorem cycle_congr (d : ∀ i, (X i).Cycle Y) (hd : ∀ i, star (d i).operator = (d i).operator)
    (kd : ∀ i, ‖(d i).operator‖ ≤ 1) (he : ∀ i, cls (c i) = cls (d i)) :
    cls (cycle c zero_le_one kc) = cls (cycle d zero_le_one kd) := by
  have hj : ∀ i, Gluing.Joined (c i) (d i) := fun i => Gluing.Joined.of_eq (hc i) (hd i) (he i)
  unfold Gluing.Joined at hj
  choose w hw L R hL hR using hj
  rw [← normalized_class c hc kc, ← normalized_class d hd kd]
  have path : ContinuousKasparovHomotopy (normalizedSum c hc) (normalizedSum d hd) :=
    ⟨normalizedSum w hw, normalizedEvaluation c hc w hw L hL, normalizedEvaluation d hd w hw R hR⟩
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨path⟩)

end Bost.KK.Coproduct
