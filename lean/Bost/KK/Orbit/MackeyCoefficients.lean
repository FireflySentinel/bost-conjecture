module

public import Bost.KK.Orbit.MackeyData
public import Bost.KK.Pullback
public import Bost.KK.Coproduct.Object

@[expose] public noncomputable section

open Set Topology Filter
open scoped Classical ZeroAtInfty ENNReal

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) (V : Subgroup G) [LocallyCompactSpace V]
  (D : Obj.{u} 𝕜 U)

local notation "J" => MackeyIndex U V
local notation "W" => mackeyStabilizer U V
local notation "Coeff" => D.alg.carrier
local notation "B" => C₀(Cosets U,Coeff)

abbrev mackeyBlockObj (o : J) : Obj.{u} 𝕜 V :=
  indObj (W o) (D.pullback (mackeyConjugation U V o) (continuous_mackeyConjugation U V o))

instance mackeyIndexCountable : Countable J :=
  Quotient.mk_surjective.countable

def mackeyFrame (o : J) (j : Cosets (W o)) : U :=
  ⟨(representatives U (mackeyOrbit U V o j))⁻¹ *
    (representatives (W o) j).val * representatives U o.out,by
    apply (stabilizer_origin_iff U _).mp
    change ((representatives U (mackeyOrbit U V o j))⁻¹ *
      (representatives (W o) j).val * representatives U o.out) • origin U = origin U
    rw [mul_smul,mul_smul,representatives_smul]
    change (representatives U (mackeyOrbit U V o j))⁻¹ • mackeyOrbit U V o j = origin U
    exact (congrArg ((representatives U (mackeyOrbit U V o j))⁻¹ • ·)
      (representatives_smul U (mackeyOrbit U V o j)).symm).trans (inv_smul_smul _ _)⟩

variable [CompactSpace (V ⧸ Subgroup.connectedComponentOfOne V)]

local instance mackeyFiniteCosets (o : J) : Finite (Cosets (W o)) := finite_mackeyCosets U V o

local instance mackeyCompactCosets (o : J) : CompactSpace (Cosets (W o)) := by
  infer_instance

def mackeyBlock (a : B) (o : J) : C₀(Cosets (W o),Coeff) where
  toFun j := D.alg.action (mackeyFrame U V o j)⁻¹ (a (mackeyOrbit U V o j))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by simp

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyBlock_apply (a : B) (o : J) (j : Cosets (W o)) :
    mackeyBlock U V D a o j = D.alg.action (mackeyFrame U V o j)⁻¹ (a (mackeyOrbit U V o j)) := rfl

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyBlock_norm_le (a : B) (o : J) : ‖mackeyBlock U V D a o‖ ≤ ‖a‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg a)).mpr
  intro j
  change ‖D.alg.action (mackeyFrame U V o j)⁻¹ (a (mackeyOrbit U V o j))‖ ≤ ‖a‖
  rw [D.alg.action.norm_apply]
  exact a.toBCF.norm_coe_le_norm _

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyBlock_equivariant (g : V) (a : B) (o : J) :
    mackeyBlock U V D (indAction U D g.val a) o =
      (mackeyBlockObj U V D o).alg.action g (mackeyBlock U V D a o) := by
  apply ZeroAtInftyContinuousMap.ext
  intro j
  let i := mackeyOrbit U V o j
  let k := stabilizerOriginEquiv U (inducedCocycle (origin U) (representatives U)
    (representatives_smul U) g.val i)
  let l := stabilizerOriginEquiv (W o) (inducedCocycle (origin (W o))
    (representatives (W o)) (representatives_smul (W o)) g j)
  change D.alg.action (mackeyFrame U V o j)⁻¹ (D.alg.action k (a (g.val⁻¹ • i))) =
    D.alg.action (mackeyConjugation U V o l)
      (D.alg.action (mackeyFrame U V o (g⁻¹ • j))⁻¹ (a (mackeyOrbit U V o (g⁻¹ • j))))
  have hi : mackeyOrbit U V o (g⁻¹ • j) = g.val⁻¹ • i := mackeyOrbit_equivariant U V o g⁻¹ j
  rw [hi,← IsometricAction.mul_apply,← IsometricAction.mul_apply]
  apply congrArg (fun t : U => D.alg.action t (a (g.val⁻¹ • i)))
  apply Subtype.ext
  change (((representatives U i)⁻¹ * (representatives (W o) j).val * representatives U o.out)⁻¹) *
    ((representatives U i)⁻¹ * g.val * representatives U (g.val⁻¹ • i)) =
    ((representatives U o.out)⁻¹ *
      (((representatives (W o) j).val)⁻¹ * g.val *
      (representatives (W o) (g⁻¹ • j)).val) * representatives U o.out) *
    ((representatives U (mackeyOrbit U V o (g⁻¹ • j)))⁻¹ *
      (representatives (W o) (g⁻¹ • j)).val * representatives U o.out)⁻¹
  rw [hi]
  group

local notation "L" => lp (fun o : J => C₀(Cosets (W o),Coeff)) ∞
local notation "CS" => Coproduct.coefficients (𝕜 := 𝕜) (A := fun o : J => C₀(Cosets (W o),Coeff))

def mackeyBounded (a : B) : L :=
  ⟨mackeyBlock U V D a,memℓp_infty_iff.mpr ⟨‖a‖,by
    rintro _ ⟨o,rfl⟩
    exact mackeyBlock_norm_le U V D a o⟩⟩

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyBounded_mem (a : B) :
    mackeyBounded U V D a ∈ c0CoefficientSum (𝕜 := 𝕜) (A := fun o : J => C₀(Cosets (W o),Coeff)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have h := Metric.tendsto_nhds.mp a.zero_at_infty' (ε/2) (by positivity)
  rw [cocompact_eq_cofinite] at h
  have hs : Set.Finite {i | ¬ ‖a i‖ < ε/2} := by
    simpa only [dist_zero_right,eventually_cofinite] using! h
  let s := hs.toFinset.image (mackeyClass U V)
  refine ⟨boundedTruncate s (mackeyBounded U V D a),⟨s,?_⟩,?_⟩
  · intro i hi
    simp only [boundedTruncate,ite_eq_right hi]
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (lp.norm_le_of_forall_le (by positivity : 0 ≤ ε/2) ?_) (by linarith)
    intro o
    rw [lp.coeFn_sub,Pi.sub_apply]
    rw [show (mackeyBounded U V D a) o = mackeyBlock U V D a o from rfl]
    rw [show (boundedTruncate s (mackeyBounded U V D a)) o =
      (if o ∈ s then mackeyBlock U V D a o else 0) from by
        by_cases ho : o ∈ s
        · simp only [boundedTruncate,ite_eq_left ho]
          rfl
        · simp only [boundedTruncate,ite_eq_right ho]]
    split
    · rw [sub_self,norm_zero]
      positivity
    · rename_i ho
      rw [sub_zero]
      apply (BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε/2)).mpr
      intro j
      change ‖D.alg.action (mackeyFrame U V o j)⁻¹ (a (mackeyOrbit U V o j))‖ ≤ ε/2
      rw [D.alg.action.norm_apply]
      apply le_of_lt
      by_contra hn
      apply ho
      apply Finset.mem_image.mpr
      exact ⟨mackeyOrbit U V o j,hs.mem_toFinset.mpr hn,mackeyOrbit_class U V o j⟩

def mackeyAsSum (a : B) : CS :=
  ⟨mackeyBounded U V D a,mackeyBounded_mem U V D a⟩

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyAsSum_apply (a : B) (o : J) (j : Cosets (W o)) :
    (mackeyAsSum U V D a).val o j = D.alg.action (mackeyFrame U V o j)⁻¹ (a (mackeyOrbit U V o j)) := rfl

def mackeyUnblock (x : CS) (i : Cosets U) : Coeff :=
  let p := (mackeyOrbitEquiv U V).symm i
  D.alg.action (mackeyFrame U V p.1 p.2) (x.val p.1 p.2)

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V]
  [CompactSpace (V ⧸ Subgroup.connectedComponentOfOne V)] in
theorem mackeyUnblock_orbit (x : CS) (o : J) (j : Cosets (W o)) :
    mackeyUnblock U V D x (mackeyOrbit U V o j) =
      D.alg.action (mackeyFrame U V o j) (x.val o j) := by
  unfold mackeyUnblock
  rw [show mackeyOrbit U V o j = mackeyOrbitEquiv U V ⟨o,j⟩ from rfl,
    Equiv.symm_apply_apply]

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V]
  [CompactSpace (V ⧸ Subgroup.connectedComponentOfOne V)] in
theorem mackeySum_tail (x : CS) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : Finset J, ∀ o ∉ s, ‖x.val o‖ < ε := by
  have hx : x.val ∈ closure (finitelySupportedCoefficients (𝕜 := 𝕜) (A := fun o : J => C₀(Cosets (W o),Coeff)) : Set L) := x.property
  obtain ⟨y,⟨s,hs⟩,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  refine ⟨s,fun o ho => ?_⟩
  have hv : y o = 0 := hs o ho
  have hn := lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val-y) o
  rw [lp.coeFn_sub,Pi.sub_apply] at hn
  rw [hv,sub_zero] at hn
  rw [dist_eq_norm] at hd
  exact hn.trans_lt hd

def mackeyFromSum (x : CS) : B where
  toFun := mackeyUnblock U V D x
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s,hs⟩ := mackeySum_tail U V D x ε hε
    let F : Set (Cosets U) := ⋃ o ∈ (s : Set J), Set.range (mackeyOrbit U V o)
    have hF : F.Finite := s.finite_toSet.biUnion fun o _ =>
      (Set.finite_range (mackeyOrbit U V o))
    filter_upwards [hF.isCompact.compl_mem_cocompact] with i hi
    rw [dist_zero_right]
    let p := (mackeyOrbitEquiv U V).symm i
    have hpi : mackeyOrbit U V p.1 p.2 = i := (mackeyOrbitEquiv U V).apply_symm_apply i
    have hp : p.1 ∉ s := by
      intro hps
      apply hi
      exact mem_iUnion.mpr ⟨p.1,mem_iUnion.mpr ⟨hps,⟨p.2,hpi⟩⟩⟩
    change ‖D.alg.action (mackeyFrame U V p.1 p.2) (x.val p.1 p.2)‖ < ε
    rw [D.alg.action.norm_apply]
    exact ((x.val p.1).toBCF.norm_coe_le_norm p.2).trans_lt (hs p.1 hp)

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyAsSum_leftInverse : Function.LeftInverse (mackeyFromSum U V D) (mackeyAsSum U V D) := by
  intro a
  apply ZeroAtInftyContinuousMap.ext
  intro i
  let p := (mackeyOrbitEquiv U V).symm i
  have hpi : mackeyOrbit U V p.1 p.2 = i := (mackeyOrbitEquiv U V).apply_symm_apply i
  change D.alg.action (mackeyFrame U V p.1 p.2) ((mackeyAsSum U V D a).val p.1 p.2) = a i
  rw [mackeyAsSum_apply,hpi,← IsometricAction.mul_apply,mul_inv_cancel,D.alg.action.one_apply]

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyAsSum_rightInverse : Function.RightInverse (mackeyFromSum U V D) (mackeyAsSum U V D) := by
  intro x
  apply Subtype.ext
  apply lp.ext
  funext o
  apply ZeroAtInftyContinuousMap.ext
  intro j
  rw [mackeyAsSum_apply]
  change D.alg.action (mackeyFrame U V o j)⁻¹ (mackeyUnblock U V D x (mackeyOrbit U V o j)) = _
  rw [mackeyUnblock_orbit,← IsometricAction.mul_apply,inv_mul_cancel,D.alg.action.one_apply]

def mackeyRawHom : B →⋆ₙₐ[𝕜] CS where
  toFun := mackeyAsSum U V D
  map_zero' := by
    apply Subtype.ext
    apply lp.ext
    funext o
    apply ZeroAtInftyContinuousMap.ext
    intro j
    rw [mackeyAsSum_apply]
    exact map_zero _
  map_add' a b := by
    apply Subtype.ext
    apply lp.ext
    funext o
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change (mackeyAsSum U V D (a+b)).val o j =
      (mackeyAsSum U V D a).val o j + (mackeyAsSum U V D b).val o j
    simp only [mackeyAsSum_apply]
    exact map_add _ _ _
  map_mul' a b := by
    apply Subtype.ext
    apply lp.ext
    funext o
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change (mackeyAsSum U V D (a*b)).val o j =
      (mackeyAsSum U V D a).val o j * (mackeyAsSum U V D b).val o j
    simp only [mackeyAsSum_apply]
    exact map_mul _ _ _
  map_smul' r a := by
    apply Subtype.ext
    apply lp.ext
    funext o
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change (mackeyAsSum U V D (r • a)).val o j = r • (mackeyAsSum U V D a).val o j
    simp only [mackeyAsSum_apply]
    exact D.alg.action.map_smul _ _ _
  map_star' a := by
    apply Subtype.ext
    apply lp.ext
    funext o
    apply ZeroAtInftyContinuousMap.ext
    intro j
    change (mackeyAsSum U V D (star a)).val o j = star ((mackeyAsSum U V D a).val o j)
    simp only [mackeyAsSum_apply]
    exact IsometricAction.PreservesStar.map_star (α := D.alg.action) _ _

def mackeyHom : EquivHom ((indObj U D).res V) (Coproduct.obj (mackeyBlockObj U V D)) where
  toHom := mackeyRawHom U V D
  equivariant g a := by
    apply Subtype.ext
    apply lp.ext
    funext o
    exact mackeyBlock_equivariant U V D g a o

omit [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace V] in
theorem mackeyHom_bijective : Function.Bijective (mackeyHom U V D).toHom :=
  ⟨(mackeyAsSum_leftInverse U V D).injective,(mackeyAsSum_rightInverse U V D).surjective⟩

end Bost.KK.Orbit
