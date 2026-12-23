module

public import Bost.LocallyCompact.CompactEndomorphismAction
public import Bost.Analytic.CrossedInvolution
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Star.Subalgebra

@[expose] public section

noncomputable section
open ContinuousLinearMap Filter Set


namespace Bost.Analytic.EquivariantHilbertModule

variable {G B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra B]
    {β : IsometricAction ℂ G B} (E : EquivariantHilbertModule β)

local notation "D" => E.hilbert.adjointable

local instance adjointableContinuousStar : ContinuousStar D :=
  E.hilbert.adjointableContinuousStar

local instance adjointableNormedAlgebra : NormedAlgebra ℂ D :=
  E.hilbert.adjointableNormedAlgebra

omit [TopologicalSpace G] in
theorem adjointableTranslate_mul (g : G) (x y : D) :
    E.translate g (x*y) = E.translate g x * E.translate g y :=
  Subtype.ext (E.translateMap_mul g x.val y.val)

omit [TopologicalSpace G] in
theorem adjointableTranslate_add (g : G) (x y : D) :
    E.translate g (x+y) = E.translate g x + E.translate g y :=
  Subtype.ext (map_add (E.translateMap g) x.val y.val)

omit [TopologicalSpace G] in
theorem adjointableTranslate_algebraMap (g : G) (r : ℂ) :
    E.translate g (algebraMap ℂ (↥D) r) = algebraMap ℂ (↥D) r := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  change E.act g (r • E.act g⁻¹ x) = r • x
  rw [map_smul, E.act_inv]

omit [TopologicalSpace G] in
theorem adjointableTranslate_star (g : G) (x : D) :
    E.translate g (star x) = star (E.translate g x) := by
  apply Subtype.ext
  exact (E.translate_isAdjoint g (E.hilbert.isAdjoint_star x)).unique (E.hilbert.isAdjoint_star (E.translate g x))

omit [TopologicalSpace G] in
theorem translate_star (g : G) (x : D) : E.translate g (star x) = star (E.translate g x) :=
  E.adjointableTranslate_star g x

omit [TopologicalSpace G] in
theorem conjugation_one (g : G) : E.translate g 1 = 1 := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  exact E.act_inv g x

def conjugationStarAlgHom (g : G) : E.hilbert.adjointable →⋆ₐ[ℂ] E.hilbert.adjointable where
  toFun := E.translate g
  map_zero' := Subtype.ext (map_zero (E.translateMap g))
  map_add' S T := Subtype.ext (map_add (E.translateMap g) S.val T.val)
  map_one' := E.conjugation_one g
  map_mul' S T := Subtype.ext (E.translateMap_mul g S.val T.val)
  map_star' := E.translate_star g
  commutes' r := by
    apply Subtype.ext
    change E.translateMap g (r • 1) = r • 1
    rw [map_smul,show E.translateMap g (1 : E.hilbert.V →L[ℂ] E.hilbert.V) = 1 from
      congrArg Subtype.val (E.conjugation_one g)]

private def adjointableTranslateAddHom (g : G) : D →+ D where
  toFun := E.translate g
  map_zero' := Subtype.ext (map_zero (E.translateMap g))
  map_add' := E.adjointableTranslate_add g

omit [TopologicalSpace G] in
private theorem adjointableTranslate_isometry (g : G) : Isometry (E.translate g) :=
  AddMonoidHomClass.isometry_of_norm (E.adjointableTranslateAddHom g)
    (fun x => E.norm_translateMap_apply g x.val)

def normContinuousEndomorphisms : StarSubalgebra ℂ (↥D) where
  carrier := {x | Continuous fun g : G => E.translate g x}
  zero_mem' := (continuous_const : Continuous fun _ : G => (0 : D)).congr
    (fun g => (show E.translate g 0 = 0 from Subtype.ext (map_zero (E.translateMap g))).symm)
  add_mem' {x y} hx hy := (hx.add hy).congr (fun g => (E.adjointableTranslate_add g x y).symm)
  one_mem' := (continuous_const : Continuous fun _ : G => (1 : D)).congr (fun g => by
    simpa only [map_one] using (E.adjointableTranslate_algebraMap g 1).symm)
  mul_mem' {x y} hx hy := (hx.mul hy).congr (fun g => (E.adjointableTranslate_mul g x y).symm)
  algebraMap_mem' r := continuous_const.congr (fun g => (E.adjointableTranslate_algebraMap g r).symm)
  star_mem' {x} hx := hx.star.congr (fun g => (E.adjointableTranslate_star g x).symm)

theorem isClosed_normContinuousEndomorphisms : IsClosed (E.normContinuousEndomorphisms : Set D) := by
  apply isClosed_of_closure_subset
  intro T hT
  change Continuous fun g : G => E.translate g T
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨S,hS,hTS⟩ := Metric.mem_closure_iff.mp hT (ε/3) (by positivity)
  have hS' : Continuous fun h : G => E.translate h S := hS
  filter_upwards [Metric.continuousAt_iff'.mp hS'.continuousAt (ε/3) (by positivity)] with h hh
  calc
    _ ≤ dist (E.translate h T) (E.translate h S) +
        dist (E.translate h S) (E.translate g S) + dist (E.translate g S) (E.translate g T) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(E.adjointableTranslate_isometry h).dist_eq, (E.adjointableTranslate_isometry g).dist_eq, dist_comm S T]
      linarith

instance : CompleteSpace ↥E.normContinuousEndomorphisms :=
  E.isClosed_normContinuousEndomorphisms.completeSpace_coe

instance normContinuousEndomorphismsCStarAlgebra : CStarAlgebra ↥E.normContinuousEndomorphisms :=
  letI : CStarAlgebra D := HilbertModule.complexAdjointable E.hilbert
  StarSubalgebra.cstarAlgebra E.normContinuousEndomorphisms
    (h_closed := E.isClosed_normContinuousEndomorphisms)

theorem mem_normContinuousEndomorphisms_of_fixed {T : D} (h : ∀ g : G, E.translate g T = T) :
    T ∈ E.normContinuousEndomorphisms := continuous_const.congr (fun g => (h g).symm)

theorem mem_normContinuousEndomorphisms_of_compact [E.StronglyContinuous]
    {T : D} (hT : T.val ∈ E.hilbert.compactOperators) : T ∈ E.normContinuousEndomorphisms :=
  (E.continuous_translate_compact hT).subtype_mk _

section Action

variable [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem adjointableTranslate_assoc (g h : G) (T : D) :
    E.translate (g*h) T = E.translate g (E.translate h T) := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [E.translate_val, E.translateMap_apply, mul_inv_rev, E.act_mul]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem adjointableTranslate_one (T : D) : E.translate 1 T = T := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro x
  simp only [E.translate_val, E.translateMap_apply, inv_one, E.act_one]

def NormContinuousEndomorphismAlgebra : Type _ := ↥E.normContinuousEndomorphisms

instance : CStarAlgebra E.NormContinuousEndomorphismAlgebra :=
  E.normContinuousEndomorphismsCStarAlgebra

local notation "C" => E.NormContinuousEndomorphismAlgebra

def normContinuousEndomorphism (T : C) : D := (show ↥E.normContinuousEndomorphisms from T).val

omit [IsTopologicalGroup G] in
theorem normContinuousEndomorphism_continuous (T : C) :
    Continuous fun g : G => E.translate g (E.normContinuousEndomorphism T) :=
  (show ↥E.normContinuousEndomorphisms from T).property

def mkNormContinuousEndomorphism (T : D) (hT : T ∈ E.normContinuousEndomorphisms) : C :=
  (⟨T,hT⟩ : ↥E.normContinuousEndomorphisms)

omit [IsTopologicalGroup G] in
theorem normContinuousEndomorphism_injective : Function.Injective E.normContinuousEndomorphism :=
  fun _ _ h => Subtype.ext h

def normContinuousEndomorphismsInclusion : C →⋆ₐ[ℂ] D where
  toFun := E.normContinuousEndomorphism
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  commutes' _ := rfl

def normContinuousTranslate (g : G) (T : C) : C :=
  E.mkNormContinuousEndomorphism (E.translate g (E.normContinuousEndomorphism T)) (by
    let T' := E.normContinuousEndomorphism T
    change Continuous fun h : G => E.translate h (E.translate g T')
    exact ((E.normContinuousEndomorphism_continuous T).comp (continuous_id.mul continuous_const)).congr
      (fun h => E.adjointableTranslate_assoc h g T'))

theorem normContinuousTranslate_one (T : C) : E.normContinuousTranslate 1 T = T :=
  E.normContinuousEndomorphism_injective (E.adjointableTranslate_one (E.normContinuousEndomorphism T))

theorem normContinuousTranslate_assoc (g h : G) (T : C) :
    E.normContinuousTranslate (g*h) T = E.normContinuousTranslate g (E.normContinuousTranslate h T) :=
  E.normContinuousEndomorphism_injective (E.adjointableTranslate_assoc g h (E.normContinuousEndomorphism T))

def normContinuousTranslateEquiv (g : G) : RingAut C where
  toFun := E.normContinuousTranslate g
  invFun := E.normContinuousTranslate g⁻¹
  left_inv T := by rw [← E.normContinuousTranslate_assoc, inv_mul_cancel, E.normContinuousTranslate_one]
  right_inv T := by rw [← E.normContinuousTranslate_assoc, mul_inv_cancel, E.normContinuousTranslate_one]
  map_mul' T S := E.normContinuousEndomorphism_injective
    (E.adjointableTranslate_mul g (E.normContinuousEndomorphism T) (E.normContinuousEndomorphism S))
  map_add' T S := E.normContinuousEndomorphism_injective
    (E.adjointableTranslate_add g (E.normContinuousEndomorphism T) (E.normContinuousEndomorphism S))

local instance : Group (RingAut C) := RingAut.instGroup _

def normContinuousTranslateHom : G →* RingAut C where
  toFun := E.normContinuousTranslateEquiv
  map_one' := RingEquiv.ext E.normContinuousTranslate_one
  map_mul' g h := RingEquiv.ext (E.normContinuousTranslate_assoc g h)

def normContinuousEndomorphismAction : IsometricAction ℂ G C where
  toMonoidHom := E.normContinuousTranslateHom
  norm_toMonoidHom g T := E.norm_translateMap_apply g (E.normContinuousEndomorphism T).val
  smul_toMonoidHom g r T := E.normContinuousEndomorphism_injective
    (Subtype.ext (map_smul (E.translateMap g) r (E.normContinuousEndomorphism T).val))

instance : E.normContinuousEndomorphismAction.PreservesStar :=
  ⟨fun g T => E.normContinuousEndomorphism_injective (E.adjointableTranslate_star g (E.normContinuousEndomorphism T))⟩

instance : E.normContinuousEndomorphismAction.StronglyContinuous :=
  ⟨fun T => (E.normContinuousEndomorphism_continuous T).subtype_mk _⟩

variable [E.StronglyContinuous]

def compactEndomorphismsInclusion : E.CompactEndomorphismAlgebra →⋆ₙₐ[ℂ] C where
  toFun T := E.mkNormContinuousEndomorphism (E.compactEndomorphism T)
    (E.mem_normContinuousEndomorphisms_of_compact (E.compactEndomorphism_mem T))
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [IsTopologicalGroup G] in
theorem norm_compactEndomorphismsInclusion (T : E.CompactEndomorphismAlgebra) :
    ‖E.compactEndomorphismsInclusion T‖ = ‖T‖ := rfl

theorem compactEndomorphismsInclusion_equivariant (g : G) (T : E.CompactEndomorphismAlgebra) :
    E.compactEndomorphismsInclusion (E.compactAction g T) =
      E.normContinuousEndomorphismAction g (E.compactEndomorphismsInclusion T) := by
  apply E.normContinuousEndomorphism_injective
  apply Subtype.ext
  exact E.compactAction_val g T

end Action

end Bost.Analytic.EquivariantHilbertModule
