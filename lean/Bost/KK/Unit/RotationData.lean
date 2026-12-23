module

public import Bost.KK.Uniqueness.Module
public import Bost.KK.Fiber.MixedCompact

@[expose] public noncomputable section

open ContinuousLinearMap

namespace Bost.KK.Unit

open Analytic Statement Bost.KK.Group


universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {B C : Type*} [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
  [NonUnitalNormedRing C] [StarRing C] [CStarRing C] [NormedSpace 𝕜 C] [StarModule 𝕜 C]
  [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)]
  {β : IsometricAction 𝕜 G B} {γ : IsometricAction 𝕜 G C}
  (d e : ContinuousKasparovCycle.{_, _, _, _, w} β γ)

structure RotationData where
  creation : B →L[𝕜] (d.E.hilbert.V →L[𝕜] e.E.hilbert.V)
  inner (b b' : B) (x y : d.E.hilbert.V) :
    e.E.hilbert.inner (creation b x) (creation b' y) =
      d.E.hilbert.inner x (d.representation (star b * b') y)
  dense : Dense (Submodule.span 𝕜
    (Set.range fun p : B × d.E.hilbert.V => creation p.1 p.2) : Set e.E.hilbert.V)
  rep (b b' : B) (x : d.E.hilbert.V) :
    e.representation b (creation b' x) = creation (b * b') x
  grading (b : B) (x : d.E.hilbert.V) :
    e.grading.val (creation b x) = creation b (d.grading.val x)
  action (g : G) (b : B) (x : d.E.hilbert.V) :
    e.E.act g (creation b x) = creation (β g b) (d.E.act g x)
  connection (b : B) : (creation b).comp d.operator.val - e.operator.val.comp (creation b)
    ∈ d.E.hilbert.mixedCompactOperators e.E.hilbert

namespace RotationData

variable {d e} (R : RotationData d e)

local notation "M" => d.E.hilbert
local notation "N" => e.E.hilbert
def genSource (p : B × (M).V) : (N).V := R.creation p.1 p.2

def genTarget (d : ContinuousKasparovCycle.{_, _, _, _, w} β γ) (p : B × d.E.hilbert.V) : d.E.hilbert.V :=
  d.representation p.1 p.2

local notation "U" => R.genSource
local notation "V" => genTarget d

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inner_generators (p q : B × (M).V) :
    (M).inner (V p) (V q) = (N).inner (U p) (U q) := by
  change (M).inner (d.representation p.1 p.2) (d.representation q.1 q.2) =
    (N).inner (R.creation p.1 p.2) (R.creation q.1 q.2)
  rw [R.inner, (d.representation_star p.1) p.2 (d.representation q.1 q.2), map_mul]
  rfl

def inclusion : (N).V →L[𝕜] (M).V := Uniqueness.spanMap N M U V

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_creation (b : B) (x : (M).V) : R.inclusion (R.creation b x) = d.representation b x := by
  have h := Uniqueness.spanMap_apply N M U V R.dense R.inner_generators (Finsupp.single (b,x) (1 : 𝕜))
  simpa only [Finsupp.linearCombination_single, one_smul, genSource, genTarget, inclusion] using h

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_inner (x y : (N).V) : (M).inner (R.inclusion x) (R.inclusion y) = (N).inner x y := by
  have hc : Continuous fun z : (N).V × (N).V => (M).inner (R.inclusion z.1) (R.inclusion z.2) :=
    (M).continuous_pairing.comp ((R.inclusion.continuous.comp continuous_fst).prodMk
      (R.inclusion.continuous.comp continuous_snd))
  refine (Uniqueness.denseRange_combination N U R.dense).induction_on₂
    (isClosed_eq hc (N).continuous_pairing) (fun a b => ?_) x y
  change (M).inner (R.inclusion (Finsupp.linearCombination 𝕜 U a))
    (R.inclusion (Finsupp.linearCombination 𝕜 U b)) = _
  rw [show R.inclusion (Finsupp.linearCombination 𝕜 U a) = Finsupp.linearCombination 𝕜 V a from
      Uniqueness.spanMap_apply N M U V R.dense R.inner_generators a,
    show R.inclusion (Finsupp.linearCombination 𝕜 U b) = Finsupp.linearCombination 𝕜 V b from
      Uniqueness.spanMap_apply N M U V R.dense R.inner_generators b]
  exact Uniqueness.combination_inner N M U V R.inner_generators a b

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem norm_inclusion (x : (N).V) : ‖R.inclusion x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (M).inner_norm, ← (N).inner_norm, R.inclusion_inner]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_injective : Function.Injective R.inclusion :=
  (AddMonoidHomClass.isometry_of_norm R.inclusion R.norm_inclusion).injective

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem ext_creation {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {S T : (N).V →L[𝕜] W}
    (h : ∀ b x, S (R.creation b x) = T (R.creation b x)) : S = T := by
  have hs : Submodule.span 𝕜 (Set.range U) ≤ (S.toLinearMap - T.toLinearMap).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨b,x⟩,rfl⟩
    exact sub_eq_zero.mpr (h b x)
  apply ContinuousLinearMap.ext
  intro x
  exact closure_minimal (show (Submodule.span 𝕜 (Set.range U) : Set (N).V) ⊆ {z | S z = T z} from
    fun y hy => sub_eq_zero.mp (hs hy)) (isClosed_eq S.continuous T.continuous) (R.dense x)

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_rep (b : B) (z : (N).V) : R.inclusion (e.representation b z) = d.representation b (R.inclusion z) := by
  have h : R.inclusion.comp (e.representation b) = (d.representation b).comp R.inclusion :=
    R.ext_creation fun c x => by
      rw [comp_apply, R.rep, R.inclusion_creation, map_mul]
      rw [comp_apply, R.inclusion_creation]
      rfl
  exact congrArg (fun S : (N).V →L[𝕜] (M).V => S z) h

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_grading (z : (N).V) : R.inclusion (e.grading.val z) = d.grading.val (R.inclusion z) := by
  have h : R.inclusion.comp e.grading.val = d.grading.val.comp R.inclusion :=
    R.ext_creation fun b x => by
      rw [comp_apply, R.grading, R.inclusion_creation, comp_apply, R.inclusion_creation]
      exact (congrArg (fun S : (M).V →L[𝕜] (M).V => S x) (d.representation_even b)).symm
  exact congrArg (fun S : (N).V →L[𝕜] (M).V => S z) h

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem inclusion_action (g : G) (z : (N).V) : R.inclusion (e.E.act g z) = d.E.act g (R.inclusion z) := by
  have h : R.inclusion.comp (e.E.act g).toLinearIsometry.toContinuousLinearMap =
      (d.E.act g).toLinearIsometry.toContinuousLinearMap.comp R.inclusion :=
    R.ext_creation fun b x => by
      change R.inclusion (e.E.act g (R.creation b x)) = d.E.act g (R.inclusion (R.creation b x))
      rw [R.action, R.inclusion_creation, R.inclusion_creation, ← d.representation_equivariant g b,
        EquivariantHilbertModule.translateMap_apply, ← d.E.act_mul, inv_mul_cancel, d.E.act_one]
  exact congrArg (fun S : (N).V →L[𝕜] (M).V => S z) h

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem creation_balance (b c : B) (x : (M).V) :
    R.creation (b * c) x = R.creation b (d.representation c x) := by
  apply R.inclusion_injective
  rw [R.inclusion_creation, R.inclusion_creation, map_mul]
  rfl

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem creation_inclusion (b : B) (z : (N).V) : R.creation b (R.inclusion z) = e.representation b z := by
  apply R.inclusion_injective
  rw [R.inclusion_creation, R.inclusion_rep]

omit [CStarRing B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B]
    [IsScalarTower 𝕜 C C] [SMulCommClass 𝕜 C C] [CompleteSpace C] [Fact (IsCStar 𝕜 C)] in
theorem creation_inner (b : B) (z : (N).V) (x : (M).V) :
    (N).inner z (R.creation b x) = (M).inner (R.inclusion z) (d.representation b x) := by
  rw [← R.inclusion_inner, R.inclusion_creation]

end RotationData

end Bost.KK.Unit
