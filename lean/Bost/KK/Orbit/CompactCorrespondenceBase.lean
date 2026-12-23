module

public import Bost.KK.Associativity.CreationRankOne
public import Bost.KK.Associativity.AmplificationContinuity
public import Bost.KK.Descent.Push

@[expose] public noncomputable section

open CategoryTheory ContinuousLinearMap

namespace Bost.KK.Orbit

open Analytic Statement Associativity Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y Z : Obj.{u} 𝕜 G} (c : X.Cycle Y) (d : Y.Cycle Z) (e : X.Cycle Z)

local instance compactCorrYReal : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance compactCorrZReal : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩

variable {T : c.E.hilbert.V →L[𝕜] d.E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith c.toKasparovCycle d.toKasparovCycle e.toKasparovCycle T)

local notation "N" => d.E.hilbert
local notation "P" => e.E.hilbert
local notation "M₀" => c.E.hilbert
local notation "amp" => ampHom (And.left hT) (And.left (And.right hT))

include hT in
theorem compact_creation_of_compact_rep
    (hd : ∀ b, d.representation b ∈ (N).compactOperators) (x : (M₀).V) :
    T x ∈ (N).mixedCompactOperators (P) := by
  let S := ((N).mixedCompactOperators (P)).comap T.toLinearMap
  have hclosed : IsClosed (S : Set (M₀).V) :=
    (Submodule.isClosed_topologicalClosure _).preimage T.continuous
  have hmem (b : Y.alg.carrier) : (M₀).right b x ∈ S := by
    change T ((M₀).right b x) ∈ (N).mixedCompactOperators (P)
    have heq : T ((M₀).right b x) = (T x).comp (d.representation b) := by
      ext η
      exact creation_balanced_ofInner hT.1 hT.2.1 b x η
    rw [heq]
    exact (N).postcomp_mixedCompact (N) (P) (T x)
      (fun η a => productWith_right hT x η a) (hd b)
  have hx : x ∈ closure (S : Set (M₀).V) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨b,hb⟩ := exists_right_near Y (M₀) x ε hε
    exact ⟨(M₀).right b x, hmem b, by simpa only [dist_eq_norm] using hb⟩
  exact closure_minimal subset_rfl hclosed hx

include hT in
theorem compact_amp_of_compact_rep
    (hd : ∀ b, d.representation b ∈ (N).compactOperators) (K : (M₀).adjointable)
    (hK : K.val ∈ (M₀).compactOperators) : (amp K).val ∈ (P).compactOperators := by
  let L : (M₀).adjointable →L[𝕜] ((P).V →L[𝕜] (P).V) :=
    LinearMap.mkContinuous ((P).adjointable.toSubmodule.subtype.comp (amp).toAlgHom.toLinearMap) 1
      (fun a => (ampHom_norm_le hT.1 hT.2.1 a).trans_eq (one_mul _).symm)
  change L K ∈ (P).compactOperators
  refine (M₀).mapsTo_compact_of_adjointable (P) L (fun x y => ?_) hK
  change (amp ((M₀).adjointableRankOne x y)).val ∈ (P).compactOperators
  rw [ampHom_rankOne_creation hT.1 hT.2.1]
  exact (P).precomp_mixedCompact (N) (P) (creationAdjointOfInner hT.1 hT.2.1 y) (T y)
    (fun a b => by rw [← (N).inner_star, ← (P).inner_star, creationAdjointOfInner_isAdjoint hT.1 hT.2.1])
    (compact_creation_of_compact_rep c d e hT hd x)

include hT in
theorem compactCorr_amp_rep (a : X.alg.carrier) :
    amp (repAdj c.toKasparovCycle a) = repAdj e.toKasparovCycle a := by
  apply Subtype.ext
  apply amp_ext hT.2.1
  intro x y
  rw [ampHom_apply]
  exact (hT.2.2.1 a x y).symm

include hT in
theorem compactCorr_amp_grade (hd : d.grading = 1) : amp c.grading = e.grading := by
  apply Subtype.ext
  apply amp_ext hT.2.1
  intro x y
  rw [ampHom_apply, hT.2.2.2.1]
  rw [hd]
  rfl

include hT in
theorem compactCorr_amp_defect (a : X.alg.carrier) (g : G) :
    ((amp ((c.E.translate g c.operator - c.operator) * repAdj c.toKasparovCycle a))).val =
      (e.E.translateMap g (amp c.operator).val - (amp c.operator).val) * e.representation a := by
  let F := (amp)
  have htr : F (c.E.translate g c.operator) = e.E.translate g (F c.operator) :=
    (ampHom_translate hT.1 hT.2.1 hT.2.2.2.2.1 g c.operator).symm
  have hrep : F (repAdj c.toKasparovCycle a) = repAdj e.toKasparovCycle a := compactCorr_amp_rep c d e hT a
  have h : F ((c.E.translate g c.operator - c.operator) * repAdj c.toKasparovCycle a) =
      (e.E.translate g (F c.operator) - F c.operator) * repAdj e.toKasparovCycle a := by
    calc
      _ = F (c.E.translate g c.operator - c.operator) * F (repAdj c.toKasparovCycle a) := map_mul F _ _
      _ = (F (c.E.translate g c.operator) - F c.operator) * F (repAdj c.toKasparovCycle a) :=
        congrArg (fun x => x * F (repAdj c.toKasparovCycle a)) (map_sub F _ _)
      _ = _ := congrArg₂ (· * ·) (congrArg (fun x => x - F c.operator) htr) hrep
  exact congrArg Subtype.val h

end Bost.KK.Orbit
