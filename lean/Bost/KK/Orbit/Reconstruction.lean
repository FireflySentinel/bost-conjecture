module

public import Bost.KK.Orbit.ProductFibers
public import Bost.KK.Orbit.CompactCorrespondence
public import Bost.KK.Orbit.ReconstructionCreation

@[expose] public noncomputable section

open scoped Classical ZeroAtInfty
open ContinuousLinearMap CategoryTheory

namespace Bost.KK.Orbit

open Analytic Statement LocallyCompact Uniqueness

universe u v
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true
attribute [local reducible] ProductWith Obj.res Obj.pullback StarObj restrictedCycle

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (U : OpenSubgroup G) {X : Obj.{u} 𝕜 U} {Y : Obj.{u} 𝕜 G}
  (d e : (indObj U X).Cycle Y)

local instance orbitReconstructFinalCoeff : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

local notation "c" => restrictedCycle U X Y d
local notation "M₀" => d.E.hilbert
local notation "N" => e.E.hilbert
local notation "R" => GAlgebra.carrier (Obj.alg (indObj U X))
local notation "A" => X.alg.carrier
local notation "B" => Y.alg.carrier
local notation "E" => fiberModules U c
local notation "H" => Coproduct.moduleSum E
local notation "IC" => indCycle U c
local notation "CC" => counitPullback U Y
local notation "s" => representatives U

variable {T : (indCycle U (restrictedCycle U X Y d)).E.hilbert.V →L[𝕜] (counitPullback U Y).E.hilbert.V →L[𝕜] e.E.hilbert.V}
  (hT : ProductWith (indCycle U (restrictedCycle U X Y d)).toKasparovCycle (counitPullback U Y).toKasparovCycle e.toKasparovCycle T)

local notation "gen" => fiberGen U c e T

def translatedProjection (i : Cosets U) : (N).V →L[𝕜] (M₀).V :=
  (d.E.act (s i)).toLinearIsometry.toContinuousLinearMap.comp (fiberProjection U c e hT i)

def translatedInclusion (i : Cosets U) : (M₀).V →L[𝕜] (N).V :=
  (fiberInclusion U c e hT i).comp (d.E.act (s i)⁻¹).toLinearIsometry.toContinuousLinearMap

omit [T2Space G] in
theorem translatedProjection_adjoint (i : Cosets U) (x : (N).V) (y : (M₀).V) :
    (M₀).inner (translatedProjection U d e hT i x) y = (N).inner x (translatedInclusion U d e hT i y) := by
  change (M₀).inner (d.E.act (s i) (fiberProjection U c e hT i x)) y =
    (N).inner x (fiberInclusion U c e hT i (d.E.act (s i)⁻¹ y))
  rw [← fiberProjection_adjoint U c e hT,twistedModule_inner]
  change (M₀).inner (d.E.act (s i) (fiberProjection U c e hT i x)) y =
    Y.alg.action (s i) ((M₀).inner (fiberProjection U c e hT i x) (d.E.act (s i)⁻¹ y))
  rw [← d.E.act_inner,← d.E.act_mul,mul_inv_cancel,d.E.act_one]

omit [T2Space G] in
theorem translatedProjection_surj (i : Cosets U) : Function.Surjective (translatedProjection U d e hT i) :=
  (d.E.act (s i)).surjective.comp (fiberProjection_surj U c e hT i)

omit [T2Space G] in
theorem reconstruct_single (i : Cosets U) (a : A) :
    reconstruct U d e hT (singleCoeff U i a) =
      (d.representation (singleCoeff U i a)).comp (translatedProjection U d e hT i) := by
  apply ContinuousLinearMap.ext_on (fiberGen_dense U c e hT)
  rintro _ ⟨⟨j,x,b⟩,rfl⟩
  rw [reconstruct_gen U d e hT,ContinuousLinearMap.comp_apply]
  change d.representation (singleCoeff U j ((singleCoeff U i a) j)) (d.E.act (s j) ((E j).right b x)) =
    d.representation (singleCoeff U i a) (d.E.act (s i) (fiberProjection U c e hT i (gen (j,x,b))))
  rw [fiberProjection_gen]
  by_cases he : i=j
  · subst j
    rw [ite_eq_left rfl]
    have h : (singleCoeff U i a) i = a := by change (if i=i then a else 0) = _; rw [ite_eq_left rfl]
    rw [h]
  · rw [ite_eq_right he]
    have h : (singleCoeff U i a) j = 0 := by change (if j=i then a else 0) = _; rw [ite_eq_right (Ne.symm he)]
    rw [h]
    have hz : singleCoeff U (X := X) j 0 = 0 := by ext k; by_cases hk : k=j <;> simp [singleCoeff,HilbertModule.singletonSection,hk]
    rw [hz,map_zero,zero_apply,map_zero,map_zero]

omit [T2Space G] in
theorem reconstruct_dense (he : Essential d) : Dense (Submodule.span 𝕜
    (Set.range fun p : R × (N).V => reconstruct U d e hT p.1 p.2) : Set (M₀).V) := by
  let S := Submodule.span 𝕜 (Set.range fun p : R × (N).V => reconstruct U d e hT p.1 p.2)
  have hrep (a : R) (x : (M₀).V) : d.representation a x ∈ S.topologicalClosure := by
    let L := (KasparovCycle.representationCLM _ d.toKasparovCycle).flip x
    have hs : Submodule.span 𝕜 (Set.range fun p : Cosets U × A => singleCoeff U p.1 p.2) ≤ S.topologicalClosure.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,a⟩,rfl⟩
      obtain ⟨y,hy⟩ := translatedProjection_surj U d e hT i x
      apply S.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨(singleCoeff U i a,y),?_⟩
      change reconstruct U d e hT (singleCoeff U i a) y = d.representation (singleCoeff U i a) x
      rw [reconstruct_single U d e hT,ContinuousLinearMap.comp_apply,hy]
    exact closure_minimal hs ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (singleton_dense a)
  have hS : Submodule.span 𝕜 (Set.range fun p : R × (M₀).V => d.representation p.1 p.2) ≤ S.topologicalClosure :=
    Submodule.span_le.mpr (by rintro _ ⟨⟨a,x⟩,rfl⟩; exact hrep a x)
  exact fun x => closure_minimal hS (Submodule.isClosed_topologicalClosure _) (he x)

omit [T2Space G] in
theorem translatedProjection_amp (i : Cosets U) (x : (N).V) :
    translatedProjection U d e hT i ((Associativity.ampHom hT.1 hT.2.1 (IC).operator).val x) =
      (d.E.translate (s i) d.operator).val (translatedProjection U d e hT i x) := by
  change d.E.act (s i) (fiberProjection U c e hT i ((Associativity.ampHom hT.1 hT.2.1 (IC).operator).val x)) =
    d.E.act (s i) (d.operator.val (d.E.act (s i)⁻¹ (d.E.act (s i) (fiberProjection U c e hT i x))))
  rw [fiberProjection_amp,← d.E.act_mul,inv_mul_cancel,d.E.act_one]
  rfl

include hT in
omit [T2Space G] in
theorem reconstruct_connection_single (hs : star d.operator = d.operator) (i : Cosets U) (a : A) :
    (reconstruct U d e hT (singleCoeff U i a)).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val -
      d.operator.val.comp (reconstruct U d e hT (singleCoeff U i a)) ∈ (N).mixedCompactOperators (M₀) := by
  let b := singleCoeff U i a
  let Δ := d.E.translate (s i) d.operator - d.operator
  let K := d.representation b * Δ.val - (d.operator.val * d.representation b - d.representation b * d.operator.val)
  have hΔ : star Δ = Δ := by
    change star (d.E.translate (s i) d.operator - d.operator) = _
    have ht : star (d.E.translate (s i) d.operator) = d.E.translate (s i) d.operator := by
      apply Subtype.ext
      have hh := d.E.translate_isAdjoint (s i) ((M₀).isAdjoint_star d.operator)
      rw [hs] at hh
      exact ((M₀).isAdjoint_star (d.E.translate (s i) d.operator)).unique hh
    rw [star_sub,ht,hs]
  have hD : d.representation b * Δ.val ∈ (M₀).compactOperators := by
    have h := rep_mul_star_mem_compact d.toKasparovCycle Δ (fun a => d.compact_equivariance (s i) a) b
    rwa [hΔ] at h
  have hk : K ∈ (M₀).compactOperators := (M₀).compactOperators.sub_mem hD (d.compact_commutator b)
  have hComp := (N).compact_comp_mem_mixedCompact (M₀) (translatedProjection U d e hT i)
    (translatedInclusion U d e hT i) (translatedProjection_adjoint U d e hT i) hk
  have he : (reconstruct U d e hT b).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val -
      d.operator.val.comp (reconstruct U d e hT b) = K.comp (translatedProjection U d e hT i) := by
    rw [reconstruct_single U d e hT]
    ext x
    simp only [_root_.sub_apply,ContinuousLinearMap.comp_apply]
    rw [translatedProjection_amp U d e hT i x]
    let y := translatedProjection U d e hT i x
    change d.representation b ((d.E.translate (s i) d.operator).val y) - d.operator.val (d.representation b y) =
      d.representation b ((d.E.translate (s i) d.operator).val y - d.operator.val y) -
        (d.operator.val (d.representation b y) - d.representation b (d.operator.val y))
    rw [map_sub]
    abel
  rw [he]
  exact hComp

omit [T2Space G] in
theorem reconstruct_connection (hs : star d.operator = d.operator) (a : R) :
    (reconstruct U d e hT a).comp (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val -
      d.operator.val.comp (reconstruct U d e hT a) ∈ (N).mixedCompactOperators (M₀) := by
  let L : R →L[𝕜] ((N).V →L[𝕜] (M₀).V) :=
    (((compL 𝕜 (N).V (N).V (M₀).V).flip (Associativity.ampHom hT.1 hT.2.1 (IC).operator).val).comp
      (reconstruct U d e hT)) - ((compL 𝕜 (N).V (M₀).V (M₀).V) d.operator.val).comp (reconstruct U d e hT)
  let S := ((N).mixedCompactOperators (M₀)).comap L.toLinearMap
  have hs' : Submodule.span 𝕜 (Set.range fun p : Cosets U × A => singleCoeff U p.1 p.2) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,b⟩,rfl⟩
    exact reconstruct_connection_single U d e hT hs i b
  exact closure_minimal hs' ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (singleton_dense a)

variable (hps : star (indCycle U (restrictedCycle U X Y d)).operator = (indCycle U (restrictedCycle U X Y d)).operator)
  (hqg : (counitPullback U Y).grading = 1)
  (hqc : ∀ b, (counitPullback U Y).representation b ∈ (counitPullback U Y).E.hilbert.compactOperators)

def reconstructRotation (hs : star d.operator = d.operator) (he : Essential d) :
    Unit.RotationData (compactCorrProduct (IC) (CC) e hT hps hqg hqc) d where
  creation := reconstruct U d e hT
  inner := reconstruct_inner U d e hT
  dense := reconstruct_dense U d e hT he
  rep := reconstruct_rep U d e hT
  grading := reconstruct_grading U d e hT
  action := reconstruct_action U d e hT
  connection := reconstruct_connection U d e hT hs

end Bost.KK.Orbit
