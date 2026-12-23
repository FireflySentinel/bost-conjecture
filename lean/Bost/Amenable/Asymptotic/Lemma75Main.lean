module

public import Bost.Amenable.Asymptotic.Lemma75Class

@[expose] public section

noncomputable section
open Set Filter Topology TopologicalSpace
open scoped ZeroAtInfty BoundedContinuousFunction unitInterval

namespace Bost.Asymptotic

open Analytic Statement KK KK.Group Criterion.Universal Amenable.HigsonKasparov.OddSuspension

universe u v

theorem chain_three {A : Type*} [Ring A] (a b c x w : A) :
    a - c * w = (a - b * x) + (b - c) * x + c * (x - w) := by
  noncomm_ring

theorem chain_star {A : Type*} [AddCommGroup A] [StarAddMonoid A] (b x w : A) :
    b - star w = (b - star x) + star (x - w) := by
  rw [star_sub]
  abel

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : Obj.{u} ℂ G} (E : HilbertObj B)

local instance mainStage1 : Fact (IsCStar ℂ B.alg.carrier) := ⟨B.admissible.2.1⟩

local instance mainStage2 : CStarAlgebra E.module.hilbert.adjointable :=
  HilbertModule.complexAdjointable E.module.hilbert

local instance mainStage3 : NonUnitalCStarAlgebra E.compacts.alg.carrier :=
  GAlgebra.toNonUnitalCStarAlgebra E.compacts.alg

local instance mainStage4 : PartialOrder (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrder _

local instance mainStage5 : StarOrderedRing (openCube 1 →ᵇ E.module.hilbert.adjointable) :=
  CStarAlgebra.spectralOrderedRing _

theorem rhoOddCycle_class_eq_weightCycle {S : Set E.module.hilbert.adjointable}
    (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion S)
    (φ : AsymptoticMorphism
      (suspensionAction (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
      E.compacts.alg.action)
    (s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)
    (hlim : ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
      Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
        cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x) atTop (𝓝 0))
    (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)
    (hy : s (unitSectionHom circleGenerator) ∈ S)
    (hyF : F - s (unitSectionHom circleGenerator) - 1 ∈ range E.compactsInclusion)
    (h1 : (s (unitSectionHom circleGenerator) - (F - 1)).val ∈ E.module.hilbert.compactOperators)
    (h2 : (s (unitSectionHom (star circleGenerator)) - star (F - 1)).val ∈
      E.module.hilbert.compactOperators)
    (h3 : (s (unitSectionHom (star circleGenerator * circleGenerator)) -
      star (F - 1) * (F - 1)).val ∈ E.module.hilbert.compactOperators) :
    Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp)
        (rhoOddCycle (B := B) ⟨E, φ⟩) =
      Quotient.mk (oddHomotopySetoid (Obj.unit (G := G)) B.susp) (weightCycle E F hF) := by
  have hr : Radius F (etaRadius w 0) :=
    etaRadius_radius w F _ hy hyF le_rfl zero_le_one
  have lift (i j : Fin 2) := exists_rhoEntry_lift (B := B) ⟨E, φ⟩
    ⟨fun t : I => bottHomotopy t i j, continuous_bottHomotopy i j⟩
  obtain ⟨W00, h00⟩ := lift 0 0
  obtain ⟨W01, h01⟩ := lift 0 1
  obtain ⟨W10, h10⟩ := lift 1 0
  obtain ⟨W11, h11⟩ := lift 1 1
  let V : C(I, openCube 1 →ᵇ
      (sumModule E.module.hilbert E.module.hilbert).adjointable) :=
    ⟨fun t => matrixFamily E (W00 t) (W01 t) (W10 t) (1 + W11 t),
      continuous_matrixFamily E W00.continuous W01.continuous W10.continuous
        (continuous_const.add W11.continuous)⟩
  have hVn (t : I) : Negligible E.double
      (V t - rhoProjection (B := B) ⟨E, φ⟩ (bottHomotopy t)) := by
    have e : V t - rhoProjection (B := B) ⟨E, φ⟩ (bottHomotopy t) =
        matrixFamily E (W00 t - rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy t 0 0))
          (W01 t - rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy t 0 1))
          (W10 t - rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy t 1 0))
          (W11 t - rhoEntry (B := B) ⟨E, φ⟩ (bottHomotopy t 1 1)) := by
      refine (matrixFamily_sub E _ _ _ _ _ _ _ _).trans ?_
      rw [add_sub_add_left_eq_sub]
    rw [e]
    exact negligible_matrixFamily E (h00 t) (h01 t) (h10 t) (h11 t)
  have hV (t : I) : ProjectionFamily E.double (V t) :=
    (rhoProjection_family (B := B) ⟨E, φ⟩ (bottHomotopy_entries t)).of_close (hVn t)
  have h0 : ProjectionFamily E.double (rhoProjection (B := B) ⟨E, φ⟩ bottEntry) :=
    rhoProjection_family (B := B) ⟨E, φ⟩ bottEntry_projectionEntries
  have hd0 : Negligible E.double (V 0 - rhoProjection (B := B) ⟨E, φ⟩ bottEntry) := by
    have h := hVn 0
    rwa [bottHomotopy_zero] at h
  have p1 := ProjectionFamily.class_eq_of_close (E := E.double) h0 (hV 0) hd0
  have p2 := ProjectionFamily.class_eq_of_path (E := E.double) V hV
  have hc : ProjectionFamily E.double (circleFamily F (etaRadius w 0)) :=
    circleFamily_family hF hr
  have hT : ProjectionFamily E.double (rotationFamily E (etaRadius w 0) 1 *
      circleFamily F (etaRadius w 0) * star (rotationFamily E (etaRadius w 0) 1)) :=
    hc.conjugate_family
      (fun x => congrArg (fun f => f x) (star_rotationFamily_mul E hr.selfAdjoint 1))
      (fun g => rotationFamily_translate_negligible E hr g 1)
      (rotationFamily_continuous_translate E hr 1)
  have hd1 : Negligible E.double (rotationFamily E (etaRadius w 0) 1 *
      circleFamily F (etaRadius w 0) * star (rotationFamily E (etaRadius w 0) 1) - V 1) := by
    have hn {a b c : openCube 1 →ᵇ E.module.hilbert.adjointable} (hab : Negligible E (a - b))
        (hbc : Negligible E (b - c)) : Negligible E (c - a) := by
      have h := (hab.add hbc).neg
      rwa [sub_add_sub_cancel, neg_sub] at h
    have hn' {a b c : openCube 1 →ᵇ E.module.hilbert.adjointable} (hab : Negligible E (a - b))
        (hbc : Negligible E (1 + b - c)) : Negligible E (c - (1 + a)) := by
      refine hn (b := 1 + b) ?_ hbc
      rwa [add_sub_add_left_eq_sub]
    rw [rotationFamily_conjugate]
    refine Eq.mp (congrArg (Negligible E.double)
      (matrixFamily_sub E _ _ _ _ _ _ _ _).symm) ?_
    exact negligible_matrixFamily E
      (hn (h00 1) (negligible_entry_first E w φ s hlim F hF hr h3))
      (hn (h01 1) (negligible_entry_upper E w φ s hlim F hF hr h1 h2))
      (hn (h10 1) (negligible_entry_lower E w φ s hlim F hF hr h1 h2))
      (hn' (h11 1) (negligible_entry_last E w φ s hlim F hF hr h3))
  have p3 := ProjectionFamily.class_eq_of_close (E := E.double) (hV 1) hT hd1
  have p4 := conjugate_class_eq_circleFamily E w F hr hc hT
  have p5 := circleFamily_class_eq_weightCycle E w F hF _ hy hyF hc
  exact p1.trans (p2.trans (p3.trans (p4.symm.trans p5)))

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem scalarCycle_isEta_data (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F)
    (φ : AsymptoticMorphism
      (suspensionAction (suspensionAction (Obj.unit (G := G) : Obj.{u} ℂ G).alg.action 1) 1)
      E.compacts.alg.action)
    (h : (scalarCycle E F hF).IsEta φ) :
    ∃ (s : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier → E.module.hilbert.adjointable)
      (w : QuasicentralUnit E.compacts.alg.action E.compactsInclusion
        (range (scalarRepresentation E) ∪ range s)),
      (∀ x y, s (x * y) - s x * s y ∈ range E.compactsInclusion) ∧
      (∀ x, s (star x) - star (s x) ∈ range E.compactsInclusion) ∧
      (∀ a, s (scalarCoefficientSection circleGenerator a) -
        (F - 1) * scalarRepresentation E a ∈ range E.compactsInclusion) ∧
      ∀ (f : C₀(openCube 1, ℂ)) (x : Susp 1 (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier),
        Tendsto (fun t => E.compactsInclusion (φ.map t (scalarCoefficientSection f x)) -
          cfc (extendZero cubeCoordinate f) (E.compactsInclusion (w.unit t)) * s x)
          atTop (𝓝 0) := by
  obtain ⟨s, w, hmul, -, -, hstar, hgen, hlim⟩ := h
  exact ⟨s, w, hmul, hstar, hgen, hlim⟩

theorem rhoTwo_evenEta_scalarCycle [T2Space G] [SecondCountableTopology G]
    (F : E.module.hilbert.adjointable) (hF : ScalarFredholm E F) :
    rhoTwo (evenEta (Obj.unit (G := G)) B
        (Quotient.mk (evenHomotopySetoid (Obj.unit (G := G)) B) (scalarCycle E F hF))) =
      cls (weightCycle E F hF).suspensionCycle := by
  obtain ⟨φ, hφ⟩ := (scalarCycle E F hF).exists_isEta
  refine (congrArg rhoTwo (evenEta_mk (scalarCycle E F hF) φ hφ)).trans ?_
  obtain ⟨s, w, hmul, hstar, hgen, hlim⟩ := scalarCycle_isEta_data E F hF φ hφ
  have mem (x : E.module.hilbert.adjointable) (hx : x ∈ range E.compactsInclusion) :
      x.val ∈ E.module.hilbert.compactOperators := (E.mem_range_compactsInclusion x).mp hx
  have hg : s (unitSectionHom circleGenerator) - (F - 1) ∈ range E.compactsInclusion := by
    let one : (Obj.unit (G := G) : Obj.{u} ℂ G).alg.carrier := ULift.up 1
    have h := hgen one
    have e1 : scalarCoefficientSection circleGenerator one =
        unitSectionHom.{u} (G := G) circleGenerator :=
      ZeroAtInftyContinuousMap.ext fun x => by
        apply ULift.ext
        change circleGenerator x * 1 = circleGenerator x
        rw [mul_one]
    have e2 : (F - 1) * scalarRepresentation E one = F - 1 := by
      change (F - 1) * ((1 : ℂ) • 1) = F - 1
      rw [one_smul, mul_one]
    rw [e1, e2] at h
    exact h
  have h1 := mem _ hg
  have hstarx : s (unitSectionHom (star circleGenerator)) -
      star (s (unitSectionHom circleGenerator)) ∈ range E.compactsInclusion := by
    rw [map_star]
    exact hstar _
  have h2 : (s (unitSectionHom (star circleGenerator)) - star (F - 1)).val ∈
      E.module.hilbert.compactOperators := by
    have h := E.module.hilbert.compactOperators.add_mem (mem _ hstarx)
      (KK.Uniqueness.star_val_mem_compact E.module.hilbert h1)
    have e : s (unitSectionHom (star circleGenerator)) - star (F - 1) =
        (s (unitSectionHom (star circleGenerator)) -
          star (s (unitSectionHom circleGenerator))) +
          star (s (unitSectionHom circleGenerator) - (F - 1)) :=
      chain_star (A := E.module.hilbert.adjointable) _ _ _
    rw [e]
    exact h
  have h3 : (s (unitSectionHom (star circleGenerator * circleGenerator)) -
      star (F - 1) * (F - 1)).val ∈ E.module.hilbert.compactOperators := by
    have hm : s (unitSectionHom (star circleGenerator * circleGenerator)) -
        s (unitSectionHom (star circleGenerator)) * s (unitSectionHom circleGenerator) ∈
          range E.compactsInclusion := by
      rw [map_mul]
      exact hmul _ _
    have a := E.module.hilbert.mul_adjointable_mem_compact
      (s (unitSectionHom circleGenerator)) h2
    have b := E.module.hilbert.adjointable_mul_mem_compact (star (F - 1)) h1
    have h := E.module.hilbert.compactOperators.add_mem
      (E.module.hilbert.compactOperators.add_mem (mem _ hm) a) b
    have e : s (unitSectionHom (star circleGenerator * circleGenerator)) -
          star (F - 1) * (F - 1) =
        (s (unitSectionHom (star circleGenerator * circleGenerator)) -
            s (unitSectionHom (star circleGenerator)) * s (unitSectionHom circleGenerator)) +
          (s (unitSectionHom (star circleGenerator)) - star (F - 1)) *
            s (unitSectionHom circleGenerator) +
          star (F - 1) * (s (unitSectionHom circleGenerator) - (F - 1)) :=
      chain_three (A := E.module.hilbert.adjointable) _ _ _ _ _
    rw [e]
    exact h
  have hyF : F - s (unitSectionHom circleGenerator) - 1 ∈ range E.compactsInclusion := by
    obtain ⟨k, hk⟩ := hg
    refine ⟨-k, ?_⟩
    rw [map_neg, hk]
    abel
  exact congrArg oddClass (rhoOddCycle_class_eq_weightCycle E w φ s hlim F hF
    (Or.inr (mem_range_self _)) hyF h1 h2 h3)

end Bost.Asymptotic
