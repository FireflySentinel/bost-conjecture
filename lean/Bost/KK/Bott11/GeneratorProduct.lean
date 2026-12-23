module

public import Bost.KK.Bott11.GeneratorSymbolCells

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set Filter Complex ContinuousLinearMap
open scoped ZeroAtInfty BoundedContinuousFunction Topology

namespace Bost.KK.Bott11

open Analytic Statement Complexify Existence MeyerNest ScalarIndex Criterion.Universal
open Bost.Asymptotic Bost.KK.Group Bost.KK.Suspension Bost.Amenable.HigsonKasparov.OddSuspension

universe u v

set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

attribute [local instance 1800] GAlgebra.normedSpace GAlgebra.starModule GAlgebra.scalarTower
  GAlgebra.smulCommClass

theorem comp_right_mem_of_rankOne {C : Type*} [NonUnitalNormedRing C] [NormedSpace ℂ C]
    [StarRing C] [CStarRing C] (M N : HilbertModule ℂ C) (S : M.V →L[ℂ] N.V)
    (hS : ∀ (b : C) (η : M.V), S (M.right b η) = N.right b (S η)) (e f : C → M.V)
    (h : ∀ p q : C, M.right (p * star q) =
      M.mixedRankOne M (e p) (e q) + M.mixedRankOne M (f p) (f q))
    (hd : ∀ g : C, g ∈ closure (Submodule.span ℂ
      (Set.range fun p : C × C => p.1 * star p.2) : Set C)) (g : C) :
    S.comp (M.right g) ∈ M.mixedCompactOperators N := by
  let K := M.mixedCompactOperators N
  let L : C →L[ℂ] (M.V →L[ℂ] N.V) := (compL ℂ M.V M.V N.V S).comp M.right
  have hone (a b : M.V) : S.comp (M.mixedRankOne M a b) ∈ K := by
    have e1 : S.comp (M.mixedRankOne M a b) = M.mixedRankOne N (S a) b :=
      ContinuousLinearMap.ext fun η => hS _ a
    rw [e1]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(S a, b), rfl⟩)
  have hle : Submodule.span ℂ (Set.range fun p : C × C => p.1 * star p.2) ≤
      K.comap L.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    change S.comp (M.right (p * star q)) ∈ K
    rw [h, comp_add]
    exact add_mem (hone _ _) (hone _ _)
  exact closure_minimal (show _ ⊆ L ⁻¹' (K : Set (M.V →L[ℂ] N.V)) from fun x hx => hle hx)
    ((Submodule.isClosed_topologicalClosure _).preimage L.continuous) (hd g)

variable (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

local instance generatorTripleFact : Fact (IsCStar ℂ (plane2.{u} G).alg.carrier) :=
  ⟨(plane2.{u} G).admissible.2.1⟩

local instance generatorTripleFact' : Fact (IsCStar ℂ (plane2.{u} G).susp.susp.alg.carrier) :=
  ⟨(plane2.{u} G).susp.susp.admissible.2.1⟩

local instance generatorTripleAlgebra :
    CStarAlgebra (unitModule.{u} G).module.hilbert.adjointable :=
  HilbertModule.complexAdjointable (unitModule.{u} G).module.hilbert

def tripleCycle : (plane2.{u} G).Cycle (plane2.{u} G).susp.susp :=
  suspCycle (plane2.{u} G).susp.admissible.2.1 1
    (show (cplxUnit.{u} G).susp.Cycle (plane2.{u} G).susp from
      suspCycle (plane2.{u} G).admissible.2.1 1 (fredholmCycle.{u} G squareDouble))

abbrev TripleSpace : Type u := (tripleCycle.{u} G).E.hilbert.V

abbrev SymbolSpace : Type u := (outerModule.{u} G).module.hilbert.V

abbrev BigB : Type u := (plane2.{u} G).susp.susp.alg.carrier

def tripleSection (η : TripleSpace.{u} G) :
    C₀(openCube 1, (innerModule.{u} G).module.hilbert.V) := η

def tripleCell (η : TripleSpace.{u} G) (t x : openCube 1) (j : Fin 2) : PlaneB.{u} G :=
  pairAt G (tripleSection G η t) x j

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tripleCell_representation (e : PlaneB.{u} G) (η : TripleSpace.{u} G) (t x : openCube 1)
    (j : Fin 2) :
    tripleCell G ((tripleCycle.{u} G).representation e η) t x j =
      (squareValue G e (t, x) : ℂ) • tripleCell G η t x j := by
  fin_cases j <;> rfl

def tripleRep : PlaneB.{u} G →L[ℂ] (TripleSpace.{u} G →L[ℂ] TripleSpace.{u} G) :=
  LinearMap.mkContinuous
    { toFun := fun e => (tripleCycle.{u} G).representation e
      map_add' := map_add (tripleCycle.{u} G).representation
      map_smul' := map_smul (tripleCycle.{u} G).representation } 1
    (fun e => by rw [one_mul]; exact (tripleCycle.{u} G).representation_bound e)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tripleRep_apply (e : PlaneB.{u} G) (η : TripleSpace.{u} G) :
    tripleRep G e η = (tripleCycle.{u} G).representation e η := rfl

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tripleRep_essential (η : TripleSpace.{u} G) :
    η ∈ closure (range fun p : PlaneB.{u} G × TripleSpace.{u} G =>
      (tripleCycle.{u} G).representation p.1 p.2) := by
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let F := BottCube.uncurryC0 (show C₀(openCube 1, C₀(openCube 1,
    (sumModule (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).V)) from η)
  have hg : Tendsto (fun p => ‖F p‖) (cocompact Square) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp F.zero_at_infty'
  have hδ : 0 < ε / 2 := half_pos hε
  have hden (p : Square) : 0 < ‖F p‖ + ε / 2 := add_pos_of_nonneg_of_pos (norm_nonneg _) hδ
  have hc : Continuous fun p => ((‖F p‖ / (‖F p‖ + ε / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((F.continuous.norm).div
      ((F.continuous.norm).add continuous_const) fun p => (hden p).ne')
  have hz : Tendsto (fun p => ((‖F p‖ / (‖F p‖ + ε / 2) : ℝ) : ℂ)) (cocompact Square) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => ‖F p‖ / (ε / 2)) (fun p => ?_) ?_
    · rw [norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hden p).le)]
      exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (le_add_of_nonneg_left (norm_nonneg _))
    · have h := hg.div_const (ε / 2)
      rwa [zero_div] at h
  let w : C₀(Square, ℂ) := ⟨⟨_, hc⟩, hz⟩
  refine ⟨_, ⟨(ofSquare G w, η), rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun t => ?_
  refine (BoundedContinuousFunction.norm_le hδ.le).mpr fun x => ?_
  change ‖((‖F (t, x)‖ / (‖F (t, x)‖ + ε / 2) : ℝ) : ℂ) • F (t, x) - F (t, x)‖ ≤ ε / 2
  have e : ((‖F (t, x)‖ / (‖F (t, x)‖ + ε / 2) : ℝ) : ℂ) • F (t, x) - F (t, x) =
      ((‖F (t, x)‖ / (‖F (t, x)‖ + ε / 2) - 1 : ℝ) : ℂ) • F (t, x) := by
    rw [ofReal_sub, ofReal_one, sub_smul, one_smul]
  have e' : ‖F (t, x)‖ / (‖F (t, x)‖ + ε / 2) - 1 = -(ε / 2 / (‖F (t, x)‖ + ε / 2)) := by
    have h := (hden (t, x)).ne'
    field_simp
    ring
  rw [e, norm_smul, norm_real, e', norm_neg,
    Real.norm_of_nonneg (div_nonneg hδ.le (hden (t, x)).le), div_mul_eq_mul_div,
    div_le_iff₀ (hden (t, x))]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hδ.le) hδ.le

def tripleVector (j : Fin 2) (p : BigB.{u} G) : TripleSpace.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ) (constField (Y := openCube 1) (𝕜 := ℂ)
    (![sumInl (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert,
      sumInr (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert] j))
    (show C₀(openCube 1, C₀(openCube 1, PlaneB.{u} G)) from p)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem tripleRankOne (p q : BigB.{u} G) :
    (tripleCycle.{u} G).E.hilbert.right (p * star q) =
      (tripleCycle.{u} G).E.hilbert.mixedRankOne (tripleCycle.{u} G).E.hilbert
          (tripleVector G 0 p) (tripleVector G 0 q) +
        (tripleCycle.{u} G).E.hilbert.mixedRankOne (tripleCycle.{u} G).E.hilbert
          (tripleVector G 1 p) (tripleVector G 1 q) := by
  refine ContinuousLinearMap.ext fun η => ?_
  refine ZeroAtInftyContinuousMap.ext fun t => ZeroAtInftyContinuousMap.ext fun x => ?_
  let P : PlaneB.{u} G := (show C₀(openCube 1, C₀(openCube 1, PlaneB.{u} G)) from p) t x
  let Q : PlaneB.{u} G := (show C₀(openCube 1, C₀(openCube 1, PlaneB.{u} G)) from q) t x
  let a : PlaneB.{u} G := tripleCell G η t x 0
  let b : PlaneB.{u} G := tripleCell G η t x 1
  have h (c : PlaneB.{u} G) : c * (P * star Q) = P * (star Q * c) := by
    refine squareValue_ext G fun z => ?_
    simp only [squareValue_mul]
    ring
  have h₀ (c d : PlaneB.{u} G) : c * (P * star Q) =
      P * (star Q * c + star (0 : PlaneB.{u} G) * d) +
        0 * (star (0 : PlaneB.{u} G) * c + star Q * d) := by
    simp only [star_zero, zero_mul, add_zero, zero_add]
    exact h c
  have h₁ (c d : PlaneB.{u} G) : d * (P * star Q) =
      0 * (star Q * c + star (0 : PlaneB.{u} G) * d) +
        P * (star (0 : PlaneB.{u} G) * c + star Q * d) := by
    simp only [star_zero, zero_mul, add_zero, zero_add]
    exact h d
  refine SumSpace.ext ?_ ?_
  · exact h₀ a b
  · exact h₁ a b

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem comp_right_mem (S : TripleSpace.{u} G →L[ℂ] SymbolSpace.{u} G)
    (hS : ∀ (b : BigB.{u} G) (η : TripleSpace.{u} G),
      S ((tripleCycle.{u} G).E.hilbert.right b η) =
        (outerModule.{u} G).module.hilbert.right b (S η)) (g : BigB.{u} G) :
    S.comp ((tripleCycle.{u} G).E.hilbert.right g) ∈
      (tripleCycle.{u} G).E.hilbert.mixedCompactOperators
        (outerModule.{u} G).module.hilbert :=
  comp_right_mem_of_rankOne (tripleCycle.{u} G).E.hilbert (outerModule.{u} G).module.hilbert S hS
    (tripleVector G 0) (tripleVector G 1) (tripleRankOne G)
    (RealCStar.mem_closure_span_mul_star_rclike (plane2.{u} G).susp.susp.admissible.2.1) g

def splitZero : (innerModule.{u} G).module.hilbert.V →L[ℂ]
    (sumModule (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V :=
  (sumInl _ _).comp (constField (Y := openCube 1) (𝕜 := ℂ)
      ((sumInl (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
        (sumFst _ _))) +
    (sumInr _ _).comp (constField (Y := openCube 1) (𝕜 := ℂ)
      ((sumInr (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
        (sumSnd _ _)))

def splitOne : (innerModule.{u} G).module.hilbert.V →L[ℂ]
    (sumModule (innerModule.{u} G).module.hilbert (innerModule.{u} G).module.hilbert).V :=
  (sumInl _ _).comp (constField (Y := openCube 1) (𝕜 := ℂ)
      (-(sumInr (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
        (sumSnd _ _))) +
    (sumInr _ _).comp (constField (Y := openCube 1) (𝕜 := ℂ)
      ((sumInl (unitModule.{u} G).module.hilbert (unitModule.{u} G).module.hilbert).comp
        (sumFst _ _)))

def mapZero : TripleSpace.{u} G →L[ℂ] SymbolSpace.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ) (splitZero G)

def mapOne : TripleSpace.{u} G →L[ℂ] SymbolSpace.{u} G :=
  constField (Y := openCube 1) (𝕜 := ℂ) (splitOne G)

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem symbolCell_mapZero (η : TripleSpace.{u} G) (t x : openCube 1) (i k : Fin 2) :
    symbolCell G (mapZero G η) t x i k =
      ![![tripleCell G η t x 0, 0], ![0, tripleCell G η t x 1]] i k := by
  fin_cases i <;> fin_cases k
  · exact add_zero (M := PlaneB.{u} G) _
  · exact add_zero (M := PlaneB.{u} G) _
  · exact zero_add (M := PlaneB.{u} G) _
  · exact zero_add (M := PlaneB.{u} G) _

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
theorem symbolCell_mapOne (η : TripleSpace.{u} G) (t x : openCube 1) (i k : Fin 2) :
    symbolCell G (mapOne G η) t x i k =
      ![![0, -tripleCell G η t x 1], ![tripleCell G η t x 0, 0]] i k := by
  fin_cases i <;> fin_cases k
  · exact show -(0 : PlaneB.{u} G) + 0 = 0 by rw [neg_zero, add_zero]
  · exact add_zero (M := PlaneB.{u} G) _
  · exact zero_add (M := PlaneB.{u} G) _
  · exact zero_add (M := PlaneB.{u} G) _

end Bost.KK.Bott11
