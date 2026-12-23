module

public import Bost.LocallyCompact.HaarPathMatrixLocalization
public import Bost.IdemFix
public import Mathlib.Topology.PartitionOfUnity

@[expose] public section

noncomputable section
open scoped unitInterval Matrix.Norms.Operator
open Filter MeasureTheory MeasureTheory.Measure Topology WithLp
open Bost.Analytic

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 : Type} {G A : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
    [CompleteSpace A]
    (α : IsometricAction 𝕜 G A) [α.StronglyContinuous]
    (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]

local notation "Path" => HaarCrossedProduct (sectionAction (J := I) α) μ
local notation "Fiber" => HaarCrossedProduct α μ

variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "P" => Matrix ι ι (BanachUnitization 𝕜 Path)
local notation "F" => Matrix ι ι (BanachUnitization 𝕜 Fiber)
local notation "E" => evaluateUnitizedPathMatrix (ι := ι) α μ

def smallHaarPathDefect (a : P) : Prop :=
  ∀ t : I, 4 * ‖(E) t a - (E) t a * (E) t a‖ < 1

theorem open_smallDefect {D : Type*} [NormedRing D] :
    IsOpen {a : D | 4*‖a-a*a‖ < 1} :=
  isOpen_lt (continuous_const.mul (continuous_id.sub (continuous_id.mul continuous_id)).norm)
    continuous_const

theorem exists_smallDefect_localization (a : P) (h : smallHaarPathDefect α μ a) (t : I) :
    ∃ (U : Set I) (φ : C(I, 𝕜)), IsOpen U ∧ t ∈ U ∧ (∀ s ∈ U, φ s=1) ∧
      4 * ‖localizeUnitizedPathMatrix α μ t φ a -
        localizeUnitizedPathMatrix α μ t φ a * localizeUnitizedPathMatrix α μ t φ a‖ < 1 := by
  let D := constantUnitizedPathMatrix (ι := ι) α μ
  let c := D ((E) t a)
  have hc : 4*‖c-c*c‖ < 1 := by
    change 4*‖D ((E) t a)-D ((E) t a)*D ((E) t a)‖ < 1
    rw [← map_mul,← map_sub,norm_constantUnitizedPathMatrix]
    exact h t
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (open_smallDefect.mem_nhds hc)
  obtain ⟨U,φ,hU,ht,hφ,hclose⟩ := exists_small_localizedUnitizedPathMatrix α μ a t hε
  exact ⟨U,φ,hU,ht,hφ,hball (Metric.mem_ball.mpr ((dist_eq_norm _ _).trans_lt hclose))⟩

def pathScalar : F →ₐ[𝕜] Matrix ι ι 𝕜 :=
  matrixAlgebraMap (scalarQuotient 𝕜 («I» := Fiber)).toAlgHom

theorem continuous_pathScalar : Continuous (pathScalar (ι := ι) α μ) :=
  continuous_matrixAlgebraMap _ (scalarQuotient 𝕜 («I» := Fiber)).continuous

theorem correctedScalar_independent (a : P) (h : smallHaarPathDefect α μ a) (t : I) :
    pathScalar α μ (Bost.idemFix ((E) 0 a))=pathScalar α μ (Bost.idemFix ((E) t a)) := by
  let S := pathScalar (ι := ι) α μ
  change S (Bost.idemFix ((E) 0 a))=S (Bost.idemFix ((E) t a))
  have e₀ : S (Bost.idemFix ((E) 0 a)) = Bost.idemFix (S ((E) 0 a)) :=
    Bost.map_idemFix S.toRingHom.toNonUnitalRingHom (continuous_pathScalar α μ) (h 0)
  have e₁ : S (Bost.idemFix ((E) t a)) = Bost.idemFix (S ((E) t a)) :=
    Bost.map_idemFix S.toRingHom.toNonUnitalRingHom (continuous_pathScalar α μ) (h t)
  rw [e₀, e₁]
  apply congrArg Bost.idemFix
  apply Matrix.ext
  intro i j
  simp only [S,pathScalar,evaluateUnitizedPathMatrix,matrixAlgebraMap_apply]
  change (ofLp (unitizedComparison (evaluatePathAt α μ 0) (a i j))).fst =
    (ofLp (unitizedComparison (evaluatePathAt α μ t) (a i j))).fst
  rw [unitizedComparison_apply, unitizedComparison_apply]

open Set in
theorem exists_localHaarPathCorrection (a : P) (h : smallHaarPathDefect α μ a) :
    ∃ b : P → P, ContinuousAt b a ∧
      ∀ᶠ q in 𝓝 a, smallHaarPathDefect α μ q →
        ∀ t : I, (E) t (b q)=Bost.idemFix ((E) t q) := by
  classical
  choose U φ hU ht hφ hsmall using fun t => exists_smallDefect_localization α μ a h t
  have hcover : (Set.univ : Set I) ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr ⟨t,ht t⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover U hU hcover
  let J := {t : I // t ∈ D}
  have hcover' : (Set.univ : Set I) ⊆ ⋃ j : J, U j := by
    intro t h
    obtain ⟨s,hs,hts⟩ := mem_iUnion₂.mp (hD h)
    exact mem_iUnion.mpr ⟨⟨s,hs⟩,hts⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun j : J => U j) (fun j => hU j) hcover'
  let ψ (j : J) : C(I, 𝕜) :=
    ⟨fun t => (ρ j t : 𝕜),RCLike.continuous_ofReal.comp (ρ j).continuous⟩
  let C (j : J) : P → P := fun q => Bost.idemFix (localizeUnitizedPathMatrix α μ j (φ j) q)
  have hC (j : J) : ContinuousAt (C j) a :=
    (Bost.continuousAt_idemFix (hsmall j)).comp
      (continuous_localizeUnitizedPathMatrix α μ j (φ j)).continuousAt
  let scalarPart (q : P) : Matrix ι ι 𝕜 := pathScalar α μ (Bost.idemFix ((E) 0 q))
  have hscalar : ContinuousAt scalarPart a := (continuous_pathScalar α μ).continuousAt.comp
    ((Bost.continuousAt_idemFix (h 0)).comp (continuous_evaluateUnitizedPathMatrix α μ 0).continuousAt)
  let b (q : P) : P := Matrix.of fun i k =>
    scalarSection 𝕜 (scalarPart q i k) +
      includeIdeal 𝕜 (∑ j : J, cutoffHaarPath α μ (ψ j) (ofLp (C j q i k)).snd)
  refine ⟨b,?_,?_⟩
  · have hInclude : Continuous (includeIdeal 𝕜 («I» := Path)) :=
      AddMonoidHomClass.continuous_of_bound _ 1 (fun x => by simp)
    change ContinuousAt (fun q => (b q : ι → ι → BanachUnitization 𝕜 Path)) a
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    change ContinuousAt (fun q : P => scalarSection 𝕜 (scalarPart q i k) +
      includeIdeal 𝕜 (∑ j : J, cutoffHaarPath α μ (ψ j) (ofLp (C j q i k)).snd)) a
    have hS := (continuous_apply_apply i k).continuousAt.comp hscalar
    refine ((scalarSection 𝕜 («I» := Path)).continuous.continuousAt.comp hS).add
      (hInclude.continuousAt.comp (tendsto_finsetSum Finset.univ fun j _ => ?_))
    exact (cutoffHaarPath α μ (ψ j)).continuous.continuousAt.comp
      ((continuous_unitizedIdealCoordinate (𝕜 := 𝕜) («E» := Path)).continuousAt.comp
        ((continuous_apply_apply i k).continuousAt.comp (hC j)))
  · have hSmall (j : J) : ∀ᶠ q in 𝓝 a,
        4 * ‖localizeUnitizedPathMatrix α μ j (φ j) q -
          localizeUnitizedPathMatrix α μ j (φ j) q * localizeUnitizedPathMatrix α μ j (φ j) q‖ < 1 := by
      have ho := (open_smallDefect (D := P)).preimage (continuous_localizeUnitizedPathMatrix α μ j (φ j))
      exact ho.mem_nhds (hsmall j)
    filter_upwards [eventually_all.mpr hSmall] with q hq hqgood t
    let z : F := Bost.idemFix ((E) t q)
    have hloc (j : J) (hj : ρ j t ≠ 0) : (E) t (C j q)=z := by
      have htj : t ∈ U j := hρ j (subset_tsupport _ (Function.mem_support.mpr hj))
      change (E) t (Bost.idemFix (localizeUnitizedPathMatrix α μ j (φ j) q))=_
      have e : (E) t (Bost.idemFix (localizeUnitizedPathMatrix α μ j (φ j) q)) =
          Bost.idemFix ((E) t (localizeUnitizedPathMatrix α μ j (φ j) q)) :=
        Bost.map_idemFix ((E) t).toRingHom.toNonUnitalRingHom
          (continuous_evaluateUnitizedPathMatrix α μ t) (hq j)
      rw [e, evaluateUnitizedPathMatrix_localize α μ q j t (φ j) (hφ j t htj)]
    have hsum : ∑ j : J, ψ j t = 1 := by
      have he : ∑ j : J, ρ j t = 1 := by
        simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (Set.mem_univ t)
      change (∑ j : J, (ρ j t : 𝕜))=1
      exact (map_sum (algebraMap ℝ 𝕜) (fun j => ρ j t) Finset.univ).symm.trans
        ((congrArg (algebraMap ℝ 𝕜) he).trans (map_one _))
    apply Matrix.ext
    intro i k
    apply ofLp_injective 1
    simp only [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply,b,
      Matrix.of_apply,ofLp_add]
    apply Unitization.ext
    · change scalarPart q i k + 0=(ofLp (z i k)).fst
      rw [add_zero]
      exact congrArg (fun M : Matrix ι ι 𝕜 => M i k)
        (correctedScalar_independent α μ q hqgood t)
    · change evaluatePathAt α μ t (0+∑ j : J,
        cutoffHaarPath α μ (ψ j) (ofLp (C j q i k)).snd)=(ofLp (z i k)).snd
      rw [zero_add,_root_.map_sum]
      have hterm (j : J) :
          evaluatePathAt α μ t (cutoffHaarPath α μ (ψ j) (ofLp (C j q i k)).snd)=
            ψ j t • (ofLp (z i k)).snd := by
        rw [show evaluatePathAt α μ t (cutoffHaarPath α μ (ψ j) (ofLp (C j q i k)).snd) =
          ψ j t • evaluatePathAt α μ t (ofLp (C j q i k)).snd
          from evaluatePath_cutoff α μ _ _ _]
        by_cases hj : ρ j t=0
        · have hψ : ψ j t=0 := by change (ρ j t : 𝕜)=0; rw [hj,RCLike.ofReal_zero]
          simp only [hψ,zero_smul]
        · have he := congrArg (fun w : F => (ofLp (w i k)).snd) (hloc j hj)
          rw [evaluateUnitizedPathMatrix,matrixAlgebraMap_apply,unitizedComparison_apply] at he
          exact congrArg (fun v => ψ j t • v) he
      simp only [hterm,← Finset.sum_smul,hsum,one_smul]

theorem exists_haarPathIdempotentCorrection (a : P) (h : smallHaarPathDefect α μ a) :
    ∃! b : P, ∀ t, (E) t b=Bost.idemFix ((E) t a) := by
  obtain ⟨f,_,hf⟩ := exists_localHaarPathCorrection α μ a h
  refine ⟨f a, (mem_of_mem_nhds hf) h,?_⟩
  intro b hb
  exact evaluateUnitizedPathMatrix_jointlyInjective α μ (fun t =>
    (hb t).trans (((mem_of_mem_nhds hf) h) t).symm)

def haarPathIdempotentCorrection (a : {a : P // smallHaarPathDefect α μ a}) : P :=
  Classical.choose (exists_haarPathIdempotentCorrection α μ a.val a.property)

@[simp] theorem evaluate_haarPathIdempotentCorrection
    (a : {a : P // smallHaarPathDefect α μ a}) (t : I) :
    (E) t (haarPathIdempotentCorrection α μ a)=Bost.idemFix ((E) t a.val) :=
  (Classical.choose_spec (exists_haarPathIdempotentCorrection α μ a.val a.property)).1 t

theorem haarPathIdempotentCorrection_mul_self (a : {a : P // smallHaarPathDefect α μ a}) :
    haarPathIdempotentCorrection α μ a * haarPathIdempotentCorrection α μ a=
      haarPathIdempotentCorrection α μ a := by
  apply evaluateUnitizedPathMatrix_jointlyInjective α μ
  intro t
  rw [map_mul,evaluate_haarPathIdempotentCorrection]
  exact Bost.idemFix_mul_self (a.property t)

theorem continuous_haarPathIdempotentCorrection :
    Continuous (haarPathIdempotentCorrection (ι := ι) α μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨f,hf,h⟩ := exists_localHaarPathCorrection α μ a.val a.property
  have hVal : ContinuousAt (Subtype.val : {a : P // smallHaarPathDefect α μ a} → P) a :=
    continuous_subtype_val.continuousAt
  refine (hf.comp hVal).congr_of_eventuallyEq ?_
  have he := hVal h
  filter_upwards [he] with q hq
  apply evaluateUnitizedPathMatrix_jointlyInjective α μ
  intro t
  exact (evaluate_haarPathIdempotentCorrection α μ q t).trans (hq q.property t).symm

end Bost.LocallyCompact.HaarCrossedProduct
