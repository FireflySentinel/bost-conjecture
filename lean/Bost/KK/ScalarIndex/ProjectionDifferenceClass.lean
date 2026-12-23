module

public import Bost.KK.ScalarIndex.BaseProjectionPath
public import Bost.KK.ScalarIndex.NormalizedClasses
public import Bost.CoefficientAssembly.PairBott
public import Bost.Analytic.NonUnitalComparison

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Bost.TopK Bost.Spec WithLp
open scoped Classical unitInterval

namespace Bost.KK.ScalarIndex

open Analytic Statement

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (B : Type u) [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace ℂ B]
  [StarModule ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [CompleteSpace B]
  [Fact (IsCStar ℂ B)] [SeparableSpace B]
  {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "U" => BanachUnitization ℂ B
local notation "q₀" => scalarQuotient ℂ («I» := B)
local notation "a₊" => (unitizationAlgEquiv ℂ : U ≃ₐ[ℂ] Unitization ℂ B)

variable (p q : Idempotent (BanachUnitization ℂ B) ι) (h : onMatrix (scalarQuotient ℂ («I» := B)) p.val=onMatrix (scalarQuotient ℂ («I» := B)) q.val)

omit [StarRing B] [CStarRing B] [StarModule ℂ B] [CompleteSpace B] [Fact (IsCStar ℂ B)] [SeparableSpace B] in
include h in
theorem pairDifference_normalized : onProj q₀ (pairDifference p q)=reference ℂ ι := by
  apply Subtype.ext
  change onMatrix q₀ (difference p.val q.val)=base ι ℂ
  have hq : onMatrix q₀ q.val * onMatrix q₀ q.val = onMatrix q₀ q.val := by
    rw [← map_mul,q.property]
  rw [onDifference,h,difference_self hq]

omit [DecidableEq ι] in
private theorem scalarPullback_projectionClass (a b : Matrix ι ι (Unitization ℂ B)) (ha : a*a=a) (hb : b*b=b)
    (he : ∀ i j,(a i j).fst=(b i j).fst) :
    scalarPullbackClasses (G := G) B (projectionClass B ι G a b ha hb he) = relativeProjectionKK (G := G) B ι a b ha hb he := rfl

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] in
attribute [local instance] scalarClassesAddCommGroup in
private theorem projectionClass_pairDifference :
    projectionClass B (ι⊕ι) G (rawProjection B (pairDifference p q)) (rawProjection B (reference U ι))
        (rawProjection_idem B (pairDifference p q)) (rawProjection_idem B (reference U ι))
        (rawProjection_same B (pairDifference p q) (reference U ι) ((pairDifference_normalized B p q h).trans (onProj_ref q₀).symm)) =
      projectionClass B ι G (p.val.map a₊) (q.val.map a₊)
        (Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) p.property))
        (Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) q.property))
        (fun i j => congrArg (fun m : Matrix ι ι ℂ => m i j) h) := by
  let P (t : I) := rotateAgainst (𝕜 := ℂ) t p q
  let Q (t : I) := rotateAgainst (𝕜 := ℂ) t q q
  let M := fun t => rawProjection B (P t)
  let N := fun t => rawProjection B (Q t)
  have hP : Continuous P := continuous_rotateAgainst continuous_id continuous_const continuous_const
  have hQ : Continuous Q := continuous_rotateAgainst continuous_id continuous_const continuous_const
  have hs (t : I) : onProj q₀ (P t)=onProj q₀ (Q t) := by
    apply Subtype.ext
    change onMatrix q₀ (turn _ * Matrix.fromBlocks p.val 0 0 (1-q.val) * turn _) =
      onMatrix q₀ (turn _ * Matrix.fromBlocks q.val 0 0 (1-q.val) * turn _)
    simp only [map_mul,onBlocks,h]
  have hm (t : I) : M t*M t=M t := rawProjection_idem B (P t)
  have hn (t : I) : N t*N t=N t := rawProjection_idem B (Q t)
  have he (t : I) : ∀ i j,(M t i j).fst=(N t i j).fst := rawProjection_same B (P t) (Q t) (hs t)
  have hf : Continuous (fun t => matrixProjection B (ι⊕ι) (M t)) := by
    apply continuous_matrixProjection B (ι⊕ι) M hm
    · intro i j
      exact (unitizationCoordinates (𝕜 := ℂ) B).continuous.fst.comp (hP.subtype_val.matrix_elem i j)
    · intro i j
      exact (unitizationCoordinates (𝕜 := ℂ) B).continuous.snd.comp (hP.subtype_val.matrix_elem i j)
  have hg : Continuous (fun t => matrixProjection B (ι⊕ι) (N t)) := by
    apply continuous_matrixProjection B (ι⊕ι) N hn
    · intro i j
      exact (unitizationCoordinates (𝕜 := ℂ) B).continuous.fst.comp (hQ.subtype_val.matrix_elem i j)
    · intro i j
      exact (unitizationCoordinates (𝕜 := ℂ) B).continuous.snd.comp (hQ.subtype_val.matrix_elem i j)
  have hp₁ : M 1=rawProjection B (pairDifference p q) := congrArg (rawProjection B) (rotateAgainst_one p q)
  have hq₁ : N 1=rawProjection B (reference U ι) := congrArg (rawProjection B)
    ((rotateAgainst_one (𝕜 := ℂ) q q).trans (Subtype.ext (difference_self q.property)))
  let A := p.val.map a₊
  let D := q.val.map a₊
  let E := (1-q.val).map a₊
  have ha : A*A=A := Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) p.property)
  have hd : D*D=D := Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) q.property)
  have hc : E*E=E := Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) (comp_idem q.property))
  have he' : ∀ i j,(A i j).fst=(D i j).fst := fun i j => congrArg (fun m : Matrix ι ι ℂ => m i j) h
  have hp₀ : M 0=matrixBlock B ι ι A E := by
    change (P 0).val.map a₊=(Matrix.fromBlocks A 0 0 E)
    rw [rotateAgainst_zero]
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  have hq₀ : N 0=matrixBlock B ι ι D E := by
    change (Q 0).val.map a₊=(Matrix.fromBlocks D 0 0 E)
    rw [rotateAgainst_zero]
    apply Matrix.ext
    rintro (i|i) (j|j) <;> rfl
  have na := pairDifference_normalized B p q h
  have H₁ := projectionClass_congr (G := G) B (M 1) (N 1) _ _ (hm 1) (hn 1)
    (rawProjection_idem B (pairDifference p q)) (rawProjection_idem B (reference U ι)) (he 1)
    (rawProjection_same B (pairDifference p q) (reference U ι) (na.trans (onProj_ref q₀).symm)) hp₁ hq₁
  have H₀ := projectionClass_congr (G := G) B (M 0) (N 0) _ _ (hm 0) (hn 0)
    (matrixBlock_idem B ι ι A E ha hc) (matrixBlock_idem B ι ι D E hd hc) (he 0)
    (scalarBlock_same B ι ι A D E E he' (fun _ _ => rfl)) hp₀ hq₀
  rw [projectionClass_block B ι ι G A D E E ha hd hc hc he' (fun _ _ => rfl),projectionClass_self B ι G E hc,add_zero] at H₀
  exact H₁.symm.trans ((projectionClass_path B (ι⊕ι) G M N hm hn he hf hg).symm.trans H₀)

theorem normalizedProjectionKK_difference :
    normalizedProjectionKK (G := G) B (pairDifference p q) (pairDifference_normalized B p q h) =
      relativeProjectionKK B ι (p.val.map a₊) (q.val.map a₊)
        (Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) p.property))
        (Matrix.map_mul.symm.trans (congrArg (fun m => m.map a₊) q.property))
        (fun i j => congrArg (fun m : Matrix ι ι ℂ => m i j) h) := by
  unfold normalizedProjectionKK
  refine (scalarPullback_projectionClass B _ _ _ _ _).symm.trans (Eq.trans ?_ (scalarPullback_projectionClass B _ _ _ _ _))
  exact congrArg _ (projectionClass_pairDifference B p q h)

end Bost.KK.ScalarIndex
