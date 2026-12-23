module

public import Bost.KK.Descent.Factorization.CycleAlgebraCompressionCore
public import Bost.KK.Descent.Factorization.EvenStandard
public import Bost.Criterion.Universal.MoritaTensor

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c) (s : EvenStandard c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c
local notation "C" => s.cornerData

set_option backward.isDefEq.respectTransparency false

local instance cycleFullMapsFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩

def compactGraphCLM : compact c.E →L[𝕜] A where
  toFun := compactGraph c hc
  map_add' x y := by
    apply Subtype.ext
    exact Prod.ext (show (0 : B) = 0 + 0 from (zero_add 0).symm) rfl
  map_smul' r x := by
    apply Subtype.ext
    exact Prod.ext (show (0 : B) = r • (0 : B) from (smul_zero r).symm) rfl
  cont := compactGraph_continuous c hc

def graphLiftCLM : B →L[𝕜] A where
  toFun := graphLift c hc
  map_add' x y := Subtype.ext (Prod.ext rfl (map_add (liftMatrix c) x y))
  map_smul' r x := Subtype.ext (Prod.ext rfl (map_smul (liftMatrix c) r x))
  cont := graphLift_continuous c hc

theorem rankOne_product (v w : (M).V) (b d : Y.alg.carrier) :
    (C).compactRankOne v (s.create b)*star ((C).compactRankOne w (s.create d))=
      (C).compactRankOne ((M).right (star b*d) v) w := by
  apply Subtype.ext; apply Subtype.ext; apply ContinuousLinearMap.ext; intro x
  change (M).rankOne v (s.create b) ((star ((M).adjointableRankOne w (s.create d))).val x)=_
  rw [show (star ((M).adjointableRankOne w (s.create d))).val=(M).rankOne (s.create d) w from
    ((M).isAdjoint_star _).unique ((M).isAdjoint_rankOne w (s.create d))]
  change (M).rankOne v (s.create b) ((M).rankOne (s.create d) w x) =
    (M).rankOne ((M).right (star b*d) v) w x
  simp only [(M).rankOne_apply,(M).inner_right,s.adjoint,s.annihilate_create,(M).right_mul]

theorem closedSpan_map {U W : Type*} [NormedAddCommGroup U] [NormedSpace 𝕜 U]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (L : U →L[𝕜] W) (W₀ : Submodule 𝕜 W)
    (hW₀ : IsClosed (W₀ : Set W)) {S : Set U} (x : U)
    (hx : x ∈ closure (Submodule.span 𝕜 S : Set U))
    (h : ∀ y ∈ S, L y ∈ W₀) : L x ∈ W₀ :=
  closure_minimal (fun _ hy => (Submodule.span_le.mpr h : Submodule.span 𝕜 S ≤ W₀.comap L.toLinearMap) hy)
    (hW₀.preimage L.continuous) hx

theorem graphUnit_product (i j : Fin 2) (a b : X.alg.carrier) :
    matrixUnit (X:=X) i 0 a * star (matrixUnit j 0 b)=matrixUnit i j (a*star b) := by
  apply Matrix2.entry_ext
  intro m n
  rw [Matrix2.entry_mul,Fin.sum_univ_two,Matrix2.entry_star,Matrix2.entry_star]
  simp only [entry_matrixUnit]
  by_cases hm : m=i <;> by_cases hn : n=j <;> simp [hm,hn]

theorem matrixUnit_norm_le (i j : Fin 2) (a : X.alg.carrier) :
    ‖matrixUnit (X:=X) i j a‖ ≤ ‖a‖ := by
  change ‖(matrixUnit (X:=X) i j a).val.val‖ ≤ ‖a‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let H : HilbertModule 𝕜 X.alg.carrier := selfHilbertModule
  rw [matrixUnit,Matrix2.ofEntries_apply]
  fin_cases i <;> fin_cases j
  · change ‖Group.sumMk H H (a*x.1+0*x.2) (0*x.2+0*x.1)‖ ≤ ‖a‖*‖x‖
    simp only [zero_mul,add_zero,Group.sum_norm_mk_left]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Group.sum_norm_fst_le x) (norm_nonneg _))
  · change ‖Group.sumMk H H (0*x.1+a*x.2) (0*x.2+0*x.1)‖ ≤ ‖a‖*‖x‖
    simp only [zero_mul,zero_add,add_zero,Group.sum_norm_mk_left]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Group.sum_norm_snd_le x) (norm_nonneg _))
  · change ‖Group.sumMk H H (0*x.1+0*x.2) (0*x.2+a*x.1)‖ ≤ ‖a‖*‖x‖
    simp only [zero_mul,zero_add,add_zero,Group.sum_norm_mk_right]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Group.sum_norm_fst_le x) (norm_nonneg _))
  · change ‖Group.sumMk H H (0*x.1+0*x.2) (a*x.2+0*x.1)‖ ≤ ‖a‖*‖x‖
    simp only [zero_mul,add_zero,Group.sum_norm_mk_right]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Group.sum_norm_snd_le x) (norm_nonneg _))

def matrixUnitCLM (i j : Fin 2) : X.alg.carrier →L[𝕜] B := by
  let L : X.alg.carrier →ₗ[𝕜] B :=
    { toFun := matrixUnit i j
      map_add' a b := by
        apply Matrix2.entry_ext
        intro m n
        change Matrix2.entry X (matrixUnit i j (a+b)) m n =
          Matrix2.entry X (matrixUnit i j a + matrixUnit i j b) m n
        rw [Matrix2.entry_add]
        simp only [entry_matrixUnit]
        by_cases h : m=i ∧ n=j <;> simp [h]
      map_smul' r a := by
        apply Matrix2.entry_ext
        intro m n
        change Matrix2.entry X (matrixUnit i j (r • a)) m n =
          Matrix2.entry X (r • matrixUnit i j a) m n
        rw [Matrix2.entry_smul]
        simp only [entry_matrixUnit]
        by_cases h : m=i ∧ n=j <;> simp [h] }
  exact L.mkContinuous 1 (fun a => by rw [one_mul]; exact matrixUnit_norm_le i j a)

theorem sum_matrixUnit (T : B) : ∑ i : Fin 2, ∑ j : Fin 2, matrixUnit i j (Matrix2.entry X T i j)=T := by
  apply Matrix2.entry_ext
  intro m n
  simp only [Fin.sum_univ_two]
  repeat rw [Matrix2.entry_add]
  fin_cases m <;> fin_cases n <;> simp [entry_matrixUnit]

end Bost.KK.Factorization
