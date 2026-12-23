module

public import Bost.KTheory.LaurentPolynomialShift

@[expose] public noncomputable section
open scoped Classical Matrix.Norms.Operator unitInterval Topology
open Filter Topology
open Matrix

namespace Bost.KTheory.Toeplitz

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι R

set_option synthInstance.maxSize 1024

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def scalarLoopUnit (t : LoopCircle) (r : ℕ) : Mˣ :=
  Units.map (algebraMap ℂ M).toMonoidHom (Units.mk0 (circleScalar t^r) (pow_ne_zero _ (circleScalar_ne_zero t)))

omit [CompleteSpace R] in
theorem scalarLoopUnit_val (t : LoopCircle) (r : ℕ) : (scalarLoopUnit (R := R) (ι:=ι) t r).val=circleScalar t^r • (1:M) := by
  change algebraMap ℂ M (circleScalar t^r)=_
  rw [Algebra.algebraMap_eq_smul_one]

theorem continuous_scalarLoopUnit (r : ℕ) : Continuous (fun t => scalarLoopUnit (R := R) (ι:=ι) t r) := by
  apply Units.isOpenEmbedding_val.isEmbedding.continuous_iff.mpr
  change Continuous (fun t : LoopCircle => (scalarLoopUnit (R := R) (ι:=ι) t r).val)
  simp only [scalarLoopUnit_val]
  exact (continuous_circleScalar.pow r).smul continuous_const

omit [CompleteSpace R] in
theorem scalarLoopUnit_zero (r : ℕ) : scalarLoopUnit (R := R) (ι:=ι) 0 r=1 := by
  apply Units.ext
  rw [scalarLoopUnit_val,circleScalar_zero,one_pow,one_smul]
  rfl

theorem loop_polynomial_approximation (g : C(X×LoopCircle,Mˣ)) :
    ∃ (r d : ℕ) (a : Fin (d+2) → X → M), (∀ i, Continuous (a i)) ∧
      ∃ H : C(I×(X×LoopCircle),Mˣ),
        (∀ x t, H (0,x,t)=g (x,t)*scalarLoopUnit t r) ∧
        (∀ x t, (H (1,x,t)).val=polynomialEval (fun i=>a i x) (circleScalar t)) ∧
        (∀ x y, (∀ t, g (x,t)=g (y,t)) → (∀ i,a i x=a i y) ∧ ∀ s t,H (s,x,t)=H (s,y,t)) := by
  let f (x : X) : C(LoopCircle,M) := ⟨fun t => (g (x,t)).val,
    Units.continuous_val.comp (g.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry f (Units.continuous_val.comp g.continuous)
  have hi : Continuous (fun w : X×LoopCircle => (g w)⁻¹.val) := Units.continuous_val.comp g.continuous.inv
  obtain ⟨N,hN⟩ := (isCompact_range hi).isBounded.exists_norm_le
  let B := max N 1
  have hB : 1≤B := le_max_right _ _
  let ε := 1/(2*B)
  have hε : 0<ε := by dsimp [ε]; positivity
  obtain ⟨r₀,q,hq,hrq,herr,hrel⟩ := exists_uniform_laurentApprox_pointwise hf hε
  let r := max r₀ 1
  have hr : 1≤r := le_max_right _ _
  have hqr (x : X) : radius (q x) r := radius_mono (hrq x) (le_max_left _ _)
  let d := 2*r-1
  have hd : d+2=2*r+1 := by omega
  let e : Fin (d+2) ≃ Fin (2*r+1) := finCongr hd
  let a (i : Fin (d+2)) (x : X) := coeff (q x) (((e i).val:ℤ)-r)
  have ha (i) : Continuous (a i) := (continuous_coeff _).comp hq
  let F (w : I×(X×LoopCircle)) := (g w.2).val + loopTimeScalar w.1 • (evalLaurent (q w.2.1) w.2.2-(g w.2).val)
  have hcF : Continuous F := (Units.continuous_val.comp (g.continuous.comp continuous_snd)).add
    ((continuous_loopTimeScalar.comp continuous_fst).smul
      ((continuous_eval.comp ((continuous_evalLaurent.comp (hq.comp continuous_snd.fst)).prodMk continuous_snd.snd)).sub
      (Units.continuous_val.comp (g.continuous.comp continuous_snd))))
  have hu (w : I×(X×LoopCircle)) : IsUnit (F w) := by
    let u := g w.2
    let h := loopTimeScalar w.1 • (evalLaurent (q w.2.1) w.2.2-u.val)
    have he : ‖evalLaurent (q w.2.1) w.2.2-u.val‖<ε := herr w.2.1 w.2.2
    have hsn : ‖loopTimeScalar w.1‖≤1 := by simpa [loopTimeScalar,abs_of_nonneg w.1.property.1] using w.1.property.2
    have hhn : ‖h‖<ε := by
      rw [show ‖h‖=‖loopTimeScalar w.1‖*‖evalLaurent (q w.2.1) w.2.2-u.val‖ from norm_smul _ _]
      exact (mul_le_of_le_one_left (norm_nonneg _) hsn).trans_lt he
    have hIn : ‖u⁻¹.val‖≤B := (hN _ ⟨w.2,rfl⟩).trans (le_max_left _ _)
    have hh : ‖-(u⁻¹.val*h)‖<1 := by
      rw [norm_neg]
      calc
        ‖u⁻¹.val*h‖≤‖u⁻¹.val‖*‖h‖ := norm_mul_le _ _
        _≤B*‖h‖ := mul_le_mul_of_nonneg_right hIn (norm_nonneg _)
        _<B*ε := mul_lt_mul_of_pos_left hhn (by linarith)
        _=1/2 := by dsimp [ε]; field_simp
        _<1 := by norm_num
    have hiu : IsUnit (1+u⁻¹.val*h) := by simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hh
    have hEq : F w=u.val*(1+u⁻¹.val*h) := by
      change u.val+h=_
      rw [mul_add,mul_one,← mul_assoc,Units.mul_inv,one_mul]
    rw [hEq]
    exact u.isUnit.mul hiu
  let H : C(I×(X×LoopCircle),Mˣ) := ⟨fun w => unitsFamily F hu w*scalarLoopUnit w.2.2 r,
    (continuous_unitsFamily hcF hu).mul ((continuous_scalarLoopUnit r).comp continuous_snd.snd)⟩
  refine ⟨r,d,a,ha,H,?_,?_,?_⟩
  · intro x t
    change unitsFamily F hu (0,x,t)*_= _
    congr 1
    apply Units.ext
    rw [unitsFamily_val]
    simp [F,loopTimeScalar]
  · intro x t
    change (unitsFamily F hu (1,x,t)).val*(scalarLoopUnit t r).val=_
    rw [unitsFamily_val,scalarLoopUnit_val]
    have hF : F (1,x,t)=evalLaurent (q x) t := by simp [F,loopTimeScalar,add_sub_cancel]
    rw [hF,evalLaurent_shift _ _ (hqr x)]
    unfold polynomialEval
    exact Fintype.sum_equiv e.symm
      (fun i => circleScalar t ^ i.val • coeff (q x) ((i.val:ℤ)-r))
      (fun i => circleScalar t ^ i.val • a i x) (fun i => by simp [a,e,finCongr])
  · intro x y hxy
    have hqxy : q x=q y := hrel x y (ContinuousMap.ext (fun t => congrArg Units.val (hxy t)))
    refine ⟨fun i=>by dsimp [a]; rw [hqxy],?_⟩
    intro s t
    change unitsFamily F hu (s,x,t)*_ = unitsFamily F hu (s,y,t)*_
    congr 1
    apply Units.ext
    rw [unitsFamily_val,unitsFamily_val]
    dsimp [F]
    rw [hxy t,hqxy]

end Bost.KTheory.Toeplitz
