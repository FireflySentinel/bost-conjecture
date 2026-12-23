module

public import Bost.Amenable.HigsonKasparovDeformationFourier
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public noncomputable section

open Set Metric Topology
open scoped BoundedContinuousFunction

namespace Bost.Amenable.HigsonKasparov.Deformation

universe u v
variable {E : Type u} [NormedAddCommGroup E] {I : Type v} [Fintype I]
  (f : I → E →ᵇ ℂ)

structure PositionPartition (r : ℝ) where
  index : Type v
  [finiteIndex : Fintype index]
  sample : index → E
  weight : index → E →ᵇ ℂ
  uniformWeight : ∀ j, UniformContinuous (weight j)
  weight_selfAdjoint : ∀ j, star (weight j)=weight j
  weight_norm_le : ∀ j, ‖weight j‖ ≤ 1
  sum_square : ∀ x, ∑ j, weight j x * weight j x = 1
  support_close : ∀ j i x, weight j x ≠ 0 → ‖f i x-f i (sample j)‖ ≤ r

attribute [instance] PositionPartition.finiteIndex

def positionVector (x : E) : I → ℂ := fun i => f i x

theorem norm_positionVector_le (x : E) : ‖positionVector f x‖ ≤ ∑ i, ‖f i‖ := by
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
  intro i
  exact ((f i).norm_coe_le_norm x).trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem isCompact_positionClosure : IsCompact (closure (range (positionVector f))) := by
  apply Metric.isCompact_of_isClosed_isBounded isClosed_closure
  apply Bornology.IsBounded.closure
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨∑ i, ‖f i‖,?_⟩
  rintro _ ⟨x,rfl⟩
  exact norm_positionVector_le f x

variable {f}

def positionPartition (hf : ∀ i, UniformContinuous (f i)) (r : ℝ) (hr : 0 < r) :
    PositionPartition f r := by
  classical
  let S := range (positionVector f)
  let K := closure S
  have hK : IsCompact K := isCompact_positionClosure f
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have ht0 := hK.elim_finite_subcover (fun c : S => ball (c:I→ℂ) (r/2))
    (fun _ => isOpen_ball) (fun x hx => by
      obtain ⟨c,hc,h⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos hr)
      exact mem_iUnion.mpr ⟨⟨c,hc⟩, h⟩)
  let t := ht0.choose
  have ht := ht0.choose_spec
  let J := {c : S // c ∈ t}
  let c (j : J) : I→ℂ := j.val.val
  let sample (j : J) : E := Classical.choose j.val.property
  have hsample (j : J) : positionVector f (sample j)=c j := Classical.choose_spec j.val.property
  let w (j : J) (x : K) : ℝ := max 0 (r-dist x.val (c j))
  have hw (j : J) : Continuous (w j) := continuous_const.max (continuous_const.sub (continuous_subtype_val.dist continuous_const))
  have hwn (j : J) (x : K) : 0 ≤ w j x := le_max_left _ _
  let d (x : K) : ℝ := Real.sqrt (∑ j, (w j x)^2)
  have hd : Continuous d := (continuous_finsetSum _ fun j _ => (hw j).pow 2).sqrt
  have hdpos (x : K) : 0 < d x := by
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (ht x.property)
    let j : J := ⟨i,hi⟩
    have h : dist x.val (c j) < r/2 := hix
    have hwpos : 0 < w j x := (sub_pos.mpr (h.trans (half_lt_self hr))).trans_le (le_max_right _ _)
    apply Real.sqrt_pos.mpr
    exact (sq_pos_of_pos hwpos).trans_le (Finset.single_le_sum (f:=fun i : J => (w i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have hwle (j : J) (x : K) : w j x ≤ d x := by
    apply (Real.le_sqrt (hwn j x) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr
    exact Finset.single_le_sum (f:=fun i : J => (w i x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  let p (j : J) (x : K) : ℝ := w j x/d x
  have hp (j : J) : Continuous (p j) := (hw j).div hd (fun x => (hdpos x).ne')
  have hpn (j : J) (x : K) : 0 ≤ p j x := div_nonneg (hwn j x) (hdpos x).le
  have hple (j : J) (x : K) : p j x ≤ 1 := (div_le_one (hdpos x)).mpr (hwle j x)
  have hsum (x : K) : ∑ j, (p j x)^2=1 := by
    simp only [p,div_pow,← Finset.sum_div]
    have h : (d x)^2=∑ j,(w j x)^2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [← h,div_self (pow_ne_zero _ (hdpos x).ne')]
  let F (x : E) : K := ⟨positionVector f x,subset_closure (mem_range_self x)⟩
  have hF : UniformContinuous F := (uniformContinuous_pi.mpr hf).subtype_mk _
  let P (j : J) : E →ᵇ ℂ := boundedOf (fun x => ((p j (F x)):ℂ))
    (Complex.continuous_ofReal.comp ((hp j).comp hF.continuous)) 1
    (fun x => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpn j _)]; exact hple j _)
  refine { index := J
           finiteIndex := inferInstance
           sample := sample
           weight := P
           uniformWeight := ?_
           weight_selfAdjoint := ?_
           weight_norm_le := ?_
           sum_square := ?_
           support_close := ?_ }
  · intro j
    exact (Complex.isometry_ofReal.uniformContinuous.comp (CompactSpace.uniformContinuous_of_continuous (hp j))).comp hF
  · intro j
    apply BoundedContinuousFunction.ext
    intro x
    exact Complex.conj_ofReal _
  · intro j
    apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
    intro x
    change ‖((p j (F x)):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hpn j _)]
    exact hple j _
  · intro x
    change ∑ j, ((p j (F x)):ℂ)*((p j (F x)):ℂ)=1
    calc
      _ = ((∑ j, (p j (F x))^2 : ℝ):ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_two,Complex.ofReal_mul]
      _ = 1 := by rw [hsum,Complex.ofReal_one]
  · intro j i x hx
    have hpne : p j (F x) ≠ 0 := fun hpz => hx (by change ((p j (F x)):ℂ)=0; rw [hpz,Complex.ofReal_zero])
    have hwpos : 0 < w j (F x) := lt_of_le_of_ne (hwn j _) (fun h => hpne (by
      change w j (F x)/d (F x)=0
      rw [← h,zero_div]))
    have hdist : dist (positionVector f x) (c j) < r := by
      change 0 < max 0 (r-dist (positionVector f x) (c j)) at hwpos
      exact sub_pos.mp ((lt_max_iff.mp hwpos).resolve_left (lt_irrefl _))
    rw [← hsample j] at hdist
    rw [dist_eq_norm] at hdist
    exact (norm_le_pi_norm (positionVector f x-positionVector f (sample j)) i).trans hdist.le

end Bost.Amenable.HigsonKasparov.Deformation
