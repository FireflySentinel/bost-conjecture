import Bost.An.Ops.InteriorProduct

/-! # Cartan's formula for a finite diagonal direction -/
noncomputable section
namespace Bost.An.Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {f : (ℤ → ℝ) → Gr A}

theorem gpd_interior (hf : GCD 1 f) (S : Finset ℤ) (i : ℤ) (v : ℤ → ℝ) :
    gpd i (fun w => interior S (f w)) v = interior S (gpd i f v) := by
  ext I
  simp only [interior_apply,gpd_apply,sum_apply]
  have hs (j : ℤ) (_ : j ∈ S) : CD 1 (fun x => ins j (f x) I) := by
    simp only [ins_apply]
    by_cases hj : j ∈ I
    · simp only [hj,ite_true]; exact CD.const _
    simp only [hj,ite_false]
    exact (hf _).zsmul _
  rw [pd_sum hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ins_apply,gpd_apply]
  by_cases hj : j ∈ I
  · simp [hj,pd_const]
  simp only [hj,ite_false,pd_zsmul _ (hf _)]

theorem cartan (hf : GCD 1 f) (S : Finset ℤ) (v : ℤ → ℝ) :
    interior S (d f v) + d (fun w => interior S (f w)) v = ∑ i ∈ S, gpd i f v := by
  ext I
  let J := I ∪ S
  have he : interior S (d f v) I = interior S (∑ j ∈ J, dv j * gpd j f v) I := by
    simp only [interior_apply,sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ins_apply,ins_apply,d_eq_sum f v (show insert i I ⊆ J by
      exact Finset.insert_subset (Finset.mem_union_right _ hi) Finset.subset_union_left)]
  rw [add_apply,he,d_eq_sum _ v (show I ⊆ J from Finset.subset_union_left),← add_apply]
  simp only [map_sum,interior_mul,interior_dv,bar_dv,neg_mul,gpd_interior hf,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_add_cancel_right,ite_mul,one_mul,zero_mul]
  rw [← Finset.sum_filter,show J.filter (· ∈ S) = S by ext; simp [J]]

end Bost.An.Gr
