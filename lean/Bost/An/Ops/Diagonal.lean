module

public import Bost.An.Ops.Cartan
public import Bost.An.Ops.Transport

@[expose] public section

noncomputable section
open Function Filter
namespace Bost.An.Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def slide (S : Finset ℤ) (v : ℤ → ℝ) (t : ℝ) :=
  updateFinset v S (fun j => v j + t)

theorem slide_mem {S : Finset ℤ} (v : ℤ → ℝ) (t : ℝ) {i : ℤ} (hi : i ∈ S) :
    slide S v t i = v i + t := by simp [slide,updateFinset,hi]

theorem sum_pd {f : (ℤ → ℝ) → A} (hf : CD 1 f) (S : Finset ℤ) (v : ℤ → ℝ) :
    HasDerivAt (fun t => f (slide S v t)) (∑ i ∈ S, pd i f v) 0 := by
  let x (t : ℝ) (j : S) := v j + t
  have hx : HasDerivAt x (fun _ => 1) 0 := by
    refine hasDerivAt_pi.mpr fun j => ?_
    exact (hasDerivAt_id' _).const_add (v j)
  have hbase : updateFinset v S (x 0) = v := by
    simpa [x] using updateFinset_self S v
  have hp := ((hf S v).differentiable one_ne_zero (x 0)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hsum : (fun _ : S => (1 : ℝ)) = ∑ j : S, Pi.single j 1 := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum,map_sum] at hp
  convert hp using 2 <;> try rfl
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := hf.pd_eq_fderiv le_rfl j.2 v (x 0)
  rw [hbase] at h
  exact h

theorem interior_d {f : (ℤ → ℝ) → Gr A} (hf : GCD 1 f) (S : Finset ℤ)
    (hi : ∀ v, interior S (f v) = 0) (v : ℤ → ℝ)
    (ht : ∀ t, f (slide S v t) = f v) : interior S (d f v) = 0 := by
  have h := cartan hf S v
  have hz : d (fun w => interior S (f w)) v = 0 := by
    ext I
    simp [hi,d_apply,pd_const]
  rw [hz,add_zero] at h
  rw [h]
  ext I
  simp only [sum_apply,gpd_apply,zero_apply]
  have he := sum_pd (hf I) S v
  simp only [ht] at he
  exact he.unique (hasDerivAt_const _ _)

end Bost.An.Gr
