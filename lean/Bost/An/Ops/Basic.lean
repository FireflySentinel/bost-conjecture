module

public import Bost.An.Ops.Horizontal
public import Bost.An.Ops.Kernels

@[expose] public section

noncomputable section
open Filter Function
namespace Bost.An.Gr
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

def translate (v : ℤ → ℝ) (t : ℝ) := fun i => v i + t

def Translation (F : (ℤ → ℝ) → A) := ∀ v t, F (translate v t) = F v

theorem translated_pd {F : (ℤ → ℝ) → A} (h : Translation F)
    (i : ℤ) (v : ℤ → ℝ) (t : ℝ) : pd i F (translate v t) = pd i F v := by
  have he : (fun x => F (update (translate v t) i (x+t))) = fun x => F (update v i x) := by
    funext x
    rw [← h (update v i x) t]
    congr 1
    funext j
    by_cases hj : j = i <;> simp [hj,translate]
  unfold pd
  change deriv _ (v i+t) = _
  rw [← deriv_comp_add_const,he]

structure Basic (F : (ℤ → ℝ) → Gr A) : Prop where
  time : ∀ v t, F (translate v t) = F v
  horizontal : ∀ᶠ S : Finset ℤ in atTop, ∀ v, interior S (F v) = 0

namespace Basic
variable {F G : (ℤ → ℝ) → Gr A}

section
omit [NormedAlgebra ℝ A]
theorem one : Basic (fun _ => (1:Gr A)) := ⟨fun _ _ => rfl,Eventually.of_forall fun _ _ => interior_one _⟩

theorem mul (h : Basic F) (g : Basic G) : Basic (fun v => F v * G v) := by
  refine ⟨fun v t => by rw [h.time,g.time],?_⟩
  filter_upwards [h.horizontal,g.horizontal] with S a b v
  rw [interior_mul,a,b,zero_mul,mul_zero,add_zero]

theorem sub (h : Basic F) (g : Basic G) : Basic (fun v => F v - G v) := by
  refine ⟨fun v t => by rw [h.time,g.time],?_⟩
  filter_upwards [h.horizontal,g.horizontal] with S a b v
  rw [map_sub,a,b,sub_zero]

theorem sum {ι : Type*} {s : Finset ι} {F : ι → (ℤ → ℝ) → Gr A}
    (h : ∀ i ∈ s, Basic (F i)) : Basic (fun v => ∑ i ∈ s, F i v) := by
  refine ⟨fun v t => Finset.sum_congr rfl fun i hi => (h _ hi).time v t,?_⟩
  have hh := (s.eventually_all).mpr fun i hi => (h i hi).horizontal
  filter_upwards [hh] with S hs v
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => hs i hi v

end
theorem d (h : Basic F) (hf : GCD 1 F)
    (hs : ∀ᶠ S : Finset ℤ in atTop, ∀ v t, F (slide S v t) = F v) : Basic (Gr.d F) := by
  constructor
  · intro v t
    ext I
    rw [d_apply,d_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [translated_pd (F:=fun w => F w (I.erase i)) (fun w u => by dsimp only; rw [h.time])]
  filter_upwards [h.horizontal,hs] with S a b v
  exact interior_d hf S a v (b v)

end Basic
end Bost.An.Gr
