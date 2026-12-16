import Bost.An.Rows.SmoothState

/-! # Forms supported on a finite set of coordinates -/
noncomputable section
open Function
namespace Bost.An.Ops
open Gr
variable {H : Type} [Group H] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {s : Finset ℤ} {f g : (ℤ → ℝ) → Gr A} {C : Conn H}

structure Based (s : Finset ℤ) (f : (ℤ → ℝ) → Gr A) : Prop where
  eq : ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w
  zero : ∀ v I, ∀ i ∈ I, i ∉ s → f v I = 0

namespace Based

omit [NormedAlgebra ℝ A] in
theorem add (hf : Based s f) (hg : Based s g) : Based s fun v => f v + g v :=
  ⟨fun v w he => by rw [hf.eq v w he,hg.eq v w he],
    fun v I i hi hn => by simp [hf.zero v I i hi hn,hg.zero v I i hi hn]⟩

omit [NormedAlgebra ℝ A] in
theorem sub (hf : Based s f) (hg : Based s g) : Based s fun v => f v - g v :=
  ⟨fun v w he => by rw [hf.eq v w he,hg.eq v w he],
    fun v I i hi hn => by simp [hf.zero v I i hi hn,hg.zero v I i hi hn]⟩

omit [NormedAlgebra ℝ A] in
theorem mul (hf : Based s f) (hg : Based s g) : Based s fun v => f v * g v := by
  refine ⟨fun v w he => by rw [hf.eq v w he,hg.eq v w he],?_⟩
  intro v I i hi hn
  rw [Gr.mul_apply]
  refine Finset.sum_eq_zero fun J _ => ?_
  by_cases h : i ∈ J
  · simp [hf.zero v J i h hn]
  simp [hg.zero v (I \ J) i (Finset.mem_sdiff.mpr ⟨hi,h⟩) hn]

theorem deriv (hf : Based s f) : Based s (d f) := by
  constructor
  · intro v w he
    ext I
    rw [d_apply,d_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h (t : ℝ) : f (update v i t) = f (update w i t) := hf.eq _ _ fun j hj => by
      by_cases e : j = i <;> simp [e,he j hj]
    by_cases hs : i ∈ s
    · simp only [pd,h,he i hs]
    have hc (t : ℝ) : f (update w i t) = f w := hf.eq _ _ fun j hj =>
      update_of_ne (fun h : j = i => hs (h ▸ hj)) _ _
    simp [pd,h,hc]
  · intro v I i hi hn
    rw [d_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    by_cases e : i = j
    · subst j
      have hc (t : ℝ) : f (update v i t) = f v := hf.eq _ _ fun j hj =>
        update_of_ne (fun e : j = i => hn (e ▸ hj)) _ _
      simp [pd,hc]
    simp [pd,hf.zero _ _ i (Finset.mem_erase.mpr ⟨e,hi⟩) hn]

omit [NormedAlgebra ℝ A] in
theorem oneForm {a : (ℤ → ℝ) → ℤ → A}
    (h : ∀ v w, (∀ i ∈ s, v i = w i) → ∀ i, a v i = a w i)
    (hz : ∀ v i, i ∉ s → a v i = 0) : Based s fun v => Gr.oneForm (a v) := by
  refine ⟨fun v w he => congrArg _ (funext (h v w he)),?_⟩
  intro v I i hi hn
  rw [oneForm_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  split
  · rename_i e; subst I
    simp only [Finset.mem_singleton] at hi
    exact hz v j (hi ▸ hn)
  · rfl

theorem form (C : Conn H) {b : ℤ → H} (hb : ∀ i, b i ≠ b (i+1) → i ∈ s)
    {l : ℤ} (hl : l ∈ s) : Based s (C.form b l) := by
  apply oneForm
  · intro v w h i
    have ha (t : ℝ) (j : ℤ) := C.irrel v w b t j fun k hk => h k (hb k hk)
    simp only [Conn.endpoint,h l hl,ha,Conn.theta]
  intro v i hn
  simp [Conn.endpoint,show l ≠ i from fun e => hn (e ▸ hl),
    C.jump v b (v l) i (Classical.byContradiction fun e => hn (hb i e))]


theorem map {a : (ℤ → ℝ) → Gr ℝ} (ha : Based s a) :
    Based s fun v => mapHom (algebraMap ℝ A) (a v) :=
  ⟨fun v w he => by rw [ha.eq v w he],fun v I i hi hn => by simp [ha.zero v I i hi hn]⟩

end Based
end Bost.An.Ops
