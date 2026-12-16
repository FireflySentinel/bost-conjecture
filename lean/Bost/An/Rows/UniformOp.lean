import Bost.An.Rows.Uniform

/-! # Linear operations on smooth families -/
noncomputable section
open scoped ContDiff
open BoundedContinuousFunction MeasureTheory
namespace Bost.An.Rows
variable {ι κ : Type} {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

namespace SmoothFamily
variable {f g : ι → (ℤ → ℝ) → A}

omit [CompleteSpace A] in
theorem mul (h : SmoothFamily f) (k : SmoothFamily g) :
    SmoothFamily fun i v => f i v * g i v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨a,ha,ea⟩ := h.run v hv
  obtain ⟨b,hb,eb⟩ := k.run v hv
  refine ⟨_,ha.mul hb,fun x i => ?_⟩
  change atLabel i (a x) * atLabel i (b x) = _
  rw [ea,eb]

def Plot {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β] (f : (ℤ → ℝ) → β) :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E → ℤ → ℝ), (∀ i, ContDiff ℝ ∞ fun x => v x i) →
    ContDiff ℝ ∞ fun x => f (v x)

omit [CompleteSpace A] in
theorem smul (h : SmoothFamily f) {a : (ℤ → ℝ) → ℝ} (ha : Plot a) :
    SmoothFamily fun i v => a v • f i v := by
  constructor
  intro E _ _ _ v hv
  obtain ⟨b,hb,eb⟩ := h.run v hv
  exact ⟨fun x => a (v x) • b x,(ha v hv).smul hb,fun x i => by rw [map_smul,eb]⟩

omit [CompleteSpace A] in
theorem of_pattern {a : ι → (ℤ → ℝ) → ℝ} (h : Pattern a) (ha : ∀ i, Plot (a i)) :
    SmoothFamily fun i v => algebraMap ℝ A (a i v) := by
  classical
  let U := Set.range a
  let : Fintype U := Set.Finite.fintype h
  let mask : U → ι → A := fun q i => if a i = q.val then 1 else 0
  have hm (q : U) : SmoothFamily fun i _ => mask q i := by
    refine const (C:=‖(1:A)‖) fun i => ?_
    unfold mask
    split <;> simp
  have hp (q : U) : Plot q.val := by obtain ⟨q,⟨i,rfl⟩⟩ := q; exact ha i
  convert SmoothFamily.sum (F := fun q : U => fun i v => q.val v • mask q i)
    Finset.univ (fun q _ => (hm q).smul (hp q)) using 1
  funext i v
  rw [Finset.sum_eq_single (⟨a i,⟨i,rfl⟩⟩ : U)]
  · simp [mask,Algebra.smul_def]
  · intro q _ hq
    have hn : a i ≠ q.val := fun e => hq (Subtype.ext e.symm)
    simp [mask,hn]
  · simp

omit [CompleteSpace A] in
theorem scale (hf : SmoothFamily f) {a : ι → (ℤ → ℝ) → ℝ}
    (h : Pattern a) (ha : ∀ i, Plot (a i)) :
    SmoothFamily fun i v => a i v • f i v := by
  simpa only [Algebra.smul_def] using (of_pattern h ha).mul hf

theorem integrate (h : SmoothFamily f) (j : ℤ) (B : ℝ) :
    SmoothFamily fun i v => ∫ t in v 0..B, f i (Function.update v j t) := by
  constructor
  intro E _ _ _ v hv
  let w := fun z : E × ℝ => Function.update (v z.1) j (v z.1 0 + (B - v z.1 0)*z.2)
  have hw (i : ℤ) : ContDiff ℝ ∞ fun z => w z i := by
    by_cases e : i = j
    · subst i; simp only [w,Function.update_self]
      exact ((hv 0).comp contDiff_fst).add ((contDiff_const.sub
        ((hv 0).comp contDiff_fst)).mul contDiff_snd)
    simp only [w,Function.update_of_ne e]
    exact (hv i).comp contDiff_fst
  obtain ⟨a,ha,ea⟩ := h.run w hw
  have hi := OAI.ScalarConductivity.contDiff_compact_integral (μ:=volume) ha
    (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  refine ⟨fun x => (B-v x 0) • ∫ t in Set.Icc (0:ℝ) 1, a (x,t),((contDiff_const (c:=B)).sub (hv 0)).smul hi,fun x i => ?_⟩
  have ha' : IntegrableOn (fun t => a (x,t)) (Set.Icc (0:ℝ) 1) :=
    (ha.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc
  rw [map_smul,← ContinuousLinearMap.integral_comp_comm (atLabel i) ha',integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp_rw [ea]
  exact intervalIntegral.smul_integral_comp_add_mul (a:=0) (b:=1)
    (fun t => f i (Function.update (v x) j t)) (B-v x 0) (v x 0) |>.trans (by simp)

end SmoothFamily
end Bost.An.Rows
