module

public import Bost.LocallyCompact.CosetGibbs
public import Bost.LocallyCompact.CosetScoreTable
public import Bost.LocallyCompact.CosetEntropySmooth

@[expose] public section

noncomputable section
open Set
open scoped ContDiff

namespace Bost.LocallyCompact

section ScoreFit

variable {X : Type*} [PseudoMetricSpace X]

def cosetScoreMinimizer (r Λ : ℝ) (F C : Finset X) [Nonempty F] (p : F → ℝ) : Option C → ℝ :=
  entropyMinimizer Λ (scoreTable r F C) p

theorem contDiff_cosetScoreMinimizer (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ)
    (F C : Finset X) [Nonempty F] : ContDiff ℝ ∞ (cosetScoreMinimizer r Λ F C) :=
  contDiff_entropyMinimizer hΛ _

theorem cosetScoreMinimizer_error {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (P : X →₀ ℝ) (hn : ∀ x, 0 ≤ P x) (hP : P.sum (fun _ p => p) = 1)
    (z : X) (F C : Finset X) [Nonempty F]
    (hF : ∀ y ∈ F, dist y z < 4*r) (hC : ∀ x, dist x z < 6*r → x ∈ C) (y : F) :
    |scoreTable r F C (cosetScoreMinimizer r Λ F C (fun j => centreScore r P j.val)) y -
      centreScore r P y.val| ≤
        (Real.log (2*Fintype.card F) + Real.log (Fintype.card (Option C)))/Λ := by
  obtain ⟨Q,hQ,hm,he⟩ := exists_cosetScore_fit hr hΛ P hn hP z F C hF hC
  let p := fun j : F => centreScore r P j.val
  have hq := entropyMinimizer_mem Λ (scoreTable r F C) p
  have hmin := entropyMinimizer_isMinOn Λ (scoreTable r F C) p
  have heq : cosetScoreMinimizer r Λ F C p = Q :=
    (strictConvexOn_entropicObjective hΛ (scoreTable r F C) p).eq_of_isMinOn hmin hm hq hQ
  rw [heq]
  exact he y

end ScoreFit

section Pairing

variable {I J : Type*} [Fintype I] [Fintype J]

def spatialPairKernel (K : I → J → ℝ) : I ⊕ J → I ⊕ J → ℝ
  | .inl i, .inr j => K i j/2
  | .inr j, .inl i => K i j/2
  | .inl _, .inl _ | .inr _, .inr _ => 0

omit [Fintype I] [Fintype J] in
theorem spatialPairKernel_symm (K : I → J → ℝ) (i j : I ⊕ J) :
    spatialPairKernel K i j = spatialPairKernel K j i := by cases i <;> cases j <;> rfl

theorem spatialPairKernel_self (K : I → J → ℝ) (u : I → ℝ) (w : J → ℝ) :
    (∑ i, ∑ j, spatialPairKernel K i j * (Sum.elim u w) i * (Sum.elim u w) j) =
      ∑ i, u i * ∑ j, K i j*w j := by
  simp_rw [Fintype.sum_sum_type, spatialPairKernel, Sum.elim_inl,Sum.elim_inr,
    zero_mul, Finset.sum_const_zero, zero_add, add_zero]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset J)) (t := (Finset.univ : Finset I))]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {S : Type*} [Fintype S]

def finiteMean (ν : S → ℝ) (f : S → ℝ) : ℝ := ∑ s, ν s * f s

private theorem finiteMean_mono (ν : S → ℝ) (hn : ∀ s, 0 ≤ ν s)
    {f g : S → ℝ} (h : ∀ s, f s ≤ g s) : finiteMean ν f ≤ finiteMean ν g :=
  Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hn s)

private theorem finiteMean_sum (ν : S → ℝ) (F : S → I → ℝ) :
    finiteMean ν (fun s => ∑ i, F s i) = ∑ i, finiteMean ν (fun s => F s i) := by
  simp only [finiteMean, Finset.mul_sum]
  exact Finset.sum_comm

private theorem finiteMean_const (ν : S → ℝ) (hν : ∑ s, ν s = 1) (a : ℝ) :
    finiteMean ν (fun _ => a) = a := by rw [finiteMean, ← Finset.sum_mul, hν, one_mul]

theorem spatialPair_variance_ge (ν : S → ℝ) (hn : ∀ s, 0 ≤ ν s) (hν : ∑ s, ν s = 1)
    (U E C : S → I → ℝ) (φ : S → ℝ) (q : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ s i, 0 ≤ U s i) (hUm : ∀ s, ∑ i, U s i ≤ 1)
    (hupper : ∀ s i, C s i ≤ E s i+ε)
    (hlower : ∀ s i, 0 < U s i → E s i-2*ε ≤ C s i)
    (hmoment : ∀ s, φ s-ε ≤ ∑ i, U s i*(E s i-0.80))
    (hq : ∀ i, finiteMean ν (fun s => E s i) ≤ q) :
    finiteMean ν φ-max 0 (q-0.80)-4*ε ≤
      finiteMean ν (fun s => ∑ i, U s i*C s i) -
        ∑ i, finiteMean ν (fun s => U s i)*finiteMean ν (fun s => C s i) := by
  let mass := fun s => ∑ i, U s i
  let lhs := fun s => ∑ i, U s i*C s i
  let Ebar := fun i => finiteMean ν (fun s => E s i)
  let Ubar := fun i => finiteMean ν (fun s => U s i)
  let Cbar := fun i => finiteMean ν (fun s => C s i)
  have hu (i : I) : 0 ≤ Ubar i := Finset.sum_nonneg fun s _ => mul_nonneg (hn s) (hU s i)
  have hmass : (∑ i, Ubar i) = finiteMean ν mass := (finiteMean_sum ν U).symm
  have hm : (∑ i, Ubar i) ≤ 1 := by
    rw [hmass, ← finiteMean_const ν hν 1]
    exact finiteMean_mono ν hn hUm
  have hlow (s : S) : φ s+0.80*mass s-3*ε ≤ lhs s := by
    have hlo (i : I) : U s i*(E s i-2*ε) ≤ U s i*C s i := by
      rcases (hU s i).eq_or_lt with h | h
      · simp [← h]
      · exact mul_le_mul_of_nonneg_left (hlower s i h) h.le
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlo i)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh
    have hh' := hmoment s
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hh'
    have hm' : mass s ≤ 1 := hUm s
    have he : (mass s)*(2*ε) ≤ 2*ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hm') hε]
    change _ ≤ ∑ i, U s i*C s i
    change φ s-ε ≤ (∑ i, U s i*E s i)-(mass s)*0.80 at hh'
    change (∑ i, U s i*E s i)-mass s*(2*ε) ≤ _ at hh
    linarith
  have hL := finiteMean_mono ν hn hlow
  simp only [finiteMean, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm (ν _), ← Finset.mul_sum, ← Finset.sum_mul, hν, one_mul] at hL
  have hC (i : I) : Cbar i ≤ Ebar i+ε := by
    have hh := finiteMean_mono ν hn (fun s => hupper s i)
    simpa only [Cbar,Ebar,finiteMean,mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν, one_mul]
      using hh
  have hright : (∑ i, Ubar i*Cbar i) ≤
      max 0 (q-0.80)+0.80*(∑ i, Ubar i)+ε := by
    have hq'' (i : I) : Cbar i ≤ q+ε := by
      have hq' : Ebar i ≤ q := hq i
      linarith only [hC i,hq']
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hq'' i) (hu i))
    rw [← Finset.sum_mul] at hh
    refine hh.trans ?_
    have hq' : q ≤ 0.80 + max 0 (q-0.80) := by linarith [le_max_right 0 (q-0.80)]
    have hnonneg : 0 ≤ max 0 (q-0.80) := le_max_left _ _
    have hM : 0 ≤ ∑ i, Ubar i := Finset.sum_nonneg fun i _ => hu i
    have ha := mul_le_mul_of_nonneg_left hq' hM
    have hb := mul_le_mul_of_nonneg_right hm hnonneg
    have hc := mul_le_mul_of_nonneg_right hm hε
    nlinarith only [ha,hb,hc]
  change finiteMean ν φ-max 0 (q-0.80)-4*ε ≤ finiteMean ν lhs - ∑ i, Ubar i*Cbar i
  rw [hmass] at hright
  unfold finiteMean at hright ⊢
  linarith

end Pairing
end Bost.LocallyCompact
