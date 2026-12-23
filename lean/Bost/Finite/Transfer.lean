module

public import Bost.Finite.Estimates
public import Bost.LocallyCompact.HaarFiniteHomotopy
public import Bost.LocallyCompact.HaarFlatIndex

@[expose] public section

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure WithLp Bost.Analytic
open scoped Topology Matrix.Norms.Operator

namespace Bost.Finite

open Bost.LocallyCompact Bost.LocallyCompact.HaarCrossedProduct

local notation "I" => Set.Icc (0:ℝ) 1

structure SampleBounds {B : Type*} [NormedRing B] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (e f : Matrix ι ι B) (R S : C(I, Matrix ι ι B)) (J : Matrix ι κ B) (Cr B' : Matrix κ ι B)
    (p : Matrix κ κ B) (M δ : ℝ) : Prop where
  ee : e*e = e
  ff : f*f = f
  ef : e*f = 0
  fe : f*e = 0
  total : e+f = 1
  ne : ‖e‖ ≤ 1
  nf : ‖f‖ ≤ 1
  graded : ∀ t, Proj.Graded e f (R t) (S t)
  normR : ∀ t, ‖R t‖ ≤ M
  normS : ∀ t, ‖S t‖ ≤ M
  comm : ∀ t, ‖R t*S t-S t*R t‖ ≤ δ
  sq : ∀ t, ‖S t^2-(R t^2-R t^3)‖ ≤ δ
  start : S ⟨0, by norm_num⟩ = 0
  read : Cr*J = 1
  factor : R ⟨0, by norm_num⟩ = J*B'
  reads : B' = Cr*R ⟨0, by norm_num⟩
  image : p*B' = B'
  flat : ‖B'*J-p‖ ≤ δ
  nJ : ‖J‖ ≤ 1
  nC : ‖Cr‖ ≤ 1
  eJ : e*J = J
  Cf : Cr*f = 0

namespace SampleBounds

variable {B : Type*} [NormedRing B] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {e f : Matrix ι ι B} {R S : C(I, Matrix ι ι B)} {J : Matrix ι κ B} {Cr B' : Matrix κ ι B}
    {p : Matrix κ κ B} {M δ : ℝ}

def scale : Proj.Scale := ⟨8, le_refl 8⟩

theorem grading (h : SampleBounds e f R S J Cr B' p M δ) : Proj.Grading scale e f :=
  ⟨by simpa [Proj.Scale.Size] using h.ne, by simpa [Proj.Scale.Size] using h.nf,
    h.ee, h.ff, h.ef, h.fe, h.total⟩

theorem fJ (h : SampleBounds e f R S J Cr B' p M δ) : f*J = 0 := by
  rw [← h.eJ, ← Matrix.mul_assoc, h.fe, Matrix.zero_mul]

theorem Bf (h : SampleBounds e f R S J Cr B' p M δ) : B'*f = 0 := by
  rw [h.reads, Matrix.mul_assoc, ← (h.graded ⟨0, by norm_num⟩).fx.eq, ← Matrix.mul_assoc, h.Cf,
    Matrix.zero_mul]

theorem normB (h : SampleBounds e f R S J Cr B' p M δ) : ‖B'‖ ≤ M := by
  rw [h.reads]
  refine (Matrix.linfty_opNorm_mul _ _).trans ?_
  have hM : 0 ≤ M := (norm_nonneg _).trans (h.normR ⟨0, by norm_num⟩)
  calc ‖Cr‖*‖R ⟨0, by norm_num⟩‖ ≤ 1*M :=
        mul_le_mul h.nC (h.normR _) (norm_nonneg _) zero_le_one
    _ = M := one_mul M

theorem flat_bound (h : SampleBounds e f R S J Cr B' p M δ) (hp : p*p = p) :
    let F := J*correctInitial p J Cr B'+f
    F*F = F ∧ (J*p)*correctInitial p J Cr B' = J*correctInitial p J Cr B' ∧
      correctInitial p J Cr B'*(J*p) = p ∧
      ‖relativeIndex e f (R ⟨0, by norm_num⟩) (S ⟨0, by norm_num⟩)-F‖ ≤ δ*(M+1) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := flatRelativeIndex_correct p J Cr B' e f hp h.read h.image h.eJ h.fJ h.Bf
    h.Cf h.ff
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [h.factor, h.start]
  refine h₄.trans ?_
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h.flat
  calc ‖J‖*‖B'*J-p‖*(‖B'‖+‖Cr‖) ≤ 1*δ*(M+1) := by
        gcongr
        · exact h.nJ
        · exact h.flat
        · exact h.normB
        · exact h.nC
    _ = δ*(M+1) := by ring

end SampleBounds

variable {𝕜 G A X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "D" n => Matrix (ι n) (ι n) (BanachUnitization 𝕜 (HaarCrossedProduct α μ))


theorem norm_one_unitized_matrix (n : ℕ) : ‖(1:D n)‖ ≤ 1 := by
  apply Ell1.matrix_norm_le (by norm_num)
  intro i
  rw [Finset.sum_eq_single i]
  · rw [Matrix.one_apply, ite_eq_left rfl, WithLp.unitization_norm_def]
    change ‖(1:𝕜)‖+‖(0:HaarCrossedProduct α μ)‖ ≤ 1
    simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem eventually_transfer
    (score : ∀ n, ι n → ℝ) (z : ∀ n, ι n → ProbabilityPosition X)
    (e f : ∀ n, D n) (R S : ∀ n, C(I,D n)) (J : ∀ n, Matrix (ι n) κ B)
    (Cr B' : ∀ n, Matrix κ (ι n) B) (p : Matrix κ κ B) (hp : p*p = p)
    (m : ℕ) (hz : ∀ n i, (Function.support (z n i)).ncard ≤ m)
    (he : ∀ n, Propagates (z n) 0 (e n)) (hf : ∀ n, Propagates (z n) 0 (f n))
    {γ c s : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hs : 0 < s)
    (hsample : ∀ᶠ n : ℕ in atTop, SampleBounds (e n) (f n) (R n) (S n) (J n) (Cr n) (B' n) p
      (Real.exp (γ*n)) (Real.exp (-c*(n:ℝ)^2)))
    (hnear : ∀ᶠ n : ℕ in atTop,
      ‖R n ⟨1,by norm_num⟩-terminalCut (score n) (z n) ((n:ℝ)^(-s)) (R n ⟨1,by norm_num⟩)‖ ≤
          Real.exp (-(9*γ)*n) ∧
        ‖S n ⟨1,by norm_num⟩-terminalCut (score n) (z n) ((n:ℝ)^(-s)) (S n ⟨1,by norm_num⟩)‖ ≤
          Real.exp (-(9*γ)*n))
    {K : ℝ} (hK : 0 < K) :
    Tendsto (finiteHaarRadius m s) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let ε := (n:ℝ)^(-s)
        let v := finiteCorrection (relativeIndex (e n) (f n)
          (terminalCut (score n) (z n) ε (R n ⟨1,by norm_num⟩))
          (terminalCut (score n) (z n) ε (S n ⟨1,by norm_num⟩))) (haarCorrectionDegree n)
        let b := correctInitial p (J n) (Cr n) (B' n)
        Propagates (z n) (finiteHaarRadius m s n) v ∧
        ‖v‖ ≤ Real.exp ((3*γ+1)*n) ∧ ‖v-v*v‖ ≤ Real.exp (-K*n) ∧
        (∃ H : C(I,D n), (∀ t, H t*H t=H t) ∧ H ⟨0,by norm_num⟩ = idemFix v ∧
          H ⟨1,by norm_num⟩ = J n*b+f n) ∧
        (J n*b+f n)*(J n*b+f n) = J n*b+f n ∧ (J n*p)*b = J n*b ∧ b*(J n*p) = p := by
  classical
  let P : ∀ n, D n := fun n =>
    if SampleBounds (e n) (f n) (R n) (S n) (J n) (Cr n) (B' n) p
      (Real.exp (γ*n)) (Real.exp (-c*(n:ℝ)^2)) then
      J n*correctInitial p (J n) (Cr n) (B' n)+f n else 0
  have hP : ∀ n, P n*P n = P n := by
    intro n
    by_cases h : SampleBounds (e n) (f n) (R n) (S n) (J n) (Cr n) (B' n) p
      (Real.exp (γ*n)) (Real.exp (-c*(n:ℝ)^2))
    · simp only [P, ite_eq_left h]
      exact (h.flat_bound hp).1
    · simp only [P, ite_eq_right h, mul_zero]
  have hscale := eventually_scale_bounds hγ hc
  have hdata :
      let E := fun (n : ℕ) (t : I) => relativeIndex (e n) (f n) (R n t) (S n t)
      let T := fun n : ℕ =>
        let ε := (n:ℝ)^(-s)
        relativeIndex (e n) (f n)
          (terminalCut (score n) (z n) ε (R n ⟨1,by norm_num⟩))
          (terminalCut (score n) (z n) ε (S n ⟨1,by norm_num⟩))
      (∀ᶠ n : ℕ in atTop, ‖T n‖ ≤ Real.exp ((3*γ)*n)) ∧
      (∀ᶠ n : ℕ in atTop, ‖T n-T n*T n‖ ≤ Real.exp (-(5*γ)*n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ t, ‖E n t-E n t*E n t‖ ≤ Real.exp (-1*n)) ∧
      Tendsto (fun n : ℕ => ‖T n-E n ⟨1,by norm_num⟩‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ‖E n ⟨0,by norm_num⟩-P n‖) atTop (𝓝 0) := by
    intro E T
    have hnearEst : ∀ᶠ n : ℕ in atTop,
        ‖E n ⟨1,by norm_num⟩-E n ⟨1,by norm_num⟩*E n ⟨1,by norm_num⟩‖ ≤
            11*Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2) ∧
          ‖T n‖ ≤ 6*(Real.exp (γ*n)+1)^2 ∧
          ‖T n-E n ⟨1,by norm_num⟩‖ ≤ 8*(Real.exp (γ*n)+1)*Real.exp (-(9*γ)*n) ∧
          ‖T n-T n*T n‖ ≤ 11*Real.exp (γ*n)^2*Real.exp (-c*(n:ℝ)^2)+
            (1+6*(Real.exp (γ*n)+1)^2+6*Real.exp (γ*n)^2)*
              (8*(Real.exp (γ*n)+1)*Real.exp (-(9*γ)*n)) := by
      filter_upwards [hsample, hnear, hscale] with n hS hN hsc
      exact near_estimates hS.grading (hS.graded _) hsc.1 hsc.2.1 (norm_one_unitized_matrix n)
        hS.ne hS.nf (hS.normR _) (hS.normS _) (hS.comm _) (hS.sq _) hN.1 hN.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards [hnearEst, hscale] with n h hsc
      exact h.2.1.trans hsc.2.2.1
    · filter_upwards [hnearEst, hscale] with n h hsc
      exact h.2.2.2.trans hsc.2.2.2.1
    · filter_upwards [hsample, hscale] with n hS hsc
      intro t
      have h := norm_relativeIndex_defect_le_of_le hS.grading (hS.graded t) hsc.1
        (norm_one_unitized_matrix n) hS.ne hS.nf (hS.normR t) (hS.normS t) (hS.comm t) (hS.sq t)
      rw [pow_two] at h
      rw [norm_sub_rev]
      exact h.trans hsc.2.2.2.2.1
    · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (tendsto_const_mul_exp_neg (K := 16) (by positivity : 0 < 8*γ)))
      filter_upwards [hnearEst, hscale] with n h hsc
      exact h.2.2.1.trans (hsc.2.2.2.2.2.1.trans_eq (by ring_nf))
    · refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using (tendsto_const_mul_exp_neg (K := 2) (by norm_num : (0:ℝ) < 1)))
      filter_upwards [hsample, hscale] with n hS hsc
      have hPn : P n = J n*correctInitial p (J n) (Cr n) (B' n)+f n := by simp only [P, ite_eq_left hS]
      change ‖relativeIndex (e n) (f n) (R n ⟨0,by norm_num⟩) (S n ⟨0,by norm_num⟩)-P n‖ ≤ _
      rw [hPn]
      exact (hS.flat_bound hp).2.2.2.trans (hsc.2.2.2.2.2.2.trans_eq (by ring_nf))
  obtain ⟨hrad, hev⟩ := eventually_finiteHaarTransfer score z e f R S P m hz he hf hP hs
    (by positivity : (0:ℝ) ≤ 3*γ) (by linarith : 3*γ < 5*γ) (by norm_num : (0:ℝ) < 1) hdata hK
  refine ⟨hrad, ?_⟩
  filter_upwards [hev, hsample] with n hn hS
  have hPn : P n = J n*correctInitial p (J n) (Cr n) (B' n)+f n := by simp only [P, ite_eq_left hS]
  obtain ⟨h₁, h₂, h₃, ⟨H, hH, hH0, hH1⟩⟩ := hn
  obtain ⟨g₁, g₂, g₃, -⟩ := hS.flat_bound hp
  exact ⟨h₁, h₂, h₃, ⟨H, hH, hH0, hH1.trans hPn⟩, g₁, g₂, g₃⟩

end Bost.Finite
