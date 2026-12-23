module

public import Bost.LocallyCompact.HaarCorrectionRates
public import Bost.LocallyCompact.HaarFiniteTransfer

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Bost.LocallyCompact

private theorem tendsto_exp_neg_nat_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (-c*n)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hc) :
      Tendsto (fun n : ℕ => c*(n:ℝ)) atTop atTop)
  exact h.congr fun n => by simp [neg_mul]

theorem tendsto_finiteCorrection_sub {D : ℕ → Type*}
    [∀ n, NormedRing (D n)] [∀ n, CompleteSpace (D n)]
    (a : (n : ℕ) → D n) (hOne : ∀ n, ‖(1:D n)‖ ≤ 1)
    {A c : ℝ} (hA : 0 ≤ A) (hc : A < c)
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp (A*n))
    (hd : ∀ᶠ n : ℕ in atTop, ‖a n-a n*a n‖ ≤ Real.exp (-c*n))
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ‖finiteCorrection (a n) (b n)-a n‖) atTop (𝓝 0) := by
  have htail := eventually_haarFiniteCorrection_tail D a hOne hA (hA.trans_lt hc) ha hd b hb 1
  have hfix : ∀ᶠ n : ℕ in atTop, ‖idemFix (a n)-a n‖ ≤ 24*Real.exp (-(c-A)*n) := by
    filter_upwards [htail,ha,hd] with n htail hn hdn
    let r := 4*‖a n-a n*a n‖
    have hsmall : r < 1 := htail.1.trans_lt (by norm_num)
    have hn₀ : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have hExp : 1 ≤ Real.exp (A*n) := Real.one_le_exp (mul_nonneg hA hn₀)
    have hcoeff : 2*‖a n‖+‖(1:D n)‖ ≤ 3*Real.exp (A*n) := by linarith [hOne n]
    have hratio : r/(1-r) ≤ 8*Real.exp (-c*n) := by
      have hden : 0 < 1-r := by linarith
      have hr : r ≤ 4*Real.exp (-c*n) := mul_le_mul_of_nonneg_left hdn (by norm_num)
      apply (div_le_iff₀ hden).mpr
      exact hr.trans (by nlinarith [mul_le_mul_of_nonneg_left htail.1 (Real.exp_nonneg (-c*n))])
    calc
      _ ≤ (2*‖a n‖+‖(1:D n)‖)*(r/(1-r)) := by
        simpa only [show finiteCorrection (a n) 0 = a n by simp [finiteCorrection],zero_add,pow_one]
          using norm_idemFix_sub_finiteCorrection hsmall 0
      _ ≤ (3*Real.exp (A*n))*(8*Real.exp (-c*n)) := mul_le_mul hcoeff hratio (by positivity) (by positivity)
      _ = 24*Real.exp (-(c-A)*n) := by rw [show -(c-A)*(n:ℝ) = A*n+(-c*n) by ring,Real.exp_add]; ring
  have hup := (tendsto_exp_neg_nat_mul (by norm_num : 0 < (1:ℝ))).add
    ((tendsto_exp_neg_nat_mul (sub_pos.mpr hc)).const_mul 24)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero,add_zero] using hup)
  filter_upwards [hfix,htail] with n hf ht
  calc
    _ ≤ ‖finiteCorrection (a n) (b n)-idemFix (a n)‖+‖idemFix (a n)-a n‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ Real.exp (-(1:ℝ)*n)+24*Real.exp (-(c-A)*n) := add_le_add (by rw [norm_sub_rev]; exact ht.2) hf

local notation "I" => Set.Icc (0:ℝ) 1

theorem eventually_correctedFamily_path {D : ℕ → Type*}
    [∀ n, NormedRing (D n)] [∀ n, NormedAlgebra ℝ (D n)] [∀ n, CompleteSpace (D n)]
    (E : (n : ℕ) → C(I,D n)) (a p : (n : ℕ) → D n)
    (hOne : ∀ n, ‖(1:D n)‖ ≤ 1) (hp : ∀ n, p n*p n = p n)
    {A c c' : ℝ} (hA : 0 ≤ A) (hc : A < c) (hc' : 0 < c')
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp (A*n))
    (hd : ∀ᶠ n : ℕ in atTop, ‖a n-a n*a n‖ ≤ Real.exp (-c*n))
    (hE : ∀ᶠ n : ℕ in atTop, ∀ t, ‖E n t-E n t*E n t‖ ≤ Real.exp (-c'*n))
    (hcut : Tendsto (fun n => ‖a n-E n ⟨1,by norm_num⟩‖) atTop (𝓝 0))
    (hflat : Tendsto (fun n => ‖E n ⟨0,by norm_num⟩-p n‖) atTop (𝓝 0))
    (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) (K : ℝ) (hK : 0 < K) :
    ∀ᶠ n : ℕ in atTop, let v := finiteCorrection (a n) (b n)
      ‖v‖ ≤ Real.exp ((A+1)*n) ∧ ‖v-v*v‖ ≤ Real.exp (-K*n) ∧
      ∃ H : C(I,D n), (∀ t, H t*H t=H t) ∧ H ⟨0,by norm_num⟩ = idemFix v ∧ H ⟨1,by norm_num⟩ = p n := by
  have hl := tendsto_finiteCorrection_sub a hOne hA hc ha hd b hb
  have hv := eventually_haarFiniteCorrection_defect D a hOne hA (hA.trans_lt hc) ha hd b hb hK.le
  have hdecay {u : ℝ} (hu : 0 < u) :
      ∀ᶠ n : ℕ in atTop, Real.exp (-u*n) < 1/16 :=
    (tendsto_exp_neg_nat_mul hu).eventually_lt_const (by norm_num)
  filter_upwards [hl.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hcut.eventually_lt_const (by norm_num : (0:ℝ)<1/2), hflat.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    hdecay hK,hdecay (hA.trans_lt hc), hdecay hc',hv,hd,hE] with n hl hcut hflat hK' hc hc' hv hd hE
  dsimp only at hv ⊢
  refine ⟨hv.1,hv.2,correctedFamily_path (E n) (fun t => ?_) (a := a n) (hp n) ?_ ?_ ?_⟩
  · linarith [hE t]
  all_goals
    have hcap {x y z : ℝ} (hx : x < 1/16) (hy : y < 1/16) (hz : z < 1/2) (hz₀ : 0 ≤ z) :
        4*(max x y+z^2/4) < 1 := by
      have hmax := (max_lt_iff).mpr ⟨hx,hy⟩
      have hsq : z^2 ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ hz₀ hz.le 2
      linarith
    first
    | exact hcap (hv.2.trans_lt hK') (hd.trans_lt hc) hl (norm_nonneg _)
    | exact hcap (hd.trans_lt hc) ((hE _).trans_lt hc') hcut (norm_nonneg _)
    | rw [hp n,sub_self,norm_zero]
      exact hcap ((hE _).trans_lt hc') (by norm_num) hflat (norm_nonneg _)

end Bost.LocallyCompact

open MeasureTheory MeasureTheory.Measure Bost.Analytic
open scoped Matrix.Norms.Operator

namespace Bost.LocallyCompact.HaarCrossedProduct

variable {𝕜 G A X : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]

local notation "D" n => Matrix (ι n) (ι n) (BanachUnitization 𝕜 (HaarCrossedProduct α μ))
local notation "I" => Set.Icc (0:ℝ) 1

local instance (n : ℕ) : NormedAlgebra ℝ (D n) := NormedAlgebra.restrictScalars ℝ 𝕜 _

def finiteHaarRadius (m : ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  (↑(2*haarCorrectionDegree n+1 : ℕ):ℝ)*(2*Real.sqrt (2*m : ℝ)*(n:ℝ)^(-s))

theorem tendsto_finiteHaarRadius (m : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (finiteHaarRadius m s) atTop (𝓝 0) := by
  have h := (tendsto_haarCorrectionDegree_mul hs).const_mul (2*Real.sqrt (2*m : ℝ))
  simp only [mul_zero] at h
  exact h.congr fun n => by
    unfold finiteHaarRadius
    push_cast
    ring

theorem eventually_finiteHaarTransfer
    (score : ∀ n, ι n → ℝ) (z : ∀ n, ι n → ProbabilityPosition X)
    (e f : ∀ n, D n) (R S : ∀ n, C(I,D n)) (P : ∀ n, D n)
    (m : ℕ) (hz : ∀ n i, (Function.support (z n i)).ncard ≤ m)
    (he : ∀ n, Propagates (z n) 0 (e n)) (hf : ∀ n, Propagates (z n) 0 (f n))
    (hP : ∀ n, P n*P n=P n) {s : ℝ} (hs : 0 < s)
    {a c c' : ℝ} (ha : 0 ≤ a) (hc : a < c) (hc' : 0 < c')
    (hdata :
      let E := fun (n : ℕ) (t : I) => relativeIndex (e n) (f n) (R n t) (S n t)
      let T := fun n : ℕ =>
        let ε := (n:ℝ)^(-s)
        relativeIndex (e n) (f n)
          (terminalCut (score n) (z n) ε (R n ⟨1,by norm_num⟩))
          (terminalCut (score n) (z n) ε (S n ⟨1,by norm_num⟩))
      (∀ᶠ n : ℕ in atTop, ‖T n‖ ≤ Real.exp (a*n)) ∧
      (∀ᶠ n : ℕ in atTop, ‖T n-T n*T n‖ ≤ Real.exp (-c*n)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ t, ‖E n t-E n t*E n t‖ ≤ Real.exp (-c'*n)) ∧
      Tendsto (fun n : ℕ => ‖T n-E n ⟨1,by norm_num⟩‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ‖E n ⟨0,by norm_num⟩-P n‖) atTop (𝓝 0))
    {K : ℝ} (hK : 0 < K) :
    Tendsto (finiteHaarRadius m s) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        let ε := (n:ℝ)^(-s)
        let v := finiteCorrection (relativeIndex (e n) (f n)
          (terminalCut (score n) (z n) ε (R n ⟨1,by norm_num⟩))
          (terminalCut (score n) (z n) ε (S n ⟨1,by norm_num⟩))) (haarCorrectionDegree n)
        Propagates (z n) (finiteHaarRadius m s n) v ∧
        ‖v‖ ≤ Real.exp ((a+1)*n) ∧ ‖v-v*v‖ ≤ Real.exp (-K*n) ∧
        ∃ H : C(I,D n), (∀ t, H t*H t=H t) ∧ H ⟨0,by norm_num⟩ = idemFix v ∧ H ⟨1,by norm_num⟩ = P n := by
  refine ⟨tendsto_finiteHaarRadius m hs,?_⟩
  dsimp only at hdata
  obtain ⟨hT,hTd,hE,hcut,hflat⟩ := hdata
  let E (n : ℕ) : C(I,D n) := ⟨fun t => relativeIndex (e n) (f n) (R n t) (S n t),by
    unfold relativeIndex
    fun_prop⟩
  let T (n : ℕ) : D n :=
    let ε := (n:ℝ)^(-s)
    relativeIndex (e n) (f n)
      (terminalCut (score n) (z n) ε (R n ⟨1,by norm_num⟩))
      (terminalCut (score n) (z n) ε (S n ⟨1,by norm_num⟩))
  have hOne (n : ℕ) : ‖(1:D n)‖ ≤ 1 := by
    apply Ell1.matrix_norm_le (by norm_num)
    intro i
    rw [Finset.sum_eq_single i]
    · rw [Matrix.one_apply,ite_eq_left rfl,WithLp.unitization_norm_def]
      change ‖(1:𝕜)‖+‖(0:HaarCrossedProduct α μ)‖ ≤ 1
      simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  filter_upwards [eventually_correctedFamily_path E T P hOne hP ha hc hc' hT hTd hE
    hcut hflat haarCorrectionDegree tendsto_haarCorrectionDegree K hK] with n hn
  refine ⟨?_,hn⟩
  exact propagates_correctedTerminalIndex (score n) (z n) (by positivity) m (hz n) (he n) (hf n)
    (R n ⟨1,by norm_num⟩) (S n ⟨1,by norm_num⟩) (haarCorrectionDegree n)

end Bost.LocallyCompact.HaarCrossedProduct
