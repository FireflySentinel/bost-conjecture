module

public import Bost.Index.ActualIntegratedJets

@[expose] public section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Classical ContDiff

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem concat_formJetBound {q i : ℕ} {A E F : ℝ} {a b : Form X ℝ} {c : ℤ → X} {v : ℤ → ℝ}
    (ha : FormJetBounds v q A E (a (trunc i c)))
    (hb : FormJetBounds (v ∘ Reidx.shift i) q A F (b (drop i c))) :
    FormJetBounds v q (2*A) ((2:ℝ)^q*(E*F)) (concat i a b c) := ha.mul hb.pull_shift

theorem norm_T_of_formJetBound (m : ℕ) {a : Form X ℝ} {f : Form X D} {A B E F Z : ℝ}
    (hA : 1 ≤ A) (hE : 0 ≤ E) (hF : 0 ≤ F) (hZ : 0 ≤ Z)
    (ha : ∀ (b : ℤ → X) (g : Fin (m+1) → Gh) w, FiniteJumps b → MonoTo m w →
      w m-w 0 ≤ 9 → FormJetBounds w 0 A E (a (S.ext b g)))
    (hf : ∀ c w, FiniteJumps c → MonoTo 0 w → VectorFormJetBounds w 0 B F (f c))
    (hz : ∀ (b : ℤ → X) (g : Fin (m+1) → Gh) (v : ℤ → ℝ),
      FiniteJumps b → MonoTo m v → v m-v 0 ≤ 9 → |S.transport (S.ext b g) m v| ≤ Z)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (I : Finset ℤ) :
    ‖S.T m 9 a f b v I‖ ≤ Z*E*F * timeJetMajorant (2*max A B) 9 1 I.card 0 m * (S.W.P (m+1)).variation.real univ := by
  let d := 2*max A B
  let C := Z*E*F * timeJetMajorant d 9 1 I.card 0 m
  have hd : 1 ≤ d := by unfold d; linarith [hA.trans (le_max_left A B)]
  have hC : 0 ≤ C := mul_nonneg (by positivity) (timeJetMajorant_nonneg (zero_le_one.trans hd) (by norm_num) (by norm_num) _ _ _)
  refine S.W.vint_norm_le hC I (F := fun g => simplex (v 0+9) m (S.integrand m a f b g) v) fun g => ?_
  have hG : GCD ∞ (S.integrand m a f b g) :=
    (((ha b g 0 hb (fun _ _ _ _ => le_rfl) (by norm_num)).1.smul
      (S.C.cd_z (tame_lift S (jumps_ext S hb g)) 0 m)).mapHom _
      (continuous_algebraMap ℝ D)).mul ((hf _ 0 (jumps_col S hb g) (fun _ _ _ _ => le_rfl)).1.pull _)
  have h := simplex_jetBound_fixed m (by norm_num : (0:ℝ) ≤ 9) I [] (q := 0) (by simp) hG hd
    (by positivity : 0 ≤ Z*E*F) (fun w hw ht => by
      have hwmono := Chain.monoTo hw hv
      have hw' : MonoTo 0 (w ∘ Reidx.shift m) := by simpa using hwmono.comp_shift m
      simpa only [pow_zero,one_pow,one_mul,d] using S.integrand_formJetBound m hb g w (ha b g w hb hwmono (by rw [Chain.zero_eq hw]; linarith))
        (hf _ _ (jumps_col S hb g) hw') hZ (fun L hL => by
          have hnil : L = [] := List.length_eq_zero_iff.mp (by omega)
          subst L
          exact hz b g w hb hwmono (by rw [Chain.zero_eq hw]; linarith)))
  refine h.trans_eq ?_
  unfold C timeJetMajorant
  simp only [pow_zero,one_pow,mul_one,one_mul]
  ring

theorem summable_by_length {u : ℕ → ℝ} (hu₀ : ∀ n, 0 ≤ u n) (hu : Summable fun n : ℕ => ((n:ℝ)+1)*u n) :
    Summable fun p : ℕ × ℕ => u (p.1+p.2) := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  apply e.summable_iff.mp
  refine (summable_sigma_of_nonneg (f := fun p : Σ n : ℕ, Finset.HasAntidiagonal.antidiagonal n => u ((e p).1+(e p).2)) (fun p => hu₀ _)).mpr ⟨?_,?_⟩
  · intro n
    exact (hasSum_fintype _).summable
  · have he (n : ℕ) (p : Finset.HasAntidiagonal.antidiagonal n) : (e ⟨n,p⟩).1+(e ⟨n,p⟩).2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    simp_rw [he,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_coe,Finset.Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    exact hu


variable [Countable X]

theorem Wpart_pair_summable (hS : Good S) {M A E K : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M)
    {f : Form X D} (hInp : Inp f) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 0 A E (f b))
    (hK : 1 ≤ K) (hP : ∀ n : ℕ, (S.W.P (n+1)).variation.real univ ≤ K^(n+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hgap : v 0+9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    Summable fun p : ℕ × ℕ => S.T p.1 9 (Wpart S p.1) (S.T p.2 9 (Wpart S p.2) f) b v I := by
  obtain ⟨U,hU,hcut⟩ := cut_clockJet_bound 0
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  let B := kernelJetScale 0 M
  have hB : 1 ≤ B := kernelJetScale_one 0 M
  let C := 2*max (2*B) A
  have hC₁ : 1 ≤ C := by unfold C; linarith [hA.trans (le_max_right (2*B) A)]
  let L := Z*(4*U^2)*E*K
  have hL : 0 ≤ L := by unfold L; positivity
  let u n := L*timeJetMajorant C 9 (8*K) I.card 0 n
  have hu₀ (n : ℕ) : 0 ≤ u n := mul_nonneg hL (timeJetMajorant_nonneg (zero_le_one.trans hC₁) (by norm_num) (by positivity) _ _ _)
  have hu : Summable (fun n : ℕ => ((n:ℝ)+1)*u n) := by
    have hs := (summable_timeJetMajorant hC₁ (by norm_num : (0:ℝ) ≤ 9) (by positivity : 0 ≤ 8*K) I.card 1).mul_left L
    convert hs using 1
    funext n
    unfold u timeJetMajorant
    simp only [pow_zero,pow_one,mul_one]
    ring
  refine (summable_by_length hu₀ hu).of_norm_bounded fun p => ?_
  rcases p with ⟨i,j⟩
  have hnext : v 0+9 ≤ v ((i+j+1:ℕ):ℤ) := hgap.trans (hv.strict.monotone (by omega))
  have he : S.T i 9 (Wpart S i) (S.T j 9 (Wpart S j) f) b v I =
      (-1:ℤ)^j • S.T (i+j) 9 (concat i (Wpart S i) (Wpart S j)) f b v I :=
    T_cutW_T S hS cutoff_cut i j (S.Wpart_bdd hC hM i) (S.Wpart_bdd hC hM j) hInp hb hv hnext hI
  change ‖S.T i 9 (Wpart S i) (S.T j 9 (Wpart S j) f) b v I‖ ≤ u (i+j)
  rw [he,norm_zsmul_neg_one_pow]
  have ha (c : ℤ → X) (w : ℤ → ℝ) (hc : FiniteJumps c) (hw : MonoTo ((i+j:ℕ):ℤ) w) :
      FormJetBounds w 0 (2*B) (4*U^2*8^(i+j)) (concat i (Wpart S i) (Wpart S j) c) := by
    have hi := S.Wpart_formJetBound hC hM hU hcut i (jumps_trunc hc i) (hw.mono (by omega))
    have hj := S.Wpart_formJetBound hC hM hU hcut j (jumps_drop hc i) ((hw.comp_shift i).mono (by omega))
    refine (concat_formJetBound hi hj).mono le_rfl le_rfl (le_of_eq ?_)
    unfold kernelJetCost
    simp only [pow_zero,mul_one,one_mul,pow_add]
    ring
  have hh := S.norm_T_of_formJetBound (i+j) (show 1 ≤ 2*B by linarith) (by positivity) hE hZ (fun c g w hc hw _ => ha _ _ (jumps_ext S hc g) hw) hf
    (fun b g v hb hv ht => hz (i+j) b g v [] hb hv ht (by simp)) hb (adm_of_openCuts hv).1 I
  exact hh.trans ((mul_le_mul_of_nonneg_left (hP (i+j)) (by unfold timeJetMajorant degreeBase; positivity)).trans_eq (by
    dsimp only [u, L, C, timeJetMajorant]
    simp only [pow_zero,one_pow,one_mul]
    rw [mul_pow,pow_succ K]
    ring))

omit [Countable X] in
theorem T_comp_input_majorants {M : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M)
    {ι : Type*} [Countable ι] {F : ι → Form X D} (hF : ∀ J, ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i b w, FiniteJumps b → MonoTo 0 w → ‖F i b w J‖ ≤ u i)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (m : ℕ) (a : Form X ℝ)
    (ha : ∀ J, ∃ M, ∀ b (g : Fin (m+1) → Gh) w, FiniteJumps b → MonoTo m w → w m-w 0 ≤ 9 → ‖a (S.ext b g) w J‖ ≤ M) (I : Finset ℤ) :
    ∃ u : ι → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i (g : Fin (m+1) → Gh) w, Chain m v w → w m ≤ v 0+9 → ‖S.integrand m a (F i) b g w I‖ ≤ u i := by
  obtain ⟨Z,hZ,hz⟩ := S.transport_clockJet_bound hC hM
  choose A hA using ha
  choose u hu hu₀ hU using hF
  let B J := max 0 (A J)
  let B' i := Mig ‖(1:D)‖ Z m B (fun J => u J i) I
  refine ⟨B',?_,fun i => Mig_nonneg (norm_nonneg _) hZ (fun _ => le_max_left _ _) (fun J => hu₀ J i) I,?_⟩
  · unfold B' Mig
    exact (hasSum_sum (s := I.powerset) fun J _ => ((hu ((I \ J).image (· - (m:ℤ)))).mul_left (‖(1:D)‖*(Z*B J))).hasSum).summable
  · intro i g w hw ht
    have hm := Chain.monoTo hw hv
    have hm' : MonoTo 0 (w ∘ Reidx.shift m) := by simpa using hm.comp_shift m
    exact norm_igr_le S m a (F i) (lab S b g) w I
      (hz m b g w [] hb hm (by rw [Chain.zero_eq hw]; linarith) (by simp))
      (fun J => (hA J b g w hb hm (by rw [Chain.zero_eq hw]; linarith)).trans (le_max_right _ _))
      (fun J => hU J i _ _ (jumps_col S hb g) hm')

omit [Countable X] in
theorem Wpart_comp_input_majorants {M : ℝ} (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M)
    {F : ℕ → Form X D} (hF : ∀ J, ∃ u : ℕ → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i b w, FiniteJumps b → MonoTo 0 w → ‖F i b w J‖ ≤ u i)
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : MonoTo 0 v) (m : ℕ) (I : Finset ℤ) :
    ∃ u : ℕ → ℝ, Summable u ∧ (∀ i, 0 ≤ u i) ∧
      ∀ i (g : Fin (m+1) → Gh) w, Chain m v w → w m ≤ v 0+9 → ‖S.integrand m (Wpart S m) (F i) b g w I‖ ≤ u i :=
  S.T_comp_input_majorants hC hM hF hb hv m (Wpart S m) (fun J => by obtain ⟨M,hM⟩ := S.Wpart_bdd hC hM m J; exact ⟨M,fun b g v hb hv _ => hM _ _ (jumps_ext S hb g) hv⟩) I

theorem Wsum_comp_hasSum (hS : Good S) (hCp : S.C.FinitePatterns) {M A E K : ℝ}
    (hC : ConnJointBound S.C 1 M) (hM : 0 ≤ M) {f : Form X D} (hF : S.FormSmooth f)
    (hInp : Inp f) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hf : ∀ b v, FiniteJumps b → MonoTo 0 v → VectorFormJetBounds v 0 A E (f b))
    (hK : 1 ≤ K) (hP : ∀ n : ℕ, (S.W.P (n+1)).variation.real univ ≤ K^(n+1))
    {b : ℤ → X} (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : OpenCuts v) (hgap : v 0+9 ≤ v 1)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) :
    HasSum (fun m => ∑ i ∈ Finset.Ioo 0 m,
      S.T i 9 (Wpart S i) (S.T (m-i) 9 (Wpart S (m-i)) f) b v I) (Wsum S (Wsum S f) b v I) := by
  have hbd (J : Finset ℤ) := S.T_Wpart_summable_bound hC hM hA hE hf hK hP J
  choose u hu hu₀ hUse using fun m J => S.Wpart_comp_input_majorants hC hM hbd hb (adm_of_openCuts hv).1 m J
  refine Wsum_comp_of_bounds S hS
    (fun m L hL => (S.Wpart_gcd m hL).of_le (by simp))
    (fun m L hL => (FormSmooth.gcd S (FormSmooth.T S hS hCp (S.Wpart_smooth hCp m) hF m 9) hL).of_le (by simp))
    hb v I u hu hu₀ (fun m i g w J hw ht => hUse m J i g w hw ht) ?_
    (S.Wpart_pair_summable hS hC hM hInp hA hE hf hK hP hb hv hgap hI)
  intro m g w J hw ht
  obtain ⟨u,hu,_,hbd⟩ := hbd J
  have hh : MonoTo 0 (w ∘ Reidx.shift m) := by simpa using (Chain.monoTo hw (adm_of_openCuts hv).1).comp_shift m
  exact hu.of_norm_bounded fun i => hbd i _ _ (jumps_col S hb g) hh
end Bost.Index.Setting
