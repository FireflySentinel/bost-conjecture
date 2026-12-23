module

public import Bost.Index.ResidualOperator

@[expose] public section

noncomputable section
open Function Filter MeasureTheory MeasureTheory.VectorMeasure
open scoped Classical ContDiff Topology

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.Index.Concat

section Exterior

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def oldDerivative (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) : Gr D :=
  ⟨fun I => ∑ i ∈ I.filter (· < (0:ℤ)), (-1:ℤ)^(I.filter (· < i)).card • pd i (fun w => F w (I.erase i)) v⟩

omit [CompleteSpace D] in
theorem oldDerivative_gcd {F : (ℤ → ℝ) → Gr D} (hF : GCD 1 F) : GCD 0 (oldDerivative F) := by
  intro I
  simp only [oldDerivative,Gr.mk_apply]
  exact CD.sum fun i _ => ((hF _).pd (by norm_num) i).zsmul _

theorem oldDerivative_step (U : ℝ) (m : ℕ) {F : (ℤ → ℝ) → Gr D} (hF : GCD 1 F)
    (v : ℤ → ℝ) (hv : v m ≤ U) (I : Finset ℤ) :
    oldDerivative (step U m F) v I = step U m (oldDerivative F) v I := by
  let j : ℤ := (m+1:ℕ)
  have hj : 0 < j := by dsimp [j]; positivity
  let K := I.filter (· < (0:ℤ))
  have hfilter : (insert j I).filter (· < (0:ℤ)) = K := by simp [K,Finset.filter_insert,hj.not_gt]
  have ht (i : ℤ) (hi : i ∈ K) : i < 0 := (Finset.mem_filter.mp hi).2
  have he (i : ℤ) (hi : i ∈ K) : (insert j I).filter (· < i) = I.filter (· < i) := by
    rw [Finset.filter_insert,ite_eq_right (by linarith [ht i hi] : ¬ j < i)]
  have hf (i : ℤ) (hi : i ∈ K) : (insert j I).erase i = insert j (I.erase i) :=
    Finset.erase_insert_of_ne (by linarith [ht i hi])
  change (∑ i ∈ K, (-1:ℤ)^(I.filter (· < i)).card • pd i (fun v => fiberM m j U F v (I.erase i)) v) =
    ∫ t in v m..U, ∑ i ∈ (insert j I).filter (· < (0:ℤ)), (-1:ℤ)^((insert j I).filter (· < i)).card •
      pd i (fun w => F w ((insert j I).erase i)) (update v j t)
  rw [hfilter, intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [pd_fiberM (by dsimp [j]; omega) hF hv (by linarith [ht i hi]),ite_eq_right (by have := ht i hi; omega),sub_zero,he i hi,hf i hi]
    simp_rw [← Int.cast_smul_eq_zsmul ℝ]
    rw [intervalIntegral.integral_smul]
  · intro i hi
    rw [he i hi,hf i hi]
    exact ((Concat.continuous_update ((hF _).pd (by norm_num) i) j v).const_smul ((-1:ℤ)^(I.filter (· < i)).card)).intervalIntegrable (μ := MeasureTheory.volume) _ _

theorem oldDerivative_simplexRaw {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0) : ∀ (m : ℕ) (F : (ℤ → ℝ) → Gr D), GCD 1 F →
      oldDerivative (simplexRaw U m F) v I = simplexRaw U m (oldDerivative F) v I
  | 0, _, _ => rfl
  | m+1, F, hF => by
    change oldDerivative (simplexRaw U m (step U m F)) v I = simplexRaw U m (step U m (oldDerivative F)) v I
    rw [oldDerivative_simplexRaw hv hI m _ (gcd1_step U m hF)]
    refine simplexRaw_congr_chain hv hI m _ _ fun w K _ hU _ => ?_
    exact oldDerivative_step U m hF w hU K

theorem oldDerivative_simplex {U : ℝ} {v : ℤ → ℝ} (hv : v 0 ≤ U)
    {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0) (m : ℕ) (F : (ℤ → ℝ) → Gr D) (hF : GCD 1 F) :
    d (simplex U m F) v I = (-1:ℤ)^m • simplex U m (oldDerivative F) v I := by
  rw [show simplex U m (oldDerivative F) v I = (-1:ℤ)^(m*I.card) • simplexRaw U m (oldDerivative F) v I from rfl,
    ← oldDerivative_simplexRaw hv (fun i hi => (hI i hi).le) m F hF,smul_smul,← pow_add]
  have h : I.filter (· < (0:ℤ)) = I := Finset.filter_eq_self.mpr hI
  simp only [oldDerivative,Gr.mk_apply,h,d_apply,simplex,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pd_zsmul _ (gcd1_simplexRaw U m hF _),smul_comm ((-1:ℤ)^(m+m*I.card))]
  congr 1
  rw [Finset.card_erase_of_mem hi]
  have hp := Finset.card_pos.mpr ⟨i,hi⟩
  rw [show m + m*I.card = m*(I.card-1)+2*m by calc
    _ = m + m*((I.card-1)+1) := by rw [Nat.sub_add_cancel hp]
    _ = _ := by ring,pow_add,show (-1:ℤ)^(2*m) = 1 from Even.neg_one_pow ⟨m,by omega⟩,mul_one]

omit [CompleteSpace D] in
theorem oldDerivative_eq_sum {F : (ℤ → ℝ) → Gr D} (v : ℤ → ℝ) {I J : Finset ℤ} (hJ : J ⊆ I) :
    oldDerivative F v J = ((∑ i ∈ I.filter (· < (0:ℤ)), dv i * gpd i F v) : Gr D) J := by
  simp only [oldDerivative,Gr.mk_apply,Gr.sum_apply,dv_mul_apply,gpd_apply]
  calc
    _ = ∑ i ∈ J.filter (· < (0:ℤ)), if i ∈ J then (-1:ℤ)^(J.filter (· < i)).card • pd i (fun v => F v (J.erase i)) v else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_left (Finset.mem_filter.mp hi).1]
    _ = _ := Finset.sum_subset (fun i hi => Finset.mem_filter.mpr ⟨hJ (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)
      (fun i hi hn => ite_eq_right fun h => hn (Finset.mem_filter.mpr ⟨h,(Finset.mem_filter.mp hi).2⟩))

omit [CompleteSpace D] in
theorem oldDerivative_mul_const {F : (ℤ → ℝ) → Gr D} (hF : GCD 1 F) (g : Gr D) (v : ℤ → ℝ) :
    oldDerivative (fun w => F w * g) v = oldDerivative F v * g := by
  ext I
  rw [oldDerivative_eq_sum v (Finset.Subset.refl I)]
  have he (i : ℤ) : gpd i (fun w => F w * g) v = gpd i F v * g := by
    have hz : gpd i (fun _ => g) v = 0 := by ext K; simp [gpd_apply,pd_const]
    rw [gpd_mul hF (GCD.const g),hz,mul_zero,add_zero]
  simp only [he,← mul_assoc,← Finset.sum_mul]
  exact Gr.mul_congr (fun J hJ => (oldDerivative_eq_sum v hJ).symm) (fun _ _ => rfl)

omit [CompleteSpace D] in
theorem oldDerivative_algebraMap (F : (ℤ → ℝ) → Gr ℝ) (hF : GCD 1 F) (v : ℤ → ℝ) :
    oldDerivative (fun w => mapHom (algebraMap ℝ D) (F w)) v = mapHom (algebraMap ℝ D) (oldDerivative F v) := by
  ext I
  simp only [oldDerivative,Gr.mk_apply,Gr.mapHom_apply,_root_.map_sum,map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  exact pd_clm (algebraMapCLM ℝ D) (hF _) i v

theorem oldDerivative_transport {G : Type*} [Group G] (C : Conn G) {b : ℤ → G} (hb : Tame b)
    (m : ℕ) (v : ℤ → ℝ) (hv : v 0 ≤ v m) {F : (ℤ → ℝ) → Gr ℝ} (hF : GCD 1 F) :
    oldDerivative (fun w => C.z b 0 m w • F w) v = C.z b 0 m v •
      (oldDerivative F v + oneForm (fun i => if i < 0 then pd i (C.logZ b 0 m) v else 0) * F v) := by
  ext I
  have h : CD 1 (C.z b 0 m) := (C.cd_z hb 0 m).of_le (by simp)
  have he (i : ℤ) : pd i (C.z b 0 m) v = C.z b 0 m v * pd i (C.logZ b 0 m) v := by
    rw [C.pd_z hb _ hv,C.pd_logZ hb]
  have ht : (oneForm (fun i => if i < 0 then pd i (C.logZ b 0 m) v else 0) * F v) I =
      ∑ i ∈ I.filter (· < (0:ℤ)), (-1:ℤ)^(I.filter (· < i)).card • (pd i (C.logZ b 0 m) v * F v (I.erase i)) := by
    rw [oneForm_mul_apply,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  simp only [oldDerivative,Gr.mk_apply,Gr.smul_apply,Gr.add_apply,ht,smul_add,Finset.smul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1:ℤ)^(I.filter (· < i)).card • pd i (fun w => C.z b 0 m w * F w (I.erase i)) v = _
  rw [pd_mul h (hF _) i v,he]
  simp only [← Int.cast_smul_eq_zsmul ℝ,smul_eq_mul]
  ring

theorem oldCov_simplex {U : ℝ} {v : ℤ → ℝ} (hv : v 0 < U) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0)
    (m : ℕ) (F A : (ℤ → ℝ) → Gr D) (hF : GCD 1 F) (hA : GCD 0 A)
    (c : ℤ → D) (hc : ∀ i, 0 < i → c i = 0) (hav : A v = oneForm c)
    (hca : ∀ w, Chain m v w → (∀ i : ℕ, i < m → w i < w ((i+1:ℕ):ℤ)) → w m < U → A w = oneForm c) :
    cov A (simplex U m F) v I = (-1:ℤ)^m • simplex U m (fun w => oldDerivative F w + A w * F w) v I := by
  rw [cov,Gr.add_apply,oldDerivative_simplex hv.le hI m F hF,hav]
  have hraw : simplexRaw U m (fun w => A w * F w) v I = (oneForm c * simplexRaw U m F v) I := by
    rw [← simplexRaw_oneForm_mul U m F (hF.of_le (by norm_num)) c hc v]
    refine simplexRaw_congr_strict hv (fun i hi => (hI i hi).le) m _ _ fun w K hw hs hU _ => ?_
    rw [hca w hw hs hU]
  have hmain : (oneForm c * simplex U m F v) I = (-1:ℤ)^(m + m*I.card) • (oneForm c * simplexRaw U m F v) I := by
    simp only [oneForm_mul_apply,Finset.smul_sum,simplex]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm,smul_comm ((-1:ℤ)^(m+m*I.card)),smul_smul,smul_smul,← pow_add,Finset.card_erase_of_mem hi]
    have hpos := Finset.card_pos.mpr ⟨i,hi⟩
    rw [show m + m*I.card = m*(I.card-1)+2*m by calc
      _ = m + m*((I.card-1)+1) := by rw [Nat.sub_add_cancel hpos]
      _ = _ := by ring,pow_add (-1:ℤ) _ (2*m),show (-1:ℤ)^(2*m) = 1 from Even.neg_one_pow ⟨m,by omega⟩,mul_one,pow_add]
  change _ = (-1:ℤ)^m • ((-1:ℤ)^(m*I.card) • simplexRaw U m (fun w => oldDerivative F w + A w * F w) v I)
  rw [simplexRaw_add' U m (oldDerivative_gcd hF) (hA.mul (hF.of_le (by norm_num))),Gr.add_apply,smul_add,smul_add,hmain,hraw]
  simp only [simplex,smul_smul,← pow_add]

omit [CompleteSpace D] in
theorem oldDerivative_pull {F : (ℤ → ℝ) → Gr D} (hF : GCD 1 F)
    (π : Reidx) (hπ : ∀ i, π i < 0 ↔ i < 0) (v : ℤ → ℝ) :
    oldDerivative (pull π F) v = pull π (oldDerivative F) v := by
  ext K
  have hpd (k : ℤ) : gpd k (pull π F) v = ∑ i ∈ π.fib k, push π (gpd i F (v ∘ π)) := by
    ext L
    simp only [gpd_apply,pull,push_apply,Gr.sum_apply]
    rw [pd_sum fun I _ => (hF I).pull π,Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => pd_pull (hF I) π k v
  have hset : (K.biUnion π.fib).filter (· < (0:ℤ)) = (K.filter (· < (0:ℤ))).biUnion π.fib := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_biUnion,π.mem_fib]
    constructor
    · rintro ⟨⟨k,hk,rfl⟩,hj⟩; exact ⟨π j,⟨hk,(hπ j).mpr hj⟩,rfl⟩
    · rintro ⟨k,⟨hk,hj⟩,rfl⟩; exact ⟨⟨π j,hk,rfl⟩,(hπ j).mp hj⟩
  rw [oldDerivative_eq_sum v Finset.Subset.rfl,pull,push_congr π fun J hJ => oldDerivative_eq_sum (v ∘ π) hJ,
    hset,map_sum,Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpd,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul,push_dv,(π.mem_fib i k).1 hi]
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun i hi hj => hab (((π.mem_fib i a).1 hi).symm.trans ((π.mem_fib i b).1 hj))

end Exterior

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def oldConnection (L : ℤ → X) (w : ℤ → ℝ) : Gr D :=
  mapHom (algebraMap ℝ D) (oneForm fun i => if i < 0 then S.C.endpoint (S.lift L) w 0 i else 0)

def DRpart (m : ℕ) : Form X ℝ := fun L w =>
  Gr.oldD 0 (fun v => Kernel.R S.C (S.lift L) v m 0) w +
    Kernel.connection S.C (S.lift L) w m 0 * Kernel.R S.C (S.lift L) w m 0

def TerminalClockLocal (f : Form X D) : Prop :=
  ∀ {b : ℤ → X}, FiniteJumps b → ∀ (m : ℕ) (g : Fin (m+1) → Gh) {w : ℤ → ℝ},
    OpenCuts w → w 0+2 ≤ w m → ∀ i < (0:ℤ),
      (fun t => pull (Reidx.shift m) (f (S.col b g)) (update w i t)) =ᶠ[𝓝 (w i)]
        (fun _ => pull (Reidx.shift m) (f (S.col b g)) w)

theorem oldConnection_gcd (L : ℤ → X) (hL : FiniteJumps L) : GCD ∞ (S.oldConnection L) := by
  refine (GCD.oneForm fun i => ?_).mapHom _ (continuous_algebraMap ℝ D)
  by_cases hi : i < 0
  · simpa only [ite_eq_left hi] using S.C.cd_endpoint (tame_lift S hL) 0 i
  · simpa only [ite_eq_right hi] using (CD.const (0:ℝ) : CD ∞ fun _ : ℤ → ℝ => (0:ℝ))

theorem Rpart_gcd (m : ℕ) (L : ℤ → X) (hL : FiniteJumps L) : GCD ∞ (S.Rpart m L) := by
  have hW (j : ℕ) {L' : ℤ → X} (h : FiniteJumps L') : GCD ∞ (S.coeffW j L') := S.gcd_ev (Ser.w j) L' (tame_lift S h)
  have hχ (i j : ℤ) : CD ∞ (fun w => Kernel.cut (w i-w j)) := CD.comp cutoff_cut.smooth ((CD.coord _).sub (CD.coord _))
  have hdχ : GCD ∞ (dchiT Kernel.cut m) := GCD.smul (CD.comp cutoff_cut.smooth.deriv' ((CD.coord _).sub (CD.coord _))) (GCD.const _)
  refine GCD.neg (GCD.add ((hdχ.mul (hW m hL)).zsmul _) (GCD.sum fun i hi => ?_))
  have hh := ((hχ i 0).mul (hχ m i)).sub (hχ m 0)
  exact (GCD.smul hh ((hW i (jumps_trunc hL i)).mul ((hW (m-i) (jumps_drop hL i)).pull _))).zsmul _

theorem DRpart_gcd (m : ℕ) (L : ℤ → X) (hL : FiniteJumps L) : GCD ∞ (S.DRpart m L) := by
  have hb := tame_lift S hL
  exact (Kernel.cd_oldD (Kernel.cd_R S.C hb m 0) 0).add ((Kernel.cd_connection S.C hb m 0).mul (Kernel.cd_R S.C hb m 0))

theorem oldDerivative_residual_integrand {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) (g : Fin (m+1) → Gh)
    {f : Form X D} (hf : S.TerminalClockLocal f) {w : ℤ → ℝ} (hw : OpenCuts w) :
    oldDerivative (S.integrand m (S.Rpart m) f b g) w + S.oldConnection (S.ext b g) w * S.integrand m (S.Rpart m) f b g w =
      S.integrand m (S.DRpart m) f b g w := by
  let L := S.ext b g
  let F (v : ℤ → ℝ) := Kernel.R S.C (S.lift L) v m 0
  let z := S.C.z (S.lift L) 0 m
  let H := pull (Reidx.shift m) (f (S.col b g))
  let J := mapHom (algebraMap ℝ D)
  have hL := jumps_ext S hb g
  have hT := tame_lift S hL
  have hF : GCD 1 F := (Kernel.cd_R S.C hT m 0).of_le (by simp)
  have hwidth : w 0 ≤ w m := hw.strict.monotone (by positivity)
  have he : S.integrand m (S.Rpart m) f b g w = J (z w • F w) * H w := by
    change J (z w • S.Rpart m L w) * H w = _
    rw [S.Rpart_eq m L hL hw]
  have hEq (i : ℤ) (hi : i < 0) :
      (fun t => S.integrand m (S.Rpart m) f b g (update w i t)) =ᶠ[𝓝 (w i)]
        (fun t => J (z (update w i t) • F (update w i t)) * H w) := by
    by_cases hwide : w 0+2 ≤ w m
    · filter_upwards [hw.perturb i,hf hb m g hw hwide i hi] with t ht hHt
      change J (z (update w i t) • S.Rpart m L (update w i t)) * H (update w i t) = _
      rw [S.Rpart_eq m L hL ht,show H (update w i t) = H w from hHt]
    · filter_upwards [hw.perturb i] with t ht
      have hz : F (update w i t) = 0 := by
        apply Kernel.R_off_of_locally_ordered S.C (S.lift L) (fun a b ha hab hb => ht.strict.monotone hab)
        left
        simp only [Kernel.len,zero_add,update_of_ne (show (m:ℤ) ≠ i by omega),update_of_ne (show (0:ℤ) ≠ i by omega)]
        linarith
      change J (z (update w i t) • S.Rpart m L (update w i t)) * H (update w i t) = _
      rw [S.Rpart_eq m L hL ht,show Kernel.R S.C (S.lift L) (update w i t) m 0 = 0 from hz,hz,smul_zero,_root_.map_zero,zero_mul,zero_mul]
  have hOld : oldDerivative (S.integrand m (S.Rpart m) f b g) w = oldDerivative (fun v => J (z v • F v) * H w) w := by
    ext I
    simp only [oldDerivative,Gr.mk_apply]
    refine Finset.sum_congr rfl fun i hi => congrArg (_ • ·) (EventuallyEq.deriv_eq ?_)
    exact (hEq i (Finset.mem_filter.mp hi).2).mono fun t ht => congrArg (fun a : Gr D => a (I.erase i)) ht
  have hz : CD 1 z := (S.C.cd_z hT 0 m).of_le (by simp)
  have hder := oldDerivative_transport S.C hT m w hwidth hF
  change oldDerivative (fun v => z v • F v) w = _ at hder
  let a := oneForm fun i => if i < 0 then S.C.endpoint (S.lift L) w 0 i else 0
  let dZ := oneForm fun i => if i < 0 then pd i (S.C.logZ (S.lift L) 0 m) w else 0
  have hsum : dZ + a = Kernel.connection S.C (S.lift L) w m 0 := by
    dsimp only [dZ,a,Kernel.connection]
    rw [← oneForm_add]
    apply congrArg oneForm
    funext i
    change (if i < 0 then pd i (S.C.logZ (S.lift L) 0 m) w else 0) +
      (if i < 0 then S.C.endpoint (S.lift L) w 0 i else 0) =
        if i < 0 then S.C.endpoint (S.lift L) w 0 i + pd i (S.C.logZ (S.lift L) 0 (0+m)) w else 0
    simp only [zero_add]
    split_ifs <;> ring
  rw [hOld,he,oldDerivative_mul_const ((hF.smul hz).mapHom _ (continuous_algebraMap ℝ D)),
    oldDerivative_algebraMap _ (hF.smul hz),hder]
  change J (z w • (oldDerivative F w + dZ*F w)) * H w + J a * (J (z w • F w) * H w) =
    J (z w • (oldDerivative F w + Kernel.connection S.C (S.lift L) w m 0 * F w)) * H w
  rw [← mul_assoc (J a),← map_mul, mul_smul_comm]
  rw [← add_mul,← _root_.map_add,← smul_add,add_assoc,← add_mul,hsum]

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

def WRpart (m i : ℕ) : Form X ℝ := concat i (Wpart S i) (S.Rpart (m-i))

theorem WRpart_gcd (m i : ℕ) (L : ℤ → X) (hL : FiniteJumps L) : GCD 0 (S.WRpart m i L) := by
  exact ((gcd1_cut_ev S cutoff_cut i (Ser.w i) (jumps_trunc hL i)).of_le (by norm_num)).mul
    (((gcd0_coeffC S (m-i) (jumps_drop hL i)).neg).pull (Reidx.shift i))

theorem WRpart_eq (m i : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hw : OpenCuts w) (hL : FiniteJumps L) :
    S.WRpart m i L w = Kernel.cut (Kernel.len w 0 i) • (Kernel.W S.C (S.lift L) w i 0 * Kernel.R S.C (S.lift L) w (m-i) i) := by
  change (chiT Kernel.cut i w • S.coeffW i (trunc i L) w) * pull (Reidx.shift i) (S.Rpart (m-i) (drop i L)) w = _
  rw [S.Rpart_shift_eq (m-i) i L hL hw,smul_mul_assoc,S.coeffW_zero_eq i _ hw (tame_lift S (jumps_trunc hL i))]
  rw [W_local S.C hw (tame_lift S (jumps_trunc hL i)) (tame_lift S hL) (M := (i:ℤ))
    (fun k hk => congrArg (S.lift L) (min_eq_left hk)) i _ le_rfl (by simp)]
  simp only [chiT,Kernel.len,zero_add]

theorem residualCoeffForm_odd_eq (m : ℕ) (L : ℤ → X) {w : ℤ → ℝ} (hL : FiniteJumps L) (hw : OpenCuts w) :
    residualCoeffForm S .odd m L w = (-1:ℤ)^m • S.DRpart m L w + ∑ i ∈ Finset.Ioo 0 m, (-1:ℤ)^(m-i) • S.WRpart m i L w := by
  change Kernel.S S.C (S.lift L) w m 0 = _
  rw [Kernel.S]
  congr 1
  simp only [zero_add]
  have hsubset : Finset.Ioo 0 m ⊆ Finset.range (m+1) := fun i hi => Finset.mem_range.mpr (by have := Finset.mem_Ioo.mp hi; omega)
  calc
    _ = ∑ i ∈ Finset.Ioo 0 m, (-1:ℤ)^(m-i) • (Kernel.cut (Kernel.len w 0 i) •
        (Kernel.W S.C (S.lift L) w i 0 * Kernel.R S.C (S.lift L) w (m-i) i)) := by
      symm
      refine Finset.sum_subset hsubset fun i hi hn => ?_
      have hi' := Finset.mem_range.mp hi
      have ho : i = 0 ∨ i = m := by
        by_contra! h
        exact hn (Finset.mem_Ioo.mpr ⟨by omega,by omega⟩)
      rcases ho with rfl | rfl
      · simp [Kernel.W]
      · simp [Kernel.R_zero]
    _ = _ := Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (S.WRpart_eq m i L hw hL).symm

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem oldConnection_eq (L L' : ℤ → X) (w v : ℤ → ℝ)
    (h : S.C.form (S.lift L) 0 w = S.C.form (S.lift L') 0 v) : S.oldConnection L w = S.oldConnection L' v := by
  change mapHom _ (oneForm _) = mapHom _ (oneForm _)
  congr 2
  funext i
  have he := congrArg (fun e : Gr ℝ => e {i}) h
  simp only [Conn.form,oneForm_singleton] at he
  rw [he]

theorem cov_oldConnection {L : ℤ → X} (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) (I : Finset ℤ)
    (hI : ∀ i ∈ I, i < 0) :
    cov (S.oldConnection L) F v I = cov (S.C.liftForm D (S.lift L) 0) F v I := by
  simp only [cov,Gr.add_apply,oldConnection,Conn.liftForm,Conn.form,mapHom_oneForm,oneForm_mul_apply]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [ite_eq_left (hI i hi)]

theorem cov_Rpart_simplex {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) (g : Fin (m+1) → Gh)
    {f : Form X D} (hf : S.TerminalClockLocal f) (hSmooth : ∀ L, FiniteJumps L → GCD 1 (f L))
    {v : ℤ → ℝ} (hv : OpenCuts v) {U : ℝ} (hU : v 0 < U) (hnext : U ≤ v ((m+1:ℕ):ℤ))
    {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0) :
    cov (S.oldConnection b) (simplex U m (S.integrand m (S.Rpart m) f b g)) v I =
      (-1:ℤ)^m • simplex U m (S.integrand m (S.DRpart m) f b g) v I := by
  let F := S.integrand m (S.Rpart m) f b g
  have hext := jumps_ext S hb g
  have hF : GCD 1 F := by
    exact ((GCD.smul ((S.C.cd_z (tame_lift S hext) 0 m).of_le (by simp))
      ((S.Rpart_gcd m _ hext).of_le (by simp))).mapHom _ (continuous_algebraMap ℝ D)).mul
      ((hSmooth _ (jumps_col S hb g)).pull _)
  have hca (w : ℤ → ℝ) (hw : Chain m v w) (hs : ∀ i : ℕ, i < m → w i < w ((i+1:ℕ):ℤ)) :
      S.oldConnection (S.ext b g) w = S.oldConnection b v :=
    S.oldConnection_eq _ _ _ _ (form_ext_chain S hb g hv hw hs)
  have hbase : S.oldConnection (S.ext b g) v = S.oldConnection b v :=
    hca v ⟨fun _ _ => rfl,fun _ _ => hv.strict.monotone (by omega)⟩ (fun _ _ => hv.strict (by omega))
  let c (i : ℤ) := algebraMap ℝ D (if i < 0 then S.C.endpoint (S.lift b) v 0 i else 0)
  have hc : ∀ i, 0 < i → c i = 0 := by intro i hi; simp [c,hi.not_gt]
  have hcv : S.oldConnection b v = oneForm c := mapHom_oneForm _ _
  change cov (S.oldConnection b) (simplex U m F) v I = _
  have hcov : cov (S.oldConnection b) (simplex U m F) v I = cov (S.oldConnection (S.ext b g)) (simplex U m F) v I := by
    simp only [cov,hbase]
  rw [hcov,oldCov_simplex hU hI m F _ hF ((S.oldConnection_gcd _ hext).of_le (by simp)) c hc (hbase.trans hcv)
    (fun w hw hs _ => (hca w hw hs).trans hcv)]
  congr 1
  change (-1:ℤ)^(m*I.card) • simplexRaw U m _ v I = (-1:ℤ)^(m*I.card) • simplexRaw U m _ v I
  congr 1
  refine simplexRaw_congr_strict hU (fun i hi => (hI i hi).le) m _ _ fun w K hw hs hWU _ => ?_
  exact congrArg (fun a : Gr D => a K) (S.oldDerivative_residual_integrand hb m g hf (openCuts_strict_chain hv hw hs hWU hnext))

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] (S : Setting G X Gh D)

theorem cov_T_Rpart (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    {f : Form X D} (hf : S.TerminalClockLocal f) (hSmooth : ∀ L, FiniteJumps L → GCD 1 (f L))
    {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0+9 ≤ v ((m+1:ℕ):ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0)
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m+1) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) w K) (update v i t)‖ ≤ M) :
    cov (S.C.liftForm D (S.lift b) 0) (S.T m 9 (S.Rpart m) f b) v I =
      (-1:ℤ)^m • S.T m 9 (S.DRpart m) f b v I := by
  let Φ := Phi S (v 0+9) m (S.Rpart m) f
  let F (w : ℤ → ℝ) := S.W.vint (fun g : Fin (m+1) → Gh => Φ (lab S b g) w)
  have hEq (w : ℤ → ℝ) (hw : w 0 = v 0) : S.T m 9 (S.Rpart m) f b w = F w := by
    simp only [Setting.T,hw,F,Φ,Phi,integrand_eq]
  have hCov : cov (S.C.liftForm D (S.lift b) 0) (S.T m 9 (S.Rpart m) f b) v I = cov (S.oldConnection b) F v I := by
    rw [S.cov_oldConnection F v I hI]
    simp only [cov,Gr.add_apply,hEq v rfl,d_apply]
    congr 1
    refine Finset.sum_congr rfl fun i hi => congrArg (_ • ·) (EventuallyEq.deriv_eq ?_)
    exact Eventually.of_forall fun t => congrArg (fun a : Gr D => a (I.erase i)) (hEq _ (update_of_ne (hI i hi).ne' _ _))
  have hΦ (g : Fin (m+1) → Gh) : GCD 1 (Φ (lab S b g)) := by
    have hJ := jumps_ext S hb g
    have h : GCD 1 (igr S m (S.Rpart m) f (lab S b g)) :=
      ((GCD.smul ((S.C.cd_z (tame_lift S hJ) 0 m).of_le (by simp))
        ((S.Rpart_gcd m _ hJ).of_le (by simp))).mapHom _ (continuous_algebraMap ℝ D)).mul
        ((hSmooth _ (jumps_col S hb g)).pull _)
    intro K
    exact ((gcd1_simplexRaw (v 0+9) m h) K).zsmul _
  have hc : Central (S.oldConnection b v) := central_mapHom _
  rw [hCov, cov_vint_lab S hS hb m Φ (S.oldConnection b) v hΦ hc hBd I]
  change (∫ᵛ g, cov (S.oldConnection b) (Φ (lab S b g)) v I ∂[rowMul; S.W.P (m+1)]) =
    (-1:ℤ)^m • (∫ᵛ g, simplex (v 0+9) m (S.integrand m (S.DRpart m) f b g) v I ∂[rowMul; S.W.P (m+1)])
  simp_rw [← Int.cast_smul_eq_zsmul ℝ,← VectorMeasure.integral_fun_smul,Int.cast_smul_eq_zsmul]
  apply VectorMeasure.integral_congr_ae
  exact ae_of_all _ fun g => S.cov_Rpart_simplex hb m g hf hSmooth hv (by linarith) hnext hI

theorem D_T_Rpart (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    {f : Form X D} (hf : Inp f) (hLocal : S.TerminalClockLocal f) (hSmooth : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hA : Coef m 6 (S.Rpart m)) (hTf : Inp (S.T m 9 (S.Rpart m) f))
    (hT1 : ∀ L, FiniteJumps L → GCD 1 (S.T m 9 (S.Rpart m) f L))
    (hTd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.T m 9 (S.Rpart m) f L w K) w‖ ≤ M)
    {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0+9 ≤ v ((m+1:ℕ):ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0)
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m+1) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) w K) (update v i t)‖ ≤ M) :
    S.D (S.T m 9 (S.Rpart m) f) b v I = (-1:ℤ)^m • S.T m 9 (S.DRpart m) f b v I := by
  have hInv := S.Rpart_inv hS.coset m
  rw [← cov_P S hS hTf hT1 hTd hb hv]
  have hc : cov (S.C.liftForm D (S.lift b) 0) (S.P (S.T m 9 (S.Rpart m) f) b) v I =
      cov (S.C.liftForm D (S.lift b) 0) (S.T m 9 (S.Rpart m) f b) v I := by
    simp only [cov,Gr.add_apply]
    congr 1
    · simp only [d_apply]
      refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (EventuallyEq.deriv_eq ?_)
      filter_upwards [hv.perturb i] with t ht
      exact P_T S hS (by norm_num) (by norm_num) hA hInv hf hb (adm_of_openCuts ht)
        (fun j hj => (hI _ (Finset.erase_subset _ _ hj)).le)
    · exact Gr.mul_congr (fun _ _ => rfl) (fun J hJ => P_T S hS (by norm_num) (by norm_num) hA hInv hf hb (adm_of_openCuts hv)
        (fun j hj => (hI _ (hJ hj)).le))
  rw [hc]
  exact S.cov_T_Rpart hS hb m hLocal hSmooth hv hnext hI hBd

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact

variable {G X Gh D : Type*} [Group G] [TopologicalSpace G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

end Bost.Index.Setting

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact Bost.Index.Concat

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] [Countable X] (S : Setting G X Gh D)

def oddPiece (m : ℕ) : Option ℕ → Form X ℝ
  | none => (-1:ℤ)^m • S.DRpart m
  | some i => (-1:ℤ)^(m-i) • S.WRpart m i

def oddIndices (m : ℕ) : Finset (Option ℕ) := insert none ((Finset.Ioo 0 m).map ⟨some,Option.some_injective _⟩)

omit [Countable X] in
theorem oddPiece_gcd (m : ℕ) (i : Option ℕ) (L : ℤ → X) (hL : FiniteJumps L) : GCD 0 (S.oddPiece m i L) := by
  cases i with
  | none => exact (((S.DRpart_gcd m L hL).of_le (by simp : (0:WithTop ℕ∞) ≤ ∞)).zsmul _)
  | some i => exact (S.WRpart_gcd m i L hL).zsmul _

theorem T_oddPiece (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ) {f : Form X D} (hf : Inp f)
    {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0+9 ≤ v ((m+1:ℕ):ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i ≤ 0)
    (hBound : ∀ i ∈ oddIndices m, ∃ M, ∀ g : Fin (m+1) → Gh,
      ‖simplex (v 0+9) m (S.integrand m (S.oddPiece m i) f b g) v I‖ ≤ M) :
    S.T m 9 (residualCoeffForm S .odd m) f b v I =
      (-1:ℤ)^m • S.T m 9 (S.DRpart m) f b v I +
      ∑ i ∈ Finset.Ioo 0 m, (-1:ℤ)^(m-i) • S.T m 9 (S.WRpart m i) f b v I := by
  have he : ∀ L w, FiniteJumps L → OpenCuts w → residualCoeffForm S .odd m L w = (∑ j ∈ oddIndices m, S.oddPiece m j) L w := by
    intro L w hL hw
    rw [S.residualCoeffForm_odd_eq m L hL hw]
    simp [oddIndices,Finset.sum_insert,Finset.sum_map,oddPiece]
  rw [T_congr_open S m (by norm_num) hb hv hnext hI he,
    T_finset_sum S hS _ _ m 9 hf (fun j _ L hL => S.oddPiece_gcd m j L hL) hb v I hBound]
  have hn : none ∉ (Finset.Ioo 0 m).map (⟨some,Option.some_injective _⟩ : ℕ ↪ Option ℕ) := by simp
  unfold oddIndices
  rw [Finset.sum_insert hn,Finset.sum_map]
  simp only [oddPiece,T_zsmul S,Pi.smul_apply,Gr.smul_apply,Function.Embedding.coeFn_mk]

theorem T_odd_compose (hS : Good S) {b : ℤ → X} (hb : FiniteJumps b) (m : ℕ)
    {f : Form X D} (hf : Inp f) (hLocal : S.TerminalClockLocal f) (hSmooth : ∀ L, FiniteJumps L → GCD 1 (f L))
    (hW : ∀ (i : ℕ) K, ∃ M, ∀ L w, FiniteJumps L → MonoTo i w → ‖Wpart S i L w K‖ ≤ M)
    (hR : ∀ (i : ℕ) K, ∃ M, ∀ L w, FiniteJumps L → MonoTo i w → ‖S.Rpart i L w K‖ ≤ M)
    (hTf : Inp (S.T m 9 (S.Rpart m) f))
    (hT1 : ∀ L, FiniteJumps L → GCD 1 (S.T m 9 (S.Rpart m) f L))
    (hTd : ∀ K i, ∃ M, ∀ L w, FiniteJumps L → MonoTo 0 w → ‖pd i (fun w => S.T m 9 (S.Rpart m) f L w K) w‖ ≤ M)
    {v : ℤ → ℝ} (hv : OpenCuts v) (hnext : v 0+9 ≤ v ((m+1:ℕ):ℤ)) {I : Finset ℤ} (hI : ∀ i ∈ I, i < 0)
    (hBd : ∀ K i, ∃ ε > 0, ∃ M, ∀ (g : Fin (m+1) → Gh) t, t ∈ Metric.ball (v i) ε →
      ‖simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) (update v i t) K‖ ≤ M ∧
      ‖pd i (fun w => simplex (v 0+9) m (S.integrand m (S.Rpart m) f b g) w K) (update v i t)‖ ≤ M)
    (hBound : ∀ i ∈ oddIndices m, ∃ M, ∀ g : Fin (m+1) → Gh,
      ‖simplex (v 0+9) m (S.integrand m (S.oddPiece m i) f b g) v I‖ ≤ M) :
    S.T m 9 (residualCoeffForm S .odd m) f b v I = S.D (S.T m 9 (S.Rpart m) f) b v I +
      ∑ i ∈ Finset.Ioo 0 m, S.T i 9 (Wpart S i) (S.T (m-i) 9 (S.Rpart (m-i)) f) b v I := by
  rw [S.T_oddPiece hS hb m hf hv hnext (fun i hi => (hI i hi).le) hBound,
    ← S.D_T_Rpart hS hb m hf hLocal hSmooth (S.Rpart_coef m (hR m)) hTf hT1 hTd hv hnext hI hBd]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hdecomp : i + (m-i) = m := Nat.add_sub_of_le (Finset.mem_Ioo.mp hi).2.le
  have h := S.T_cutW_T_residual hS cutoff_cut i (m-i) (hW i) (hR (m-i)) hf hb hv
    (by rw [hdecomp]; exact hnext) (fun i hi => (hI i hi).le)
  rw [hdecomp] at h
  exact h.symm

end Bost.Index.Setting
