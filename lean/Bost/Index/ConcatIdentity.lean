module

public import Bost.Index.ConcatBounds

@[expose] public section

noncomputable section
open Function Set MeasureTheory

namespace Bost.Index.Concat

open Bost.An Bost.An.Gr Bost.Index Bost.LocallyCompact

section Algebra

variable {𝒟 : Type*} [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟]

theorem tw_mapHom_smul (k : ℕ) (r : ℝ) (X0 : Gr ℝ) :
    tw k (mapHom (algebraMap ℝ 𝒟) (r • X0)) = mapHom (algebraMap ℝ 𝒟) (r • tw k X0) := by
  ext J
  simp only [tw, Gr.mk_apply, mapHom_apply, Gr.smul_apply]
  rw [smul_comm r ((-1 : ℤ) ^ (k * J.card)) (X0 J), map_zsmul]

theorem pull_mapHom_smul (m : ℤ) (s : (ℤ → ℝ) → ℝ) (P : (ℤ → ℝ) → Gr ℝ) (w : ℤ → ℝ) :
    pull (Reidx.shift m) (fun w' => mapHom (algebraMap ℝ 𝒟) (s w' • P w')) w =
      mapHom (algebraMap ℝ 𝒟) (s (w ∘ Reidx.shift m) • pull (Reidx.shift m) P w) := by
  rw [← pull_shift_smul]
  simp only [pull, push_mapHom]

theorem mapHom_smul_mul (r1 r2 : ℝ) (X1 X2 : Gr ℝ) (Q : Gr 𝒟) :
    mapHom (algebraMap ℝ 𝒟) (r1 • X1) * (mapHom (algebraMap ℝ 𝒟) (r2 • X2) * Q) =
      mapHom (algebraMap ℝ 𝒟) ((r1 * r2) • (X1 * X2)) * Q := by
  rw [← mul_assoc, ← map_mul, smul_mul_smul_comm]

end Algebra

section Identity

variable {G : Type*} [Group G] {X : Type*} {Gh 𝒟 : Type*} [MulAction G X] [Monoid Gh]
  [MeasurableSpace Gh] [NormedRing 𝒟] [NormedAlgebra ℝ 𝒟] [CompleteSpace 𝒟]
  (S : Setting G X Gh 𝒟)

theorem norm_concat_le {m k : ℕ} {a a' : Setting.Form X ℝ} {Ma Ma' : Finset ℤ → ℝ}
    (hMa : ∀ J L w, FiniteJumps L → MonoTo m w → ‖a L w J‖ ≤ Ma J)
    (hMa' : ∀ J L w, FiniteJumps L → MonoTo k w → ‖a' L w J‖ ≤ Ma' J)
    {L : ℤ → X} (hL : FiniteJumps L) {w : ℤ → ℝ} (hw : MonoTo ((m + k : ℕ) : ℤ) w)
    (J1 : Finset ℤ) :
    ‖concat m (twist k a) a' L w J1‖ ≤
      ∑ J2 ∈ J1.powerset, Ma J2 * Ma' ((J1 \ J2).image (· - (m : ℤ))) := by
  refine (norm_mul_apply_le _ _ J1).trans (Finset.sum_le_sum fun J2 _ => ?_)
  simp only [twist]
  rw [norm_tw, pull, push_shift_apply]
  have h1 := hMa J2 _ w (jumps_trunc hL m) (hw.mono (by push_cast; omega))
  exact mul_le_mul h1 (hMa' _ _ _ (jumps_drop hL m)
    ((hw.comp_shift m).mono (by push_cast; omega))) (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem P_cast {n₁ n₂ : ℕ} (h : n₂ = n₁) (E : Set (Fin n₂ → Gh)) :
    S.W.P n₁ ((fun g : Fin n₁ → Gh => g ∘ Fin.cast h) ⁻¹' E) = S.W.P n₂ E := by
  subst h
  rfl

theorem P_mrg (m k : ℕ) (E : Set (Fin (m + k + 1) → Gh)) (hE : MeasurableSet E) :
    S.W.P ((m + 1) + (k + 1)) (mrg m k ⁻¹' E) = S.W.P (m + k + 1) E := by
  rw [← S.W.merge (m + k) ⟨m, by omega⟩ E hE]
  exact P_cast S (n₁ := (m + 1) + (k + 1)) (n₂ := m + k + 2) (by omega)
    (mergeAt (⟨m, by omega⟩ : Fin (m + k + 1)) ⁻¹' E)

variable {m k : ℕ} {B0 B0' : ℝ} {a a' : Setting.Form X ℝ} {f : Setting.Form X 𝒟}

theorem igr_mrg (hC : S.C.RespectsCosetLabels S.o) (ha : Coef m B0 a) (ha' : Coef k B0' a')
    (hinv : InvCoef (G := G) a') (hf : Inp f) {b : ℤ → X} (hb : FiniteJumps b)
    (gg : Fin ((m + 1) + (k + 1)) → Gh) {w : ℤ → ℝ} (hw : MonoTo ((m + k : ℕ) : ℤ) w)
    (hp : ∃ j ≤ 0, w j ≤ w 0 - 1) :
    igr S (m + k) (concat m (twist k a) a') f (lab S b (mrg m k gg)) w =
      tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) *
      pull (Reidx.shift m) (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg))) w := by
  have h1 : a (trunc m (S.ext b (mrg m k gg))) = a (S.ext b (fstL gg)) :=
    ha.lab _ _ fun i hi => by
      simp only [trunc]
      rw [min_eq_left hi, ext_mrg_low S b gg hi]
  have h2 : a' (drop m (S.ext b (mrg m k gg))) = a' (S.ext (S.col b (fstL gg)) (sndL gg)) := by
    rw [← hinv (S.ext (S.col b (fstL gg)) (sndL gg)) (jumps_ext S (jumps_col S hb _) _) (S.W.total (fstL gg))]
    exact ha'.lab _ _ fun i hi => by
      simp only [drop]
      exact ext_drop S b gg hi
  have h3 : f (S.col b (mrg m k gg)) = f (S.col (S.col b (fstL gg)) (sndL gg)) :=
    hf.lab _ _ fun i hi => col_mrg S b gg hi
  have h4 := z_mrg S hC hb gg hw hp
  unfold igr
  simp only [lab, concat, twist, h1, h2, h3, h4]
  rw [pull_shift_mul, pull_mapHom_smul, tw_mapHom_smul, mapHom_smul_mul,
    show ((m + k : ℕ) : ℤ) = (m : ℤ) + (k : ℤ) by push_cast; ring, ← pull_shift_pull]

variable [Countable X]

omit [Countable X] in
theorem simplex_mrg (hC : S.C.RespectsCosetLabels S.o) (ha : Coef m B0 a) (hpa : Past m a)
    (ha' : Coef k B0' a') (hinv : InvCoef (G := G) a') (hf : Inp f) {b : ℤ → X}
    (hb : FiniteJumps b) {v : ℤ → ℝ} (hv : Adm v) {U : ℝ} (hU : v 0 ≤ U) {I : Finset ℤ}
    (hI : ∀ i ∈ I, i ≤ 0) (gg : Fin ((m + 1) + (k + 1)) → Gh) :
    simplex U m (igr S m a (fun _ => Phi S U k a' f (lab S (S.col b (fstL gg)) (sndL gg)))
      (lab S b (fstL gg))) v I =
    (-1 : ℤ) ^ (k * m) •
      simplex U (m + k) (igr S (m + k) (concat m (twist k a) a') f (lab S b (mrg m k gg))) v I := by
  have hext : FiniteJumps (S.ext b (fstL gg)) := jumps_ext S hb _
  have hc : FiniteJumps (S.col b (fstL gg)) := jumps_col S hb _
  have hG : GCD 0 (pull (Reidx.shift m) (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg)))) :=
    (gcd_igr S k (jumps_ext S hc _) (ha'.cont _ (jumps_ext S hc _))
      (hf.cont _ (jumps_col S hc _))).pull _
  have hX : ∀ w w' : ℤ → ℝ, (∀ i ≤ (m : ℤ), w i = w' i) →
      tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) =
      tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w' • a (S.ext b (fstL gg)) w')) :=
    fun w w' h => by rw [z_past S b _ h, hpa.past _ hext w w' h]
  have hdeg : ∀ (w : ℤ → ℝ) J, (∃ x ∈ J, (m : ℤ) < x) →
      tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) J = 0 :=
    fun w J h => by
      simp only [tw, Gr.mk_apply, mapHom_apply, Gr.smul_apply, hpa.deg _ hext w J h, smul_zero,
        map_zero]
  have e1 : igr S m a (fun _ => Phi S U k a' f (lab S (S.col b (fstL gg)) (sndL gg)))
      (lab S b (fstL gg)) = fun w => tw k (tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) *
        pull (Reidx.shift m) (simplexRaw U k
          (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg)))) w) := by
    funext w
    show _ * pull (Reidx.shift m) (fun w' => tw k (simplexRaw U k
      (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg))) w')) w = _
    rw [pull_tw, mul_tw]
    rfl
  have e2 : (fun w => tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) *
        pull (Reidx.shift m) (simplexRaw U k
          (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg)))) w) =
      tail U m k (fun w => tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) *
        pull (Reidx.shift m) (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg))) w) := by
    rw [← tail_pull_shift]
    exact (tail_mul_left U hX hdeg k _ hG).symm
  have e3 : simplexRaw U (m + k) (fun w => tw k (mapHom (algebraMap ℝ 𝒟)
        (S.C.z (S.lift (S.ext b (fstL gg))) 0 m w • a (S.ext b (fstL gg)) w)) *
        pull (Reidx.shift m) (igr S k a' f (lab S (S.col b (fstL gg)) (sndL gg))) w) v =
      simplexRaw U (m + k) (igr S (m + k) (concat m (twist k a) a') f
        (lab S b (mrg m k gg))) v :=
    simplexRaw_congr_top hU le_rfl le_rfl (m + k) _ _
      (fun w hw _ => (igr_mrg S hC ha ha' hinv hf hb gg (Chain.monoTo hw hv.1)
        (Chain.past hw hv.2)).symm)
      (fun _ _ h1 h2 => absurd h2 (not_le.2 h1)) (fun _ _ h1 h2 => absurd h2 (not_le.2 h1))
  rw [e1]
  simp only [simplex, Gr.mk_apply]
  rw [simplexRaw_tw hI, e2, ← simplexRaw_add, e3, smul_smul, smul_smul, ← pow_add, ← pow_add]
  congr 2
  ring

omit [Countable X] in
theorem T_reduce {B B' B'' : ℝ} (h0 : 0 ≤ B0) (h0' : 0 ≤ B0') (hB : B0 ≤ B) (hB' : B0' ≤ B')
    (hB'' : B0 + B0' ≤ B'') (ha : Coef m B0 a) (ha' : Coef k B0' a') (b : ℤ → X) (v : ℤ → ℝ) (hv : Adm v) :
    S.T m B a (S.T k B' a' f) b v =
      S.W.vint fun g : Fin (m + 1) → Gh => simplex (v 0 + B'') m
        (igr S m a (Tin S (v 0 + B'') k a' f) (lab S b g)) v := by
  rw [S.T_congr_top m (β := B0) h0 hB (by linarith) a _ b v fun g w hw hβ => by
    rw [integrand_eq]
    simp only [igr, lab, ha.supp _ w (Chain.monoTo hw hv.1) (by rw [Chain.zero_eq hw]; linarith), smul_zero, map_zero,
      zero_mul]]
  show S.W.vint (fun g : Fin (m + 1) → Gh =>
    simplex (v 0 + B'') m (S.integrand m a (S.T k B' a' f) b g) v) = _
  congr 1
  funext g
  have hSR : simplexRaw (v 0 + B'') m (S.integrand m a (S.T k B' a' f) b g) v =
      simplexRaw (v 0 + B'') m (igr S m a (Tin S (v 0 + B'') k a' f) (lab S b g)) v := by
    refine simplexRaw_congr_top (by linarith) le_rfl le_rfl m _ _ (fun w hw _ => ?_)
      (fun _ _ h1 h2 => absurd h2 (not_le.2 h1)) (fun _ _ h1 h2 => absurd h2 (not_le.2 h1))
    rw [integrand_eq]
    by_cases hz : a (S.ext b g) w = 0
    · simp only [igr, lab, hz, smul_zero, map_zero, zero_mul]
    have hle : w m - w 0 ≤ B0 := not_lt.1 fun h => hz (ha.supp _ w (Chain.monoTo hw hv.1) h)
    have h0w : w 0 = v 0 := Chain.zero_eq hw
    have hs : (w ∘ Reidx.shift m) 0 = w m := by simp
    have hT : S.T k B' a' f (S.col b g) (w ∘ Reidx.shift m) =
        Tin S (v 0 + B'') k a' f (S.col b g) (w ∘ Reidx.shift m) := by
      unfold Setting.T Tin
      congr 1
      funext g'
      exact simplex_congr_top (β := (w ∘ Reidx.shift m) 0 + B0') (by linarith) (by linarith)
        (by rw [hs]; linarith) k fun w'' hw'' hβ => by
          rw [integrand_eq]
          simp only [igr, lab, ha'.supp _ w'' (Chain.monoTo hw'' (by simpa only [sub_self] using (Chain.monoTo hw hv.1).comp_shift (m:ℤ))) (by rw [Chain.zero_eq hw'']; linarith), smul_zero,
            map_zero, zero_mul]
    simp only [igr, lab, pull, hT]
  simp only [simplex, hSR]

end Identity

end Bost.Index.Concat
