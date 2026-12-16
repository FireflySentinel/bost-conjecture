import Bost.An.Conn.Curvature

/-! # Inserting a zero-length interval in the raw connection -/
open MeasureTheory
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} (L : WordLen H)

theorem Hs_average (d x y : ℝ) : Hs d 1 x y + Hs d (-1) x y = 2 * Hs d 0 x y := by
  let G := fun σ w => psi w * Us d σ (w-x)
  have hi (σ : ℝ) : IntegrableOn (G σ) (Set.Iic y) :=
    ((psi_cont.mul ((Us_cont _ _).comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      psi_supp.mul_right).integrableOn
  have he : (∫ w in Set.Iic y, G 1 w) + (∫ w in Set.Iic y, G (-1) w) =
      2 * ∫ w in Set.Iic y, G 0 w := by
    rw [← integral_add (hi 1) (hi (-1)), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w => by simp only [G, Us]; ring)
  unfold Hs
  unfold G at he
  linarith

def rawTerm (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i m : ℤ) : ℝ :=
  K0J L r b i m * Hs d ((m-i).sign : ℝ) (v i-s) (v m-s)

theorem rawTerm_fin (hb : Tame b) (r d : ℝ) (v : ℤ → ℝ) (s : ℝ) (i : ℤ) :
    (Function.support (rawTerm L r d v b s i)).Finite := raw_finite L hb r i _

theorem raw_eq (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) :
    raw L r d v b s i = -(1/2) * psi (v i-s) * ∑ᶠ m, rawTerm L r d v b s i m := rfl

theorem raw_face_away (hb : Tame b) (r d : ℝ) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H)
    (i : ℤ) (hi : i < k-1 ∨ k < i) :
    raw L r d (insV k v) (insB k c b) s i = raw L r d v b s (if i < k then i else i-1) := by
  let j := if i < k then i else i-1
  have hv : insV k v i = v j := by simp [j, insV, apply_ite v]
  have hx : insB k c b i = b j := by
    rcases hi with h|h
    · simp [j, insB_lt c b (show i < k by omega), show i < k by omega]
    · simp [j, insB_gt c b h, h.not_gt]
  have hy : insB k c b (i+1) = b (j+1) := by
    rcases hi with h|h
    · simp [j, insB_lt c b (show i+1 < k by omega), show i < k by omega]
    · simp [j, insB_gt c b (show k < i+1 by omega), h.not_gt]
  have hs (m : ℤ) (hm : m < k-1) : (m-i).sign = (m-j).sign := by
    rcases hi with h|h
    · simp [j, show i < k by omega]
    · simp only [j, ite_eq_right h.not_gt]
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
  have ht (m : ℤ) (hm : k < m) : (m-i).sign = (m-1-j).sign := by
    rcases hi with h|h
    · simp only [j, ite_eq_left (show i < k by omega)]
      rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
    · simp only [j, ite_eq_right h.not_gt, sub_sub_sub_cancel_right]
  have hk : (k-1-i).sign = (k-1-j).sign ∧ (k-i).sign = (k-1-j).sign := by
    rcases hi with h|h
    · simp only [j, ite_eq_left (show i < k by omega)]
      rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega)]
      trivial
    · simp only [j, ite_eq_right h.not_gt, sub_sub_sub_cancel_right]
      rw [Int.sign_eq_neg_one_of_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega)]
      trivial
  rw [raw_eq, raw_eq, hv]
  congr 1
  refine finsum_ins k (rawTerm_fin L (hb.ins k c) _ _ _ _ _) (fun m hm => ?_) ?_ (fun m hm => ?_)
  · simp only [rawTerm, K0J, hx, hy, hv, hs m hm, insV_lt v (show m < k by omega),
      insB_lt c b (show m < k by omega), insB_lt c b (show m+1 < k by omega)]
    rfl
  · simp only [rawTerm, K0J, hx, hy, hv, hk.1, hk.2, insV_lt v (show k-1 < k by omega),
      insV_ge v le_rfl, insB_lt c b (show k-1 < k by omega), sub_add_cancel,
      insB_eq, insB_gt c b (show k < k+1 by omega), add_sub_cancel_right]
    unfold j
    ring
  · simp only [rawTerm, K0J, hx, hy, hv, ht m hm, insV_ge v hm.le,
      insB_gt c b hm, insB_gt c b (show k < m+1 by omega), add_sub_cancel_right, sub_add_cancel]
    rfl

theorem raw_face (hb : Tame b) (r d : ℝ) (v : ℤ → ℝ) (s : ℝ) (k : ℤ) (c : H) :
    raw L r d (insV k v) (insB k c b) s (k-1) + raw L r d (insV k v) (insB k c b) s k =
      raw L r d v b s (k-1) := by
  let B := insB k c b
  let V := insV k v
  let G := rawTerm L r d V B s
  have hf (i : ℤ) : (Function.support (G i)).Finite := rawTerm_fin L (hb.ins k c) _ _ _ _ _
  have he (m : ℤ) : K0J L r B (k-1) m + K0J L r B k m =
      K0 L r (b (k-1)) (B m) - K0 L r (b (k-1)) (B (m+1)) -
      (K0 L r (b k) (B m) - K0 L r (b k) (B (m+1))) := by
    have h₀ : B (k-1) = b (k-1) := insB_lt _ _ (by omega)
    have h₁ : B (k+1) = b k := by rw [show B = insB k c b from rfl, insB_gt c b (show k < k+1 by omega), add_sub_cancel_right]
    simp only [K0J, sub_add_cancel, h₀, h₁]; ring
  have hv : V (k-1) = v (k-1) := insV_lt v (by omega)
  have hv' : V k = v (k-1) := insV_ge v le_rfl
  rw [raw_eq, raw_eq, raw_eq, insV_lt v (by omega), insV_ge v le_rfl, ← mul_add,
    ← finsum_add_distrib (hf _) (hf _)]
  congr 1
  apply finsum_ins k
  · exact (hf _).union (hf _) |>.subset (Function.support_add _ _)
  · intro m hm
    have hm' : V m = v m := insV_lt v (by omega)
    change G (k-1) m + G k m = _
    unfold G rawTerm
    rw [hv, hv', hm', Int.sign_eq_neg_one_of_neg (show m-(k-1) < 0 by omega),
      Int.sign_eq_neg_one_of_neg (show m-k < 0 by omega), ← add_mul, he]
    simp only [B, insB_lt c b (show m < k by omega), insB_lt c b (show m+1 < k by omega),
      K0J, sub_add_cancel]
  · change G (k-1) (k-1) + G k (k-1) + (G (k-1) k + G k k) = _
    have ha : K0J L r B (k-1) (k-1) + K0J L r B k (k-1) +
        (K0J L r B (k-1) k + K0J L r B k k) = K0J L r b (k-1) (k-1) := by
      rw [he, he]
      simp only [B, insB_lt c b (show k-1 < k by omega), sub_add_cancel, insB_eq,
        insB_gt c b (show k < k+1 by omega), add_sub_cancel_right, K0J]
      ring
    unfold G rawTerm
    rw [hv, hv', ← ha, K0J_symm L r B k (k-1)]
    simp only [sub_self, Int.sign_zero, Int.cast_zero,
      Int.sign_eq_neg_one_of_neg (show k-1-k < 0 by omega),
      Int.sign_eq_one_of_pos (show 0 < k-(k-1) by omega), Int.cast_neg, Int.cast_one]
    have hh := Hs_average d (v (k-1)-s) (v (k-1)-s)
    linear_combination K0J L r B (k-1) k * hh
  · intro m hm
    have hm' : V m = v (m-1) := insV_ge v hm.le
    change G (k-1) m + G k m = _
    unfold G rawTerm
    rw [hv, hv', hm', Int.sign_eq_one_of_pos (show 0 < m-(k-1) by omega),
      Int.sign_eq_one_of_pos (show 0 < m-k by omega), ← add_mul, he,
      Int.sign_eq_one_of_pos (show 0 < m-1-(k-1) by omega)]
    simp only [B, insB_gt c b hm, insB_gt c b (show k < m+1 by omega), K0J,
      add_sub_cancel_right, sub_add_cancel]

end Bost.An.Cn
