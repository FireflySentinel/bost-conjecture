import Bost.An.Conn.Step

/-! # Integration by parts for the raw lag pairing -/
open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type} [Group H] {b : ℤ → H} {v : ℤ → ℝ} {d r : ℝ} {T : Finset ℤ}
  (L : WordLen H)

def jumpRead (r d : ℝ) (v : ℤ → ℝ) (b : ℤ → H) (s : ℝ) (i : ℤ) (w : ℝ) :=
  psi (v i-s) * (jumpLag d (v i-s) w * ev (testJump L r b i) (stepP v b s w))

theorem raw_ibp_slice (hr : 0 < r) (hb : Tame b) (hv : Monotone v) (d s : ℝ)
    (hT : ∀ i, b i ≠ b (i+1) → i ∈ T) {w : ℝ} (hw : ∀ i ∈ T, w ≠ v i-s) :
    let G := rawG L r v b s
    (∫ u, edge d G (u,w) + 2 * cross d G (u,w)) =
      2 * psi w ^ 2 + ∑ i ∈ T, jumpRead L r d v b s i w := by
  intro G
  let φ := fun y => ev (K0 L r y) (stepP v b s w)
  let c := fun i => φ (b i) - φ (b (i+1))
  have he (u : ℝ) : G (u,w) = φ (bL b) - ∑ i ∈ T, heav (u-(v i-s)) * c i :=
    step_eval hb hT φ v s u
  have hi (u : ℝ) : edge d G (u,w) + 2 * cross d G (u,w) = psi w * (density d w u * G (u,w)) := by
    unfold edge cross density rhoD
    dsimp only
    ring
  have hj (i : ℤ) : c i = ev (testJump L r b i) (stepP v b s w) := by
    obtain ⟨x,hx⟩ := step_letter hb hv s w
    simp only [c,φ,hx,testJump]
  simp_rw [hi,he]
  rw [integral_const_mul, density_ibp d w T (fun i => v i-s) c (φ (bL b)) hw,
    ← he w,show G (w,w) = 1 from rawG_diag L hr hb hv s w, mul_add,Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by rw [hj]; unfold jumpRead jumpLag; ring

theorem raw_ibp_integral (hr : 0 < r) (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    let G := rawG L r v b s
    (∫ z, edge d G z) + 2 * (∫ z, cross d G z) =
      2 * (∫ w, psi w ^ 2) - 2 * ∑ᶠ i, raw L r d v b s i := by
  intro G
  let T := Set.Finite.toFinset (show {m | b m ≠ b (m+1)}.Finite from hb)
  have hT : ∀ m, b m ≠ b (m+1) → m ∈ T := fun m hm => by simp [T,hm]
  have hg := rawG_meas L hb r v s
  have hG := rawG_abs L hb hv r s
  have hi : Integrable (edge d G) := by
    have h := (edge_int hd (continuous_const (y := (1:ℝ)))).mul_bdd (c := 4)
      hg.aestronglyMeasurable (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hG z)
    unfold G edge
    simpa only [edge,mul_one] using h
  have hk : Integrable (cross d G) := cross_int_bdd hg hG
  have hf : Integrable (fun z => edge d G z + 2 * cross d G z) := hi.add (hk.const_mul _)
  have ht : ∀ᵐ w : ℝ, ∀ i ∈ T, w ≠ v i-s := by
    filter_upwards [ae_all_iff.mpr (fun i : ℤ => show ∀ᵐ w : ℝ, w ≠ v i-s by simp [ae_iff])]
      with w hw i _
    exact hw i
  have hw : Integrable (fun w => 2 * psi w ^ 2) :=
    (show Integrable (fun w => psi w ^ 2) by simpa using win_int (continuous_const (y := (1:ℝ)))).const_mul _
  have hj (i : ℤ) : Integrable (jumpRead L r d v b s i) :=
    (step_lag_int hd hb hT (testJump L r b i) v s (v i-s)).1.const_mul _
  have ha : (∫ z, edge d G z + 2 * cross d G z) =
      ∫ w, 2 * psi w ^ 2 + ∑ i ∈ T, jumpRead L r d v b s i w := by
    rw [Measure.volume_eq_prod] at hf ⊢
    rw [integral_prod_symm _ hf]
    exact integral_congr_ae (ht.mono fun w h => raw_ibp_slice L hr hb hv d s hT h)
  rw [← integral_const_mul, ← integral_add hi (hk.const_mul _),ha,
    integral_add hw (integrable_finsetSum _ (fun i _ => hj i)),
    integral_finsetSum _ (fun i _ => hj i),integral_const_mul,
    finsum_eq_sum_of_support_subset _ (s := T)]
  · rw [sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold jumpRead
    rw [integral_const_mul,raw_integral L r hd hb hv]
    ring
  · intro i hi
    exact hT i fun h => hi (by simp [raw,K0J,h])

end Bost.An.Cn
