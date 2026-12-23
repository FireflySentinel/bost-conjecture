module

public import Bost.An.Conn.RawIBP
public import Bost.An.Conn.Telescope

@[expose] public section

open MeasureTheory Set Filter
noncomputable section
namespace Bost.An.Cn
variable {H : Type*} [Group H] {b : ℤ → H} {v : ℤ → ℝ} {d r : ℝ}
  (L : WordLen H)

omit [Group H] in
theorem pair_ev (K : H → H → ℝ) (P Q : H →₀ ℝ) :
    pair K P Q = ev (fun y => ev (K y) Q) P := by
  classical
  let S := P.support ∪ Q.support
  have hp : P.support ⊆ S := Finset.subset_union_left
  have hq : Q.support ⊆ S := Finset.subset_union_right
  rw [pair_fin K _ _ S (fun i hi => Classical.byContradiction fun h => hi (hp (Finsupp.mem_support_iff.mpr h)))
    (fun i hi => Classical.byContradiction fun h => hi (hq (Finsupp.mem_support_iff.mpr h)))]
  change _ = lin (fun y => lin (K y) Q) P
  rw [lin_eq_sum _ hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_eq_sum _ hq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem pair_K0 (hr : 0 < r) {P : H →₀ ℝ} (hp : IsProb P) :
    pair (K0 L r) P P ≤ 0.8 + phi L r P := by
  rw [pair_ev]
  change lin (fun y => lin (K0 L r y) P) P ≤ _
  refine (lin_mono (b := fun _ => 0.8 + phi L r P) hp ?_).trans (lin_const hp _).le
  intro y _
  have he : K0 L r y = fun h => tent r (L.len (h⁻¹ * y)) := funext fun h => K0_symm L r y h
  rw [he]
  exact score_le_phi hr P y

theorem raw_avg (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (r s w : ℝ) :
    let P := avg (cv d heav) v b (s+w)
    avgPair d (rawG L r v b s) w = pair (K0 L r) P P := by
  intro P
  obtain ⟨S,hS⟩ := exists_letters hb
  let Y := fun u => (stepP v b s u : H → ℝ)
  have hs (u : ℝ) (o : H) (ho : o ∉ S) : Y u o = 0 := by
    by_contra h
    exact ho (avg_support hb hS heav v (s+u) (Finsupp.mem_support_iff.mpr h))
  have hy (u : ℝ) (o : H) : |Y u o| ≤ 2 := by
    classical
    obtain ⟨x,hx⟩ := step_letter hb hv s u
    unfold Y
    rw [← ev_coords,hx]
    split <;> norm_num
  have he : (P : H → ℝ) = fun o => ∫ u, Y u o ∂moll d w :=
    funext (moll_avg hd hb heav_dist v s w)
  rw [he,← moll_pair (K0 L r) Y hd w hs (step_coord hb v s) hy]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [Y,pair_ev,rawG])

theorem raw_ibp (hr : 0 < r) (hd : 0 < d) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    let G := rawG L r v b s
    (∑ᶠ i, raw L r d v b s i) = wint (fun u => G (u,u)) - (∫ z, cross d G z)
      - 1/4 * ∫ z, edgeSymm d G z := by
  intro G
  have hi : Integrable (edge d G) := by
    have h := (edge_int hd (continuous_const (y := (1:ℝ)))).mul_bdd (c := 4)
      (rawG_meas L hb r v s).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact rawG_abs L hb hv r s z)
    unfold G edge
    simpa only [edge,mul_one] using h
  have hs (z : ℝ × ℝ) : G z.swap = G z := rawG_symm L hb hv r s z
  have he : edgeSymm d G = fun z => edge d G z + edge d G z.swap := by
    funext z
    unfold edgeSymm edge
    rw [hs, Prod.fst_swap, Prod.snd_swap, ← neg_sub z.2 z.1, U_odd]
    ring
  have he' : (∫ z, edgeSymm d G z) = 2 * ∫ z, edge d G z := by
    rw [Measure.volume_eq_prod] at hi ⊢
    have hj : Integrable (fun z => edge d G z.swap) ((volume : Measure ℝ).prod volume) := hi.swap
    rw [he,integral_add hi hj,integral_prod_swap (edge d G),two_mul]
  rw [he']
  unfold G wint
  simp only [rawG_diag L hr hb hv,mul_one]
  linarith only [raw_ibp_integral L hr hd hb hv s]

theorem cv_const (hd : 0 < d) (x w : ℝ) : cv d (fun _ => x) w = x := by
  rw [cv,integral_mul_const,mo_int hd,one_mul]

theorem raw_gain (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ 1) (hb : Tame b)
    (hv : Monotone v) (s : ℝ) :
    wint (fun _ => 1/5) - wint (potential L r (cv d heav) v b s) - 152 * CW ^ 2 * d ^ 2 ≤
      ∑ᶠ i, raw L r d v b s i := by
  have h : (fun u => rawG L r v b s (u,u)) = fun _ => 1 := funext (rawG_diag L hr hb hv s)
  have hgain := covariance_lower (W := ∑ᶠ i, raw L r d v b s i) hd hd' (rawG_meas L hb r v s) (rawG_abs L hb hv r s)
    (by rw [h]; exact continuous_const) (ε := 0) le_rfl (continuous_const (y := (1:ℝ)/5))
    (by intro u; norm_num) (potential_cont (L := L) hr (cv_smooth hd heav_dist.locInt) hb v s)
  simp only [sub_zero] at hgain
  refine hgain ?_ (raw_ibp L hr hd hb hv s)
  intro w
  rw [h,cv_const hd,cv_const hd,raw_avg L hd hb hv]
  unfold potential
  linarith [pair_K0 L hr (avg_prob hb (heav_dist.cv hd) hv (s+w))]

variable {L : WordLen H} {f : Fix} {p : Par L f} {n : ℕ}

theorem Par.Adm.work_lower (hn : p.Adm n) (hb : Tame b) (hv : Monotone v) (s : ℝ) :
    p.loss n v b s - (60 * f.εs + 304 * CW ^ 2 * f.δs ^ 2) ≤ p.lagWork n v b s := by
  apply hn.work_of_raw hb hv s
  have hR : (0:ℝ) < p.R := by exact_mod_cast (show 0 < p.R by have := p.R_ge; omega)
  have hd : p.dl n 0 ≤ 1 := by linarith [hn.dl_le (Nat.zero_le _), f.δs_le]
  unfold pot
  rw [show rad p.R f.J 0 = p.R by simp [rad]]
  exact raw_gain L hR (hn.dl_pos 0) hd hb hv s

end Bost.An.Cn
