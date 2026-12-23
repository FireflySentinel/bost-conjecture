module

public import Bost.Amenable.HigsonKasparovQuasiUnit
public import Bost.LocallyCompact.CStarUnitizationAction
public import Bost.Analytic.CStarSqrtUniform
public import Bost.Analytic.CStarSqrtCommutator
public import Bost.Amenable.HigsonKasparovDamping

@[expose] public section

noncomputable section
open Set Filter Topology
open scoped CStarAlgebra

namespace Bost.Amenable.HigsonKasparov.ProperExtension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [LocallyCompactSpace G]

section Order

variable {Q : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
  (α : IsometricAction ℂ G Q) [α.PreservesStar]

omit [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [LocallyCompactSpace G] in
theorem action_sqrt (g : G) {e : Q} (he : 0 ≤ e) : α g (CFC.sqrt e) = CFC.sqrt (α g e) := by
  have hs : 0 ≤ α g (CFC.sqrt e) := by
    obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (CFC.sqrt_nonneg e)
    rw [hy, map_mul, IsometricAction.PreservesStar.map_star (α := α)]
    exact star_mul_self_nonneg _
  have h : α g (CFC.sqrt e) * α g (CFC.sqrt e) = α g e := by
    rw [← map_mul, CFC.sqrt_mul_sqrt_self e he]
  rw [← h, CFC.sqrt_mul_self _ hs]

theorem norm_sub_sqrt_mul_le {e x : Q} (he : 0 ≤ e) (he1 : e ≤ 1) :
    ‖x - CFC.sqrt e * x‖ ^ 2 ≤ ‖x‖ * ‖x - e * x‖ := by
  set s := CFC.sqrt e with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg _
  have hs1 : s ≤ 1 := by simpa only [hsdef, CFC.sqrt_one] using CFC.sqrt_le_sqrt e 1 he1
  have hss : s * s = e := CFC.sqrt_mul_sqrt_self e he
  have hsa : star s = s := (IsSelfAdjoint.of_nonneg hs0).star_eq
  have h2 : s * s ≤ s := by
    have h := star_left_conjugate_le_conjugate hs1 (CFC.sqrt s)
    have hr : star (CFC.sqrt s) = CFC.sqrt s :=
      (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
    have ht := CFC.sqrt_mul_sqrt_self s hs0
    set t := CFC.sqrt s with htdef
    rw [hr, mul_one, ht] at h
    calc s * s = t * s * t := by
          rw [← ht]
          simp only [mul_assoc]
      _ ≤ s := h
  have h3 : (1 - s) * (1 - s) ≤ 1 - e := by
    have h4 : 1 - e - (1 - s) * (1 - s) = (s - s * s) + (s - s * s) := by
      rw [← hss]
      noncomm_ring
    rw [← sub_nonneg, h4]
    exact add_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h2)
  have h5 : star (x - s * x) * (x - s * x) ≤ star x * (1 - e) * x := by
    have h6 : x - s * x = (1 - s) * x := by rw [sub_mul, one_mul]
    have h7 : star (1 - s) = 1 - s := by rw [star_sub, star_one, hsa]
    rw [h6, star_mul, h7]
    calc star x * (1 - s) * ((1 - s) * x) = star x * ((1 - s) * (1 - s)) * x := by
          simp only [mul_assoc]
      _ ≤ star x * (1 - e) * x := star_left_conjugate_le_conjugate h3 x
  have h8 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h5 (star_mul_self_nonneg _)
  rw [CStarRing.norm_star_mul_self, ← pow_two] at h8
  refine h8.trans ?_
  have h9 : star x * (1 - e) * x = star x * (x - e * x) := by
    rw [mul_assoc, sub_mul, one_mul]
  rw [h9]
  exact (norm_mul_le _ _).trans_eq (by rw [norm_star])

end Order

theorem map_eq_one_of_square {Q R : Type*} [CStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]
    [CStarAlgebra R] (π : Q →⋆ₐ[ℂ] R) {q : Q} (hq : 0 ≤ q) (h : π q * π q = 1) : π q = 1 := by
  let : PartialOrder R := CStarAlgebra.spectralOrder _
  let : StarOrderedRing R := CStarAlgebra.spectralOrderedRing _
  have h0 : 0 ≤ π q := by
    obtain ⟨r, hr⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hq
    rw [hr, map_mul, map_star]
    exact star_mul_self_nonneg _
  calc π q = CFC.sqrt (π q * π q) := (CFC.sqrt_mul_self (π q) h0).symm
    _ = 1 := by
      rw [h]
      exact CFC.sqrt_one

theorem exists_quasiInvariantRoot {A : Type*} [NonUnitalCStarAlgebra A]
    (α : IsometricAction ℂ G A) [α.StronglyContinuous] [α.PreservesStar] (W : Finset A)
    {K : Set G} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : A, star w = w ∧ ‖w‖ ≤ 1 ∧ (∀ g ∈ K, ‖α g w - w‖ < ε) ∧
      ∀ x ∈ W, ‖x - w * x‖ < ε ∧ ‖x - x * w‖ < ε := by
  classical
  let U := Unitization ℂ A
  let : PartialOrder U := CStarAlgebra.spectralOrder _
  let : StarOrderedRing U := CStarAlgebra.spectralOrderedRing _
  let β := α.cstarUnitization
  let J := unitizationIdeal A
  have hI (x : U) : x ∈ J.ideal ↔ x.fst = 0 := mem_unitizationIdeal A x
  have hJ (g : G) (a : U) (ha : a ∈ J.ideal) : β g a ∈ J.ideal := by
    refine (hI _).mpr ?_
    change (α.cstarUnitization g a).fst = 0
    rw [α.cstarUnitization_apply]
    exact (hI a).mp ha
  obtain ⟨δ, hδ, hsq⟩ := Bost.Analytic.exists_sqrt_sub_sqrt_bound (D := U) hε
  let S : ℝ := 1 + ∑ x ∈ W, (‖x‖ + ‖star x‖)
  have hS : 0 < S := by
    have : 0 ≤ ∑ x ∈ W, (‖x‖ + ‖star x‖) := Finset.sum_nonneg fun _ _ => by positivity
    change 0 < 1 + _
    linarith
  let η := min δ (ε ^ 2 / S)
  have hη : 0 < η := lt_min hδ (div_pos (pow_pos hε 2) hS)
  let W' : Finset U := (W ∪ W.image star).image (Unitization.inr : A → U)
  obtain ⟨e, heJ, he0, hen, hinv, _, happ⟩ := exists_quasiInvariantUnit β J hJ ∅ W'
    (fun x hx => by
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hI _).mpr (Unitization.fst_inr _ _)) hK hη
  have he1 : e ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he0).mp hen
  set s := CFC.sqrt e with hsdef
  have hs0 : 0 ≤ s := CFC.sqrt_nonneg _
  have hs1 : s ≤ 1 := by simpa only [hsdef, CFC.sqrt_one] using CFC.sqrt_le_sqrt e 1 he1
  have hss : s * s = e := CFC.sqrt_mul_sqrt_self e he0
  have hfst : s.fst = 0 := by
    have h : s.fst * s.fst = 0 := by rw [← Unitization.fst_mul, hss]; exact (hI e).mp heJ
    exact mul_self_eq_zero.mp h
  have hsw : ((s.snd : A) : U) = s := Unitization.ext (by rw [Unitization.fst_inr, hfst]) rfl
  have hsa : star s = s := (IsSelfAdjoint.of_nonneg hs0).star_eq
  have hbound (x : A) (hx : x ∈ W ∪ W.image star) (hxS : ‖x‖ ≤ S) : ‖x - s.snd * x‖ < ε := by
    have h1 := happ (x : U) (Finset.mem_image_of_mem _ hx)
    have h2 := norm_sub_sqrt_mul_le (x := (x : U)) he0 he1
    rw [← hsdef, Unitization.norm_inr] at h2
    have h3 : ‖x‖ * ‖(x : U) - e * (x : U)‖ < ε ^ 2 := by
      refine (mul_le_mul hxS (h1.le.trans (min_le_right _ _)) (norm_nonneg _) hS.le).trans_eq
        (mul_div_cancel₀ _ hS.ne') |>.lt_of_ne ?_
      intro heq
      have h4 : ‖x‖ * ‖(x : U) - e * (x : U)‖ ≤ ‖x‖ * η * 1 := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left h1.le (norm_nonneg _)
      rcases eq_or_lt_of_le (norm_nonneg x) with h5 | h5
      · rw [← h5, zero_mul] at heq
        exact (pow_pos hε 2).ne heq
      have h6 : ‖x‖ * ‖(x : U) - e * (x : U)‖ < S * η :=
        (mul_lt_mul_of_pos_left h1 h5).trans_le (mul_le_mul_of_nonneg_right hxS hη.le)
      have h7 : S * η ≤ ε ^ 2 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hS.le).trans_eq
          (mul_div_cancel₀ _ hS.ne')
      exact absurd heq (h6.trans_le h7).ne
    have h8 : ‖(x : U) - s * (x : U)‖ = ‖x - s.snd * x‖ := by
      conv_lhs => rw [← hsw]
      rw [← Unitization.inr_mul, ← Unitization.inr_sub, Unitization.norm_inr]
    rw [h8] at h2
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (h2.trans_lt h3)
  have hmem (x : A) (hx : x ∈ W) : ‖x‖ ≤ S ∧ ‖star x‖ ≤ S := by
    have h := Finset.single_le_sum (f := fun x : A => ‖x‖ + ‖star x‖)
      (fun _ _ => by positivity) hx
    change _ ≤ ∑ x ∈ W, (‖x‖ + ‖star x‖) at h
    constructor <;> · change _ ≤ 1 + _
                      linarith [norm_nonneg x, norm_nonneg (star x)]
  have hsaw : star s.snd = s.snd := by
    refine Unitization.inr_injective (R := ℂ) ?_
    rw [Unitization.inr_star, hsw, hsa]
  refine ⟨s.snd, hsaw, ?_, fun g hg => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [← Unitization.norm_inr (𝕜 := ℂ), hsw]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hs0).mpr hs1
  · have h1 : ‖β g s - s‖ < ε := by
      rw [hsdef, action_sqrt β g he0]
      have hb0 : 0 ≤ β g e := by
        obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he0
        rw [hy, map_mul, IsometricAction.PreservesStar.map_star (α := β)]
        exact star_mul_self_nonneg _
      have hb1 : β g e ≤ 1 := by
        refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hb0).mp ?_
        rwa [β.norm_apply]
      exact hsq _ _ hb0 hb1 he0 he1 ((hinv g hg).trans_le (min_le_left _ _))
    have h2 : β g s - s = ((α g s.snd - s.snd : A) : U) := by
      have h3 : β g s = ((α g s.snd : A) : U) := by
        change α.cstarUnitization g s = _
        rw [α.cstarUnitization_apply]
        exact Unitization.ext (by rw [Unitization.fst_inr]; exact hfst) rfl
      rw [h3, Unitization.inr_sub, hsw]
    rwa [h2, Unitization.norm_inr] at h1
  · exact hbound x (Finset.mem_union_left _ hx) (hmem x hx).1
  · have h := hbound (star x) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      (hmem x hx).2
    rwa [← norm_star, star_sub, star_star, star_mul, hsaw, star_star] at h

theorem exists_quasicentralPair {Q : Type*} [CStarAlgebra Q] (α : IsometricAction ℂ G Q)
    [α.StronglyContinuous] [α.PreservesStar] (J : OAI.Pureness.ClosedStarIdeal Q)
    (hJ : ∀ g a, a ∈ J.ideal → α g a ∈ J.ideal) {S T : Set Q} (hS : IsCompact S)
    (hT : IsCompact T) (hTJ : ∀ k ∈ T, k ∈ J.ideal) {K : Set G} (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p q : Q, star p = p ∧ star q = q ∧ p * p + q * q = 1 ∧ p ∈ J.ideal ∧ q - 1 ∈ J.ideal ∧
      (∀ b ∈ S, ‖p * b - b * p‖ < ε ∧ ‖q * b - b * q‖ < ε) ∧ (∀ k ∈ T, ‖k * (q * q)‖ < ε) ∧
      ∀ g ∈ K, ‖α g p - p‖ < ε ∧ ‖α g q - q‖ < ε := by
  classical
  let : PartialOrder Q := CStarAlgebra.spectralOrder _
  let : StarOrderedRing Q := CStarAlgebra.spectralOrderedRing _
  obtain ⟨δ, hδ, hsq⟩ := Bost.Analytic.exists_sqrt_sub_sqrt_bound (D := Q) hε
  obtain ⟨S₀, hS₀S, hS₀f, hS₀⟩ := finite_cover_balls_of_compact hS (by positivity : 0 < ε / 8)
  obtain ⟨T₀, hT₀T, hT₀f, hT₀⟩ := finite_cover_balls_of_compact hT (by positivity : 0 < ε / 2)
  have hc (b : Q) := Bost.Analytic.exists_small_sqrt_commutator (D := Q) b (half_pos hε)
  choose d hd0 hd using hc
  have hmin : ∃ η > 0, η ≤ δ ∧ η ≤ ε / 2 ∧ ∀ b ∈ hS₀f.toFinset, η ≤ d b := by
    induction hS₀f.toFinset using Finset.induction_on with
    | empty => exact ⟨min δ (ε / 2), lt_min hδ (half_pos hε), min_le_left _ _,
        min_le_right _ _, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | insert b s _ ih =>
      obtain ⟨η, hη, h1, h2, h3⟩ := ih
      refine ⟨min η (d b), lt_min hη (hd0 b), (min_le_left _ _).trans h1,
        (min_le_left _ _).trans h2, fun c hc => ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 c hc)
  obtain ⟨η, hη, hηδ, hηε, hηd⟩ := hmin
  obtain ⟨e, heJ, he0, hen, hinv, hcomm, happ⟩ := exists_quasiInvariantUnit α J hJ
    hS₀f.toFinset (hT₀f.toFinset.image star) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      exact J.star_mem (hTJ y (hT₀T (hT₀f.mem_toFinset.mp hy)))) hK hη
  have he1 : e ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ he0).mp hen
  have hf0 : 0 ≤ 1 - e := sub_nonneg.mpr he1
  have hf1 : 1 - e ≤ 1 := sub_le_self 1 he0
  set p := CFC.sqrt e with hp
  set q := CFC.sqrt (1 - e) with hq
  have hp0 : 0 ≤ p := CFC.sqrt_nonneg _
  have hq0 : 0 ≤ q := CFC.sqrt_nonneg _
  have hpa : star p = p := (IsSelfAdjoint.of_nonneg hp0).star_eq
  have hqa : star q = q := (IsSelfAdjoint.of_nonneg hq0).star_eq
  have hpp : p * p = e := CFC.sqrt_mul_sqrt_self e he0
  have hqq : q * q = 1 - e := CFC.sqrt_mul_sqrt_self _ hf0
  have hpn : ‖p‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp0).mpr
    (by simpa only [hp, CFC.sqrt_one] using CFC.sqrt_le_sqrt e 1 he1)
  have hqn : ‖q‖ ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hq0).mpr
    (by simpa only [hq, CFC.sqrt_one] using CFC.sqrt_le_sqrt (1 - e) 1 hf1)
  let π := J.quotientStarHom
  have hπe : π e = 0 := J.quotientStarHom_eq_zero.mpr heJ
  have hpJ : p ∈ J.ideal := by
    refine J.quotientStarHom_eq_zero.mp ?_
    have h : star (π p) * π p = 0 := by rw [← map_star, ← map_mul, hpa, hpp]; exact hπe
    exact star_mul_self_eq_zero.mp h
  have hqJ : q - 1 ∈ J.ideal := by
    refine J.quotientStarHom_eq_zero.mp ?_
    have h1 : π q * π q = 1 := by
      rw [← map_mul, hqq, map_sub, map_one]
      change 1 - π e = 1
      rw [hπe, sub_zero]
    rw [map_sub, map_one, sub_eq_zero]
    exact map_eq_one_of_square π hq0 h1
  refine ⟨p, q, hpa, hqa, by rw [hpp, hqq, add_sub_cancel], hpJ, hqJ, fun b hb => ?_,
    fun k hk => ?_, fun g hg => ?_⟩
  · obtain ⟨c, hcS, hbc⟩ := mem_iUnion₂.mp (hS₀ hb)
    have hcm : c ∈ hS₀f.toFinset := hS₀f.mem_toFinset.mpr hcS
    have hbc' : ‖b - c‖ < ε / 8 := by rwa [← dist_eq_norm]
    have h1 : ‖e * c - c * e‖ < d c := by
      rw [norm_sub_rev]
      exact (hcomm c hcm).trans_le (hηd c hcm)
    have key (r : Q) (hr : ‖r‖ ≤ 1) (h : ‖r * c - c * r‖ < ε / 2) : ‖r * b - b * r‖ < ε := by
      have h2 : r * b - b * r = (r * c - c * r) + (r * (b - c) - (b - c) * r) := by
        noncomm_ring
      have h3 : ‖r * (b - c) - (b - c) * r‖ ≤ ε / 4 := by
        have h4 : ‖r * (b - c)‖ ≤ ε / 8 :=
          (norm_mul_le _ _).trans ((mul_le_mul hr hbc'.le (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _))
        have h5 : ‖(b - c) * r‖ ≤ ε / 8 :=
          (norm_mul_le _ _).trans ((mul_le_mul hbc'.le hr (norm_nonneg _)
            (by positivity)).trans_eq (mul_one _))
        linarith [norm_sub_le (r * (b - c)) ((b - c) * r)]
      rw [h2]
      exact (norm_add_le _ _).trans_lt (by linarith)
    refine ⟨key p hpn (hd c e he0 he1 h1), key q hqn (hd c (1 - e) hf0 hf1 ?_)⟩
    have h2 : (1 - e) * c - c * (1 - e) = -(e * c - c * e) := by noncomm_ring
    rw [h2, norm_neg]
    exact h1
  · obtain ⟨c, hcT, hkc⟩ := mem_iUnion₂.mp (hT₀ hk)
    have hcm : star c ∈ hT₀f.toFinset.image star :=
      Finset.mem_image_of_mem _ (hT₀f.mem_toFinset.mpr hcT)
    have hkc' : ‖k - c‖ < ε / 2 := by rwa [← dist_eq_norm]
    have h1 : ‖c * (1 - e)‖ < ε / 2 := by
      have h := (happ (star c) hcm).trans_le hηε
      have he : star (star c - e * star c) = c * (1 - e) := by
        rw [star_sub, star_mul, star_star, (IsSelfAdjoint.of_nonneg he0).star_eq, mul_sub,
          mul_one]
      rwa [← norm_star, he] at h
    have h2 : k * (1 - e) = c * (1 - e) + (k - c) * (1 - e) := by
      rw [← add_mul, add_sub_cancel]
    have h3 : ‖(k - c) * (1 - e)‖ ≤ ε / 2 := by
      refine (norm_mul_le _ _).trans ((mul_le_mul hkc'.le ?_ (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _))
      exact (CStarAlgebra.norm_le_one_iff_of_nonneg _ hf0).mpr hf1
    rw [hqq, h2]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have hb0 : 0 ≤ α g e := by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he0
      rw [hy, map_mul, IsometricAction.PreservesStar.map_star (α := α)]
      exact star_mul_self_nonneg _
    have hb1 : α g e ≤ 1 := by
      refine (CStarAlgebra.norm_le_one_iff_of_nonneg _ hb0).mp ?_
      rwa [α.norm_apply]
    have hclose : ‖α g e - e‖ < δ := (hinv g hg).trans_le hηδ
    have h1 : α g (1 - e) = 1 - α g e := by rw [map_sub, map_one]
    constructor
    · rw [hp, action_sqrt α g he0]
      exact hsq _ _ hb0 hb1 he0 he1 hclose
    · rw [hq, action_sqrt α g hf0, h1]
      refine hsq _ _ (sub_nonneg.mpr hb1) (sub_le_self 1 hb0) hf0 hf1 ?_
      have h2 : 1 - α g e - (1 - e) = -(α g e - e) := by abel
      rw [h2, norm_neg]
      exact hclose

end Bost.Amenable.HigsonKasparov.ProperExtension
