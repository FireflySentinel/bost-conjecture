module

public import Bost.RealComplex.Clifford

@[expose] public section

noncomputable section
open scoped unitInterval Topology Topology.Homotopy
open Matrix Bost.TopK Bost.Spec Bost.Telescope GenLoop

namespace Bost.RealComplex

variable {d : ℕ} {M : Type}

theorem hemi_pos (n : ℝ × (Fin d → ℝ)) (h : n ≠ 0) : n.1 ^ 2 + ∑ i, n.2 i ^ 2 ≠ 0 := by
  intro h0
  have hs : 0 ≤ ∑ i, n.2 i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : n.1 ^ 2 = 0 := by nlinarith [sq_nonneg n.1]
  have h2 : ∑ i, n.2 i ^ 2 = 0 := by nlinarith [sq_nonneg n.1]
  refine h (Prod.ext (pow_eq_zero_iff two_ne_zero |>.mp h1) (funext fun i => ?_))
  exact pow_eq_zero_iff two_ne_zero |>.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h2 i (Finset.mem_univ _))

def hemi (n : ℝ × (Fin d → ℝ)) (h : n ≠ 0) : Sph d :=
  ⟨(1 - 2 * n.1 ^ 2 / (n.1 ^ 2 + ∑ i, n.2 i ^ 2),
      fun i => -(2 * n.1 * n.2 i) / (n.1 ^ 2 + ∑ i, n.2 i ^ 2)), by
    obtain ⟨N, hN⟩ : ∃ N, n.1 ^ 2 + ∑ i, n.2 i ^ 2 = N := ⟨_, rfl⟩
    have hp : N ≠ 0 := hN ▸ hemi_pos n h
    change (1 - 2 * n.1 ^ 2 / (n.1 ^ 2 + ∑ i, n.2 i ^ 2)) ^ 2 +
      ∑ i, (-(2 * n.1 * n.2 i) / (n.1 ^ 2 + ∑ i, n.2 i ^ 2)) ^ 2 = 1
    rw [hN]
    have hs : ∑ i, (-(2 * n.1 * n.2 i) / N) ^ 2 = 4 * n.1 ^ 2 / N ^ 2 * ∑ i, n.2 i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hm : ∑ i, n.2 i ^ 2 = N - n.1 ^ 2 := by linear_combination hN
    rw [hs, hm]
    field_simp
    ring⟩

theorem hemi_congr {n m : ℝ × (Fin d → ℝ)} (e : n = m) (a : n ≠ 0) (b : m ≠ 0) :
    hemi n a = hemi m b := by
  subst e
  rfl

theorem hemi_north (n : ℝ × (Fin d → ℝ)) (h : n ≠ 0) (h0 : n.1 = 0) : hemi n h = north d := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun i => ?_)
  · change 1 - 2 * n.1 ^ 2 / _ = 1
    rw [h0]
    simp
  · change -(2 * n.1 * n.2 i) / _ = 0
    rw [h0]
    simp

theorem continuous_hemi {Z : Type*} [TopologicalSpace Z] {f : Z → ℝ × (Fin d → ℝ)}
    (hf : Continuous f) (h : ∀ z, f z ≠ 0) : Continuous fun z => hemi (f z) (h z) := by
  have h1 : Continuous fun z => (f z).1 := hf.fst
  have h2 (i : Fin d) : Continuous fun z => (f z).2 i := (continuous_apply i).comp hf.snd
  have hn : Continuous fun z => (f z).1 ^ 2 + ∑ i, (f z).2 i ^ 2 :=
    (h1.pow 2).add (continuous_finsetSum _ fun i _ => (h2 i).pow 2)
  have hz (z : Z) := hemi_pos (f z) (h z)
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _
  · exact continuous_const.sub ((continuous_const.mul (h1.pow 2)).div hn hz)
  · exact ((continuous_const.mul h1).mul (h2 i)).neg.div hn hz

def hemiCube (f : C((M → I), ℝ × (Fin d → ℝ))) (h : ∀ x, f x ≠ 0)
    (hb : ∀ x ∈ Cube.boundary M, (f x).1 = 0) : GenLoop M (Sph d) (north d) :=
  ⟨⟨fun x => hemi (f x) (h x), continuous_hemi f.continuous h⟩, fun x hx =>
    hemi_north (f x) (h x) (hb x hx)⟩

theorem hemi_homotopic (f g : C((M → I), ℝ × (Fin d → ℝ))) (hf : ∀ x, f x ≠ 0)
    (hg : ∀ x, g x ≠ 0) (hfb : ∀ x ∈ Cube.boundary M, (f x).1 = 0)
    (hgb : ∀ x ∈ Cube.boundary M, (g x).1 = 0)
    (h : ∀ (t : I) (x : M → I), (1 - (t : ℝ)) • f x + (t : ℝ) • g x ≠ 0) :
    GenLoop.Homotopic (hemiCube f hf hfb) (hemiCube g hg hgb) := by
  have hc : Continuous fun z : I × (M → I) => (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2 :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (f.continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul (g.continuous.comp continuous_snd))
  refine post_hom (fun z => hemi _ (h z.1 z.2)) (continuous_hemi hc _) (fun x => ?_)
    (fun x => ?_) (fun t x hx => ?_)
  · exact hemi_congr (by simp) _ (hf x)
  · exact hemi_congr (by simp) _ (hg x)
  · refine hemi_north _ _ ?_
    change (1 - (t : ℝ)) * (f x).1 + (t : ℝ) * (g x).1 = 0
    rw [hfb x hx, hgb x hx]
    ring

def tcoord (t : I) : ℝ := 2 * (2 * (t : ℝ) - 1)

theorem continuous_tcoord : Continuous tcoord := by
  unfold tcoord
  fun_prop

theorem abs_tcoord {t : I} (h : t = 0 ∨ t = 1) : |tcoord t| = 2 := two_le_abs h

def extv (v : C((M → I), Fin d → ℝ)) (ε : ℝ) : C((M ⊕ Unit → I), Fin (d + 1) → ℝ) :=
  ⟨fun x => Fin.cons (ε * tcoord (x (.inr ()))) (v (fstCoords x)), by
    refine continuous_pi fun i => ?_
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact continuous_const.mul (continuous_tcoord.comp (continuous_apply _))
    | succ i =>
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp (v.continuous.comp fstCoords.continuous)⟩

theorem norm_le_cons (c : ℝ) (w : Fin d → ℝ) :
    |c| ≤ ‖(Fin.cons c w : Fin (d + 1) → ℝ)‖ ∧ ‖w‖ ≤ ‖(Fin.cons c w : Fin (d + 1) → ℝ)‖ := by
  refine ⟨norm_le_pi_norm (Fin.cons c w : Fin (d + 1) → ℝ) 0, ?_⟩
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  exact norm_le_pi_norm (Fin.cons c w : Fin (d + 1) → ℝ) i.succ

theorem extv_outer (v : C((M → I), Fin d → ℝ)) (hv : ∀ x ∈ Cube.boundary M, 1 ≤ ‖v x‖) (ε : ℝ)
    (hε : |ε| = 1) : ∀ x ∈ Cube.boundary (M ⊕ Unit), 1 ≤ ‖extv v ε x‖ := by
  rintro x ⟨i | ⟨⟩, hi⟩
  · exact (hv (fstCoords x) ⟨i, hi⟩).trans (norm_le_cons _ _).2
  · refine le_trans ?_ (norm_le_cons _ _).1
    rw [abs_mul, hε, one_mul, abs_tcoord hi]
    exact one_le_two

def stdCube (w : C((M → I), Fin d → ℝ)) (hw : ∀ x ∈ Cube.boundary M, 1 ≤ ‖w x‖) :
    GenLoop M (Sph d) (north d) :=
  ⟨⟨fun x => sph (w x), continuous_sph.comp w.continuous⟩, fun x hx => sph_outer _ (hw x hx)⟩

theorem a_outer (w : Fin d → ℝ) (h : 1 ≤ ‖w‖) : Bott.a w = 0 := max_eq_left (by linarith)

theorem a_nonneg (w : Fin d → ℝ) : 0 ≤ Bott.a w := le_max_left _ _

theorem a_zero : Bott.a (0 : Fin d → ℝ) = 1 := by simp [Bott.a]

theorem continuous_a : Continuous (Bott.a (d := d)) := by
  unfold Bott.a
  fun_prop

theorem den_pos (w : Fin d → ℝ) : 0 < Bott.b w + Bott.a w ^ 2 := by
  by_cases h : w = 0
  · subst h
    rw [a_zero]
    have : 0 ≤ Bott.b (0 : Fin d → ℝ) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hb : 0 < Bott.b w := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    positivity

variable (v : C((M → I), Fin d → ℝ)) (p q : C(I, ℝ))

def susMap : C((M ⊕ Unit → I), ℝ × (Fin (d + 1) → ℝ)) :=
  ⟨fun x => (Bott.a (v (fstCoords x)) * p (x (.inr ())),
    Fin.cons (Bott.a (v (fstCoords x)) * q (x (.inr ()))) (-v (fstCoords x))), by
    have ha : Continuous fun x : M ⊕ Unit → I => Bott.a (v (fstCoords x)) :=
      continuous_a.comp (v.continuous.comp fstCoords.continuous)
    refine (ha.mul (p.continuous.comp (continuous_apply _))).prodMk (continuous_pi fun i => ?_)
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ha.mul (q.continuous.comp (continuous_apply _))
    | succ i =>
      simp only [Fin.cons_succ]
      exact ((continuous_apply i).comp (v.continuous.comp fstCoords.continuous)).neg⟩

theorem susMap_ne (hpq : ∀ t, p t ^ 2 + q t ^ 2 = 1) (x : M ⊕ Unit → I) : susMap v p q x ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  have hv : v (fstCoords x) = 0 := by
    funext i
    have := congrFun h2 i.succ
    exact neg_eq_zero.mp this
  have h0 := congrFun h2 0
  change Bott.a (v (fstCoords x)) * p _ = 0 at h1
  change Bott.a (v (fstCoords x)) * q _ = 0 at h0
  rw [hv, a_zero, one_mul] at h1 h0
  have := hpq (x (.inr ()))
  rw [h1, h0] at this
  norm_num at this

theorem susMap_boundary (hv : ∀ x ∈ Cube.boundary M, 1 ≤ ‖v x‖) (hp0 : p 0 = 0) (hp1 : p 1 = 0) :
    ∀ x ∈ Cube.boundary (M ⊕ Unit), (susMap v p q x).1 = 0 := by
  rintro x ⟨i | ⟨⟩, hi⟩
  · change Bott.a (v (fstCoords x)) * _ = 0
    rw [a_outer _ (hv (fstCoords x) ⟨i, hi⟩), zero_mul]
  · change _ * p (x (.inr ())) = 0
    rcases hi with hi | hi <;> rw [hi]
    · rw [hp0, mul_zero]
    · rw [hp1, mul_zero]

def susCube (hv : ∀ x ∈ Cube.boundary M, 1 ≤ ‖v x‖) (hpq : ∀ t, p t ^ 2 + q t ^ 2 = 1)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) : GenLoop (M ⊕ Unit) (Sph (d + 1)) (north (d + 1)) :=
  hemiCube (susMap v p q) (susMap_ne v p q hpq) (susMap_boundary v p q hv hp0 hp1)

theorem susCube_val (hv : ∀ x ∈ Cube.boundary M, 1 ≤ ‖v x‖) (hpq : ∀ t, p t ^ 2 + q t ^ 2 = 1)
    (hp0 : p 0 = 0) (hp1 : p 1 = 0) (x : M ⊕ Unit → I) :
    (susCube v p q hv hpq hp0 hp1 x).1 =
      (1 - (1 - Bott.u (v (fstCoords x))) * p (x (.inr ())) ^ 2,
        Fin.cons (-((1 - Bott.u (v (fstCoords x))) * p (x (.inr ())) * q (x (.inr ()))))
          (fun i => p (x (.inr ())) * Bott.y (v (fstCoords x)) i)) := by
  let w := v (fstCoords x)
  let t := x (.inr ())
  have hD : Bott.b w + Bott.a w ^ 2 ≠ 0 := (den_pos w).ne'
  have hn : (Bott.a w * p t) ^ 2 +
      ∑ i, (Fin.cons (Bott.a w * q t) (-w) : Fin (d + 1) → ℝ) i ^ 2 =
      Bott.b w + Bott.a w ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.neg_apply, neg_sq]
    change _ + (_ + Bott.b w) = _
    linear_combination Bott.a w ^ 2 * hpq t
  have hu : 1 - Bott.u w = 2 * Bott.a w ^ 2 / (Bott.b w + Bott.a w ^ 2) := by
    unfold Bott.u
    field_simp
    ring
  change (1 - 2 * (Bott.a w * p t) ^ 2 / ((Bott.a w * p t) ^ 2 +
      ∑ i, (Fin.cons (Bott.a w * q t) (-w) : Fin (d + 1) → ℝ) i ^ 2), fun i =>
    -(2 * (Bott.a w * p t) * (Fin.cons (Bott.a w * q t) (-w) : Fin (d + 1) → ℝ) i) /
      ((Bott.a w * p t) ^ 2 + ∑ i, (Fin.cons (Bott.a w * q t) (-w) : Fin (d + 1) → ℝ) i ^ 2)) =
    (1 - (1 - Bott.u w) * p t ^ 2, Fin.cons (-((1 - Bott.u w) * p t * q t))
      (fun i => p t * Bott.y w i))
  rw [hn, hu]
  refine Prod.ext (by ring) (funext fun i => ?_)
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    ring
  | succ i =>
    simp only [Fin.cons_succ, Pi.neg_apply, Bott.y, Bott.w]
    ring

theorem susCube_homotopic (hv : ∀ x ∈ Cube.boundary M, 1 ≤ ‖v x‖)
    (hpq : ∀ t, p t ^ 2 + q t ^ 2 = 1) (hp : ∀ t, 0 ≤ p t) (hp0 : p 0 = 0) (hp1 : p 1 = 0)
    (ε : ℝ) (hε : |ε| = 1) (hs : ∀ t, p t = 0 → 1 ≤ |tcoord t| → q t * (ε * tcoord t) ≤ 0) :
    GenLoop.Homotopic (susCube v p q hv hpq hp0 hp1)
      (stdCube (extv v ε) (extv_outer v hv ε hε)) := by
  let z := extv v ε
  let g : C((M ⊕ Unit → I), ℝ × (Fin (d + 1) → ℝ)) :=
    ⟨fun x => (Bott.a (z x), -z x), (continuous_a.comp z.continuous).prodMk z.continuous.neg⟩
  have hg (x) : g x ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 : z x = 0 := neg_eq_zero.mp (congrArg Prod.snd h)
    change Bott.a (z x) = 0 at h1
    rw [h2, a_zero] at h1
    exact one_ne_zero h1
  have hgb : ∀ x ∈ Cube.boundary (M ⊕ Unit), (g x).1 = 0 := fun x hx =>
    a_outer _ (extv_outer v hv ε hε x hx)
  have e : stdCube (extv v ε) (extv_outer v hv ε hε) = hemiCube g hg hgb := by
    refine GenLoop.ext _ _ fun x => Subtype.ext ?_
    let w := z x
    have hD : Bott.b w + Bott.a w ^ 2 ≠ 0 := (den_pos w).ne'
    have hn : Bott.a w ^ 2 + ∑ i, (-w) i ^ 2 = Bott.b w + Bott.a w ^ 2 := by
      simp only [Pi.neg_apply, neg_sq]
      exact add_comm _ _
    change (Bott.u w, Bott.y w) = (1 - 2 * Bott.a w ^ 2 / (Bott.a w ^ 2 + ∑ i, (-w) i ^ 2),
      fun i => -(2 * Bott.a w * (-w) i) / (Bott.a w ^ 2 + ∑ i, (-w) i ^ 2))
    rw [hn]
    refine Prod.ext ?_ (funext fun i => ?_)
    · unfold Bott.u
      field_simp
      ring
    · simp only [Bott.y, Bott.w, Pi.neg_apply]
      ring
  rw [e]
  refine hemi_homotopic _ _ _ _ _ _ fun lam x h => ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  let t := x (.inr ())
  let w := v (fstCoords x)
  have hw : w = 0 := by
    funext i
    have h3 := congrFun h2 i.succ
    change (1 - (lam : ℝ)) * (-w i) + (lam : ℝ) * (-w i) = 0 at h3
    change w i = 0
    linear_combination -h3
  have h0 := congrFun h2 0
  change (1 - (lam : ℝ)) * (Bott.a w * q t) + (lam : ℝ) * (-(ε * tcoord t)) = 0 at h0
  change (1 - (lam : ℝ)) * (Bott.a w * p t) + (lam : ℝ) * Bott.a (z x) = 0 at h1
  rw [hw, a_zero, one_mul] at h0 h1
  have hl0 : 0 ≤ (lam : ℝ) := lam.2.1
  have hl1 : 0 ≤ 1 - (lam : ℝ) := sub_nonneg.mpr lam.2.2
  have hA : (1 - (lam : ℝ)) * p t = 0 ∧ (lam : ℝ) * Bott.a (z x) = 0 :=
    (add_eq_zero_iff_of_nonneg (mul_nonneg hl1 (hp t)) (mul_nonneg hl0 (a_nonneg _))).mp h1
  by_cases hl : (lam : ℝ) = 0
  · rw [hl] at hA h0
    have hpt : p t = 0 := by simpa using hA.1
    have hqt : q t = 0 := by simpa using h0
    have := hpq t
    rw [hpt, hqt] at this
    norm_num at this
  · have haz : Bott.a (z x) = 0 := (mul_eq_zero.mp hA.2).resolve_left hl
    have hz : 1 ≤ ‖z x‖ := by
      have : 1 - ‖z x‖ ≤ Bott.a (z x) := le_max_right _ _
      linarith
    have hzc : ‖z x‖ ≤ |ε * tcoord t| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => ?_
      induction i using Fin.cases with
      | zero => exact le_refl _
      | succ i =>
        have hi : w i = 0 := congrFun hw i
        change ‖w i‖ ≤ _
        rw [hi, norm_zero]
        exact abs_nonneg _
    have hτ : 1 ≤ |tcoord t| := by
      have := hz.trans hzc
      rwa [abs_mul, hε, one_mul] at this
    have hne : ε * tcoord t ≠ 0 := by
      intro h0'
      have := hz.trans hzc
      rw [h0', abs_zero] at this
      exact absurd this (by norm_num)
    by_cases hl' : 1 - (lam : ℝ) = 0
    · have : (lam : ℝ) = 1 := by linarith
      rw [this] at h0
      apply hne
      linear_combination -h0
    · have hpt : p t = 0 := (mul_eq_zero.mp hA.1).resolve_left hl'
      have hsq := hs t hpt hτ
      have hpos : 0 < (lam : ℝ) * (ε * tcoord t) ^ 2 :=
        mul_pos (lt_of_le_of_ne hl0 (Ne.symm hl)) (by positivity)
      have he : (1 - (lam : ℝ)) * (q t * (ε * tcoord t)) =
          (lam : ℝ) * (ε * tcoord t) ^ 2 := by
        linear_combination (ε * tcoord t) * h0
      have := mul_nonpos_of_nonneg_of_nonpos hl1 hsq
      linarith

end Bost.RealComplex
