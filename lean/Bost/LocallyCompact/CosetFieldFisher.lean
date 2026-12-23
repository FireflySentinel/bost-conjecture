module

public import Bost.LocallyCompact.CosetFittedField
public import Bost.LocallyCompact.CosetFisher
public import Bost.LocallyCompact.CosetGibbsFisher
public import Bost.LocallyCompact.CosetPairingGain

@[expose] public section

noncomputable section
open Set Metric Filter
open scoped Classical ContDiff Topology

namespace Bost.LocallyCompact

open Bost.An

variable {X : Type*} [PseudoMetricSpace X]

omit [PseudoMetricSpace X] in
theorem cosetDirection_hasDerivAt {F : (X →₀ ℝ) → ℝ} (hF : Sm F) (P J : X →₀ ℝ) :
    HasDerivAt (fun t : ℝ => F (P+t • J)) (Dd J F P) 0 := by
  let S := P.support ∪ J.support
  let m := fun t : ℝ => P+t • J
  have hs (t : ℝ) : (m t).support ⊆ S :=
    Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
  have he (t : ℝ) : emb S (fun i => m t i.1) = m t := by
    rw [emb,Finset.sum_coe_sort (f := fun x => Finsupp.single x (m t x)),
      ← Finset.sum_subset (hs t) (fun x _ hx => by rw [Finsupp.notMem_support_iff.mp hx,Finsupp.single_zero])]
    exact (m t).sum_single
  have hc : ContDiff ℝ ∞ fun t : ℝ => F (m t) := by
    have hd : ContDiff ℝ ∞ fun t : ℝ => (fun i : S => m t i.1) := contDiff_pi.mpr fun i => by
      simp only [m,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      fun_prop
    simpa only [Function.comp_def,he] using (hF S).comp hd
  exact (hc.differentiable (by simp)).differentiableAt.hasDerivAt

theorem centreWindow_diff_le {r : ℝ} (hr : 0 < r) (v w y : X) :
    |centreWindow r v y-centreWindow r w y| ≤ dist v w/r := by
  have h := abs_max_sub_max_le_max (0:ℝ) (2-dist v y/r) 0 (2-dist w y/r)
  have h' := abs_min_sub_min_le_max (1:ℝ) (max 0 (2-dist v y/r)) 1 (max 0 (2-dist w y/r))
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (2-dist v y/r-(2-dist w y/r)))] at h
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg (max 0 (2-dist v y/r)-max 0 (2-dist w y/r)))] at h'
  have he : 2-dist v y/r-(2-dist w y/r) = (dist w y-dist v y)/r := by ring
  exact (h'.trans h).trans (by
    rw [he,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (abs_dist_sub_le w v y |>.trans_eq (dist_comm w v)) hr.le)

theorem hasDerivAt_centreScore_jump (r : ℝ) (P : X →₀ ℝ) (v w y : X) (t : ℝ) :
    HasDerivAt (fun s => centreScore r (P+s • jump v w) y)
      (centreWindow r v y-centreWindow r w y) t := by
  let L := Finsupp.linearCombination ℝ (fun x : X => centreWindow r x y)
  have he (s : ℝ) : centreScore r (P+s • jump v w) y =
      L P+s*(centreWindow r v y-centreWindow r w y) := by
    change L (P+s • jump v w) = _
    simp [L,jump,smul_eq_mul]
  simp_rw [he]
  simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const
    (centreWindow r v y-centreWindow r w y)).const_add (L P)

theorem scoreCutoff_contDiff (a b : ℝ) : ContDiff ℝ ∞ (scoreCutoff a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem deriv_scoreCutoff_zero {a b x : ℝ} (hab : a < b) (hx : x < a ∨ b < x) :
    deriv (scoreCutoff a b) x = 0 := by
  rcases hx with hl|hr
  · have he : scoreCutoff a b =ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
      Filter.Eventually.mono (show ∀ᶠ t in 𝓝 x, t ∈ Iio a from Iio_mem_nhds hl)
        fun _ ht => scoreCutoff_eq_zero hab ht.le
    rw [he.deriv_eq,deriv_const]
  · have he : scoreCutoff a b =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
      Filter.Eventually.mono (show ∀ᶠ t in 𝓝 x, t ∈ Ioi b from Ioi_mem_nhds hr)
        fun _ ht => scoreCutoff_eq_one hab ht.le
    rw [he.deriv_eq,deriv_const]

theorem exists_scoreCutoff_deriv_bound {a b : ℝ} (hab : a < b) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv (scoreCutoff a b) x| ≤ B := by
  have hc : Continuous fun x => |deriv (scoreCutoff a b) x| :=
    ((scoreCutoff_contDiff a b).continuous_deriv (by simp)).abs
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.continuousOn
  refine ⟨|deriv (scoreCutoff a b) t|,abs_nonneg _,fun x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · exact hm hx
  · have hh : x < a ∨ b < x := by
      by_contra! h
      exact hx ⟨h.1,h.2⟩
    rw [deriv_scoreCutoff_zero hab hh,abs_zero]
    exact abs_nonneg _

theorem cosetGibbs_fisher_jump_of_score_bound {r Λ a b c : ℝ} (hΛ : 0 ≤ Λ) (hab : a < b)
    (P : X →₀ ℝ) (v w : X)
    {D₀ : ℝ} (hscore : ∀ y, |centreWindow r v y-centreWindow r w y| ≤ D₀) (T : Finset X)
    (hT : ∀ t : ℝ, Function.support (cosetWeight r Λ a b c (P+t • jump v w)) ⊆ T)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ x, |deriv (scoreCutoff a b) x| ≤ B) :
    let S := Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc a b)
    (∑ i : T, (Dd (jump v w) (fun Q => cosetGibbs r Λ a b c Q i.1) P)^2 /
      cosetGibbs r Λ a b c P i.1) ≤
      8*((S.card:ℝ)*(B*(D₀))^2*Real.exp (Λ*(b-c))+(Λ*(D₀)/2)^2) := by
  classical
  let E := fun (t : ℝ) (y : T) => centreScore r (P+t • jump v w) y.1
  let f := fun t y => scoreCutoff a b (E t y)
  let dE := fun y : T => centreWindow r v y.1-centreWindow r w y.1
  let df := fun y => deriv (scoreCutoff a b) (E 0 y)*dE y
  let S := Finset.univ.filter (fun y : T => E 0 y ∈ Icc a b)
  let g := gibbsAmplitude Λ c (f 0) (E 0)
  let dg := gibbsAmplitudeDerivative Λ c (f 0) (E 0) df dE
  have hE (y : T) : HasDerivAt (fun t => E t y) (dE y) 0 := hasDerivAt_centreScore_jump r P v w y.1 0
  have hf (y : T) : HasDerivAt (fun t => f t y) (df y) 0 :=
    (((scoreCutoff_contDiff a b).differentiable (by simp) _).hasDerivAt.comp 0 (hE y))
  have hg (j : Unit ⊕ T) : HasDerivAt (fun t => gibbsAmplitude Λ c (f t) (E t) j) (dg j) 0 :=
    hasDerivAt_gibbsAmplitude Λ c hf hE j
  have hZ : 0 < ∑ j, (g j)^2 := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Unit ⊕ T)))
      (f := fun j => (g j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ (Sum.inl ()))
    exact zero_lt_one.trans_le (by simpa only [g,gibbsAmplitude,one_pow] using h)
  have he (t : ℝ) (i : T) : normalizeSquares (gibbsAmplitude Λ c (f t) (E t)) (.inr i) =
      cosetGibbs r Λ a b c (P+t • jump v w) i.1 := by
    rw [normalizeSquares_gibbsAmplitude,cosetGibbs_finset_eq _ T (hT t) i]
  have he' (i : T) : normalizeSquaresDerivative g dg (.inr i) =
      Dd (jump v w) (fun Q => cosetGibbs r Λ a b c Q i.1) P := by
    have h := hasDerivAt_normalizeSquares hg hZ (.inr i)
    simp_rw [he] at h
    exact h.deriv.symm
  have hdf (y : T) : |df y| ≤ B*(D₀) := by
    change |deriv (scoreCutoff a b) (E 0 y)*dE y| ≤ _
    rw [abs_mul]
    exact mul_le_mul (hcut _) (hscore y.1) (abs_nonneg _) hB
  have hS (i : T) (hi : df i ≠ 0) : i ∈ S ∧ E 0 i ≤ b := by
    have hh : E 0 i ∈ Icc a b := by
      by_contra h
      have hl : E 0 i < a ∨ b < E 0 i := by by_contra! h'; exact h ⟨h'.1,h'.2⟩
      exact hi (by simp only [df,deriv_scoreCutoff_zero hab hl,zero_mul])
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩,hh.2⟩
  have h := gibbsAmplitude_fisher_le hΛ b c (f 0) (E 0) df dE S hB ((abs_nonneg _).trans (hscore v)) hdf (fun y => hscore y.1) hS
  dsimp only at h
  change (∑ j, (normalizeSquaresDerivative g dg j)^2 / normalizeSquares g j) ≤ _ at h
  rw [Fintype.sum_sum_type] at h
  have hzero : 0 ≤ ∑ j : Unit, (normalizeSquaresDerivative g dg (.inl j))^2/
      normalizeSquares g (.inl j) := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _)
    (div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hbnd := (le_add_of_nonneg_left hzero).trans h
  have hden (i : T) : normalizeSquares g (.inr i) = cosetGibbs r Λ a b c P i.1 := by
    simpa only [zero_smul,add_zero] using he 0 i
  simp_rw [he',hden] at hbnd
  simpa only [S,E,zero_smul,add_zero] using hbnd

theorem cosetGibbs_fisher_jump {r Λ a b c : ℝ} (hr : 0 < r) (hΛ : 0 ≤ Λ) (hab : a < b)
    (P : X →₀ ℝ) (v w : X) (T : Finset X)
    (hT : ∀ t : ℝ, Function.support (cosetWeight r Λ a b c (P+t • jump v w)) ⊆ T)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ x, |deriv (scoreCutoff a b) x| ≤ B) :
    let S := Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc a b)
    (∑ i : T, (Dd (jump v w) (fun Q => cosetGibbs r Λ a b c Q i.1) P)^2 /
      cosetGibbs r Λ a b c P i.1) ≤
      8*((S.card:ℝ)*(B*(dist v w/r))^2*Real.exp (Λ*(b-c))+(Λ*(dist v w/r)/2)^2) :=
  cosetGibbs_fisher_jump_of_score_bound hΛ hab P v w (centreWindow_diff_le hr v w) T hT hB hcut

theorem cosetLocalFit_fisher_jump_of_score_bound {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (v w z : X)
    {D₀ : ℝ} (hscore : ∀ y, |centreWindow r v y-centreWindow r w y| ≤ D₀) :
    (∑ j, (Dd (jump v w) (fun Q => cosetLocalFit hr Λ h₄ h₆ Q z j) P)^2 /
      cosetLocalFit hr Λ h₄ h₆ P z j) ≤ (Λ*(D₀)/2)^2 := by
  let : Fact (0 < 4*r) := ⟨by positivity⟩
  let T := scoreTable r (finiteScoreBall h₄ z) (finiteScoreBall h₆ z)
  let p := fun (t : ℝ) (y : finiteScoreBall h₄ z) => centreScore r (P+t • jump v w) y.1
  let dp := fun y : finiteScoreBall h₄ z => centreWindow r v y.1-centreWindow r w y.1
  let q := fun t => entropyMinimizer Λ T (p t)
  have hp : HasDerivAt p dp 0 := hasDerivAt_pi.mpr fun y => hasDerivAt_centreScore_jump r P v w y.1 0
  have hq : DifferentiableAt ℝ q 0 :=
    ((contDiff_entropyMinimizer hΛ T).differentiable (by simp) _).comp 0 hp.differentiableAt
  have hprob (t : ℝ) : q t ∈ probabilityWeights (Option (finiteScoreBall h₆ z)) := entropyMinimizer_mem ..
  have hmin (t : ℝ) : IsMinOn (entropicObjective Λ T (p t)) (probabilityWeights _) (q t) :=
    entropyMinimizer_isMinOn ..
  have h := entropy_fit_fisher_of_hasDerivAt hΛ T hp hq.hasDerivAt hprob hmin
    (fun y => hscore y.1)
  have he (j : Option (finiteScoreBall h₆ z)) : deriv q 0 j =
      Dd (jump v w) (fun Q => cosetLocalFit hr Λ h₄ h₆ Q z j) P :=
    (hasDerivAt_pi.mp hq.hasDerivAt j).deriv.symm
  simpa only [he,q,p,show (0:ℝ) • jump v w = 0 from zero_smul _ _,add_zero,T,cosetLocalFit] using h

theorem cosetLocalFit_fisher_jump {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (h₆ : ∀ z : X, (ball z (6*r)).Finite)
    (P : X →₀ ℝ) (v w z : X) :
    (∑ j, (Dd (jump v w) (fun Q => cosetLocalFit hr Λ h₄ h₆ Q z j) P)^2 /
      cosetLocalFit hr Λ h₄ h₆ P z j) ≤ (Λ*(dist v w/r)/2)^2 :=
  cosetLocalFit_fisher_jump_of_score_bound hr hΛ h₄ h₆ P v w z (centreWindow_diff_le hr v w)

theorem fittedField_fisher_jump_of_score_bound {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (v w : X)
    {D₀ : ℝ} (hscore : ∀ y, |centreWindow r v y-centreWindow r w y| ≤ D₀) (T : Finset X)
    (hu : ∀ t : ℝ, Function.support (cosetWeight r Λ 0.70 0.75 0.80 (P+t • jump v w)) ⊆ T)
    (hd : ∀ t : ℝ, Function.support (cosetWeight r Λ 0.55 0.60 0.65 (P+t • jump v w)) ⊆ T)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ x, |deriv (scoreCutoff 0.70 0.75) x| ≤ B)
    (hcutD : ∀ x, |deriv (scoreCutoff 0.55 0.60) x| ≤ B) :
    let U := fun Q (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 Q y.1
    let D := fun Q (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 Q j.1.1 *
      cosetLocalFit hr Λ h₄ h₆ Q j.1.1 j.2
    let Y := fun Q => Sum.elim (U Q) (D Q)
    let K := D₀
    let nU := (Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc 0.70 0.75)).card
    let nD := (Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc 0.55 0.60)).card
    (∑ i, (Dd (jump v w) (fun Q => Y Q i) P)^2 / Y P i) ≤
      8*((↑nU+↑nD)*(B*K)^2*Real.exp (-(0.05*Λ)))+17*(Λ*K/2)^2 := by
  dsimp only
  let U := fun Q (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 Q y.1
  let D := fun Q (z : T) => cosetGibbs r Λ 0.55 0.60 0.65 Q z.1
  let F := fun z (Q : X →₀ ℝ) => cosetLocalFit hr Λ h₄ h₆ Q z
  let J := jump v w
  let K := D₀
  let V := (Λ*K/2)^2
  let Q := fun (z : T) (q : Option (finiteScoreBall h₆ z.1)) => F z.1 P q
  let dQ := fun (z : T) (q : Option (finiteScoreBall h₆ z.1)) => Dd J (fun P => F z.1 P q) P
  have hpos (z : T) (q : Option (finiteScoreBall h₆ z.1)) : 0 < Q z q := by
    let : Fact (0 < 4*r) := ⟨by positivity⟩
    apply entropy_fit_pos hΛ (scoreTable r (finiteScoreBall h₄ z.1) (finiteScoreBall h₆ z.1))
      (fun y => centreScore r P y.1) (Q z) (cosetLocalFit_mem hr Λ h₄ h₆ P z.1)
    exact entropyMinimizer_isMinOn ..
  have hm (z : T) : ∑ q, Q z q = 1 := (cosetLocalFit_mem hr Λ h₄ h₆ P z.1).2
  have hF (z : T) (q : Option (finiteScoreBall h₆ z.1)) : Sm (fun u => F z.1 u q) :=
    fun S => contDiff_pi.mp (cosetLocalFit_smooth hr hΛ h₄ h₆ S z.1) q
  have hsum (z : T) : ∑ q, dQ z q = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun q _ => cosetDirection_hasDerivAt (hF z q) P J
    have he : (fun t : ℝ => ∑ q, F z.1 (P+t • J) q) = fun _ => (1:ℝ) :=
      funext fun t => (cosetLocalFit_mem hr Λ h₄ h₆ (P+t • J) z.1).2
    rw [he] at h
    simpa using h.deriv.symm
  have hD (z : T) : Sm (fun P => D P z) := fun S =>
    cosetGibbs_smooth hr (show (0:ℝ) ≤ 0.55 by norm_num) (by norm_num) h₂ S z.1
  have hder (z : T) (q : Option (finiteScoreBall h₆ z.1)) :
      Dd J (fun P => D P z * F z.1 P q) P =
        Dd J (fun P => D P z) P * Q z q+D P z*dQ z q := by
    have h := ((cosetDirection_hasDerivAt (hD z) P J).mul
      (cosetDirection_hasDerivAt (hF z q) P J)).deriv
    change deriv (fun t : ℝ => D (P+t • J) z*F z.1 (P+t • J) q) 0 = _ at h
    change deriv (fun t : ℝ => D (P+t • J) z*F z.1 (P+t • J) q) 0 = _
    simpa only [zero_smul,add_zero,Q,dQ] using h
  have hfit (z : T) : (∑ q, (dQ z q)^2/Q z q) ≤ V := cosetLocalFit_fisher_jump_of_score_bound hr hΛ h₄ h₆ P v w z.1 hscore
  have hnon (z : T) : 0 ≤ D P z := cosetGibbs_nonneg ..
  have hDm : ∑ z, D P z ≤ 1 := by
    have hs : Function.support (cosetGibbs r Λ 0.55 0.60 0.65 P) ⊆ T := by
      intro z hz
      apply hd 0
      simpa only [zero_smul,add_zero,Function.mem_support] using (fun h => hz (by simp [cosetGibbs,h]) :
        cosetWeight r Λ 0.55 0.60 0.65 P z ≠ 0)
    change (∑ z : T, cosetGibbs r Λ 0.55 0.60 0.65 P z.1) ≤ 1
    rw [Finset.sum_coe_sort,← finsum_eq_sum_of_support_subset _ hs]
    exact cosetGibbs_sum_le_one ..
  have hmix : (∑ z : T, D P z*(∑ q, (dQ z q)^2/Q z q)) ≤ V := by
    calc
      _ ≤ ∑ z, D P z*V := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hfit z) (hnon z)
      _ ≤ V := by rw [← Finset.sum_mul]; simpa only [one_mul] using mul_le_mul_of_nonneg_right hDm (sq_nonneg _)
  have he : (∑ j : FitIndex T h₆,
      (Dd J (fun P => D P j.1*F j.1.1 P j.2) P)^2/(D P j.1*F j.1.1 P j.2)) =
      (∑ z : T, (Dd J (fun P => D P z) P)^2/D P z) +
        ∑ z : T, D P z*(∑ q, (dQ z q)^2/Q z q) := by
    rw [Fintype.sum_sigma,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by
      simp_rw [hder z]
      exact fisher_product (D P z) (Dd J (fun P => D P z) P) (Q z) (dQ z) (hpos z) (hm z) (hsum z)
  have hu' := cosetGibbs_fisher_jump_of_score_bound (a := 0.70) (b := 0.75) (c := 0.80)
    hΛ.le (by norm_num) P v w hscore T hu hB hcutU
  have hd' := cosetGibbs_fisher_jump_of_score_bound (a := 0.55) (b := 0.60) (c := 0.65)
    hΛ.le (by norm_num) P v w hscore T hd hB hcutD
  dsimp only at hu' hd'
  have hexpU : Λ*((0.75:ℝ)-0.80) = -(0.05*Λ) := by ring
  have hexpD : Λ*((0.60:ℝ)-0.65) = -(0.05*Λ) := by ring
  rw [hexpU] at hu'
  rw [hexpD] at hd'
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  change (_ : ℝ) + (∑ j : FitIndex T h₆, (Dd J (fun P => D P j.1*F j.1.1 P j.2) P)^2 /
    (D P j.1*F j.1.1 P j.2)) ≤ _
  rw [he]
  exact (add_le_add hu' (add_le_add hd' hmix)).trans_eq (by dsimp [V,K]; ring)

theorem fittedField_fisher_jump {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (v w : X) (T : Finset X)
    (hu : ∀ t : ℝ, Function.support (cosetWeight r Λ 0.70 0.75 0.80 (P+t • jump v w)) ⊆ T)
    (hd : ∀ t : ℝ, Function.support (cosetWeight r Λ 0.55 0.60 0.65 (P+t • jump v w)) ⊆ T)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ x, |deriv (scoreCutoff 0.70 0.75) x| ≤ B)
    (hcutD : ∀ x, |deriv (scoreCutoff 0.55 0.60) x| ≤ B) :
    let U := fun Q (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 Q y.1
    let D := fun Q (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 Q j.1.1 *
      cosetLocalFit hr Λ h₄ h₆ Q j.1.1 j.2
    let Y := fun Q => Sum.elim (U Q) (D Q)
    let K := dist v w/r
    let nU := (Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc 0.70 0.75)).card
    let nD := (Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc 0.55 0.60)).card
    (∑ i, (Dd (jump v w) (fun Q => Y Q i) P)^2 / Y P i) ≤
      8*((↑nU+↑nD)*(B*K)^2*Real.exp (-(0.05*Λ)))+17*(Λ*K/2)^2 :=
  fittedField_fisher_jump_of_score_bound hr hΛ h₂ h₄ h₆ P v w (centreWindow_diff_le hr v w) T hu hd hB hcutU hcutD

theorem card_scoreTransition_le {r a b : ℝ} (hr : 0 < r) (ha : 1/2 < a)
    (P : X →₀ ℝ) (hP : IsProb P) (T : Finset X) {N : ℕ}
    (h₄ : ∀ z : X, (ball z (4*r)).Finite) (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N) :
    (Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc a b)).card ≤ N := by
  let U := Finset.univ.filter (fun y : T => centreScore r P y.1 ∈ Icc a b)
  change U.card ≤ N
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' : 1/2 < centreScore r P x.1 := ha.trans_le (Finset.mem_filter.mp hx).2.1
    let e : T ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
    have hsub : U.map e ⊆ (h₄ x.1).toFinset := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      have hz' : 1/2 < centreScore r P z.1 := ha.trans_le (Finset.mem_filter.mp hz).2.1
      exact (h₄ x.1).mem_toFinset.mpr (centreScore_centres_close hr P hP.1 hP.2 hz' hx')
    have hh := Finset.card_le_card hsub
    rw [Finset.card_map,← Set.ncard_eq_toFinset_card _ (h₄ x.1)] at hh
    exact hh.trans (hN x.1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty]
    exact Nat.zero_le _

theorem exists_fittedField_fisher_jump_bound_of_score_bound {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (hP : IsProb P) (v w : X)
    {D₀ : ℝ} (hscore : ∀ y, |centreWindow r v y-centreWindow r w y| ≤ D₀)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ x, |deriv (scoreCutoff 0.70 0.75) x| ≤ B)
    (hcutD : ∀ x, |deriv (scoreCutoff 0.55 0.60) x| ≤ B) :
    ∃ T : Finset X,
      (∀ t : ℝ, Function.support (cosetWeight r Λ 0.70 0.75 0.80 (P+t • jump v w)) ⊆ T) ∧
      (∀ t : ℝ, Function.support (cosetWeight r Λ 0.55 0.60 0.65 (P+t • jump v w)) ⊆ T) ∧
      let U := fun Q (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 Q y.1
      let D := fun Q (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 Q j.1.1 *
        cosetLocalFit hr Λ h₄ h₆ Q j.1.1 j.2
      let Y := fun Q => Sum.elim (U Q) (D Q)
      (∑ i, (Dd (jump v w) (fun Q => Y Q i) P)^2 / Y P i) ≤
        (16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2)*(D₀)^2 := by
  let S := P.support ∪ (jump v w).support
  obtain ⟨T,hT⟩ := centreScore_finite_support hr S h₂
  have ht (t : ℝ) : (P+t • jump v w).support ⊆ S :=
    Finsupp.support_add.trans (Finset.union_subset_union le_rfl Finsupp.support_smul)
  have hu (t : ℝ) : Function.support (cosetWeight r Λ 0.70 0.75 0.80 (P+t • jump v w)) ⊆ T := by
    intro z hz
    by_contra hn
    exact hz (cosetWeight_zero (by norm_num) (by rw [hT _ (ht t) z hn]; norm_num))
  have hd (t : ℝ) : Function.support (cosetWeight r Λ 0.55 0.60 0.65 (P+t • jump v w)) ⊆ T := by
    intro z hz
    by_contra hn
    exact hz (cosetWeight_zero (by norm_num) (by rw [hT _ (ht t) z hn]; norm_num))
  refine ⟨T,hu,hd,?_⟩
  have h := fittedField_fisher_jump_of_score_bound hr hΛ h₂ h₄ h₆ P v w hscore T hu hd hB hcutU hcutD
  dsimp only at h ⊢
  refine h.trans ?_
  have hU := card_scoreTransition_le (a := 0.70) (b := 0.75) hr (by norm_num) P hP T h₄ hN
  have hD := card_scoreTransition_le (a := 0.55) (b := 0.60) hr (by norm_num) P hP T h₄ hN
  have hc := add_le_add (show ((Finset.univ.filter _).card:ℝ) ≤ N from Nat.cast_le.mpr hU)
    (show ((Finset.univ.filter _).card:ℝ) ≤ N from Nat.cast_le.mpr hD)
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg (B*(D₀))))
    (Real.exp_nonneg (-(0.05*Λ)))
  calc
    _ ≤ 8*((↑N+↑N)*(B*(D₀))^2*Real.exp (-(0.05*Λ)))+17*(Λ*(D₀)/2)^2 :=
      add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : 0 ≤ (8:ℝ))) le_rfl
    _ = _ := by ring

theorem exists_fittedField_fisher_jump_bound {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (h₂ : ∀ z : X, (ball z (2*r)).Finite) (h₄ : ∀ z : X, (ball z (4*r)).Finite)
    (h₆ : ∀ z : X, (ball z (6*r)).Finite) (P : X →₀ ℝ) (hP : IsProb P) (v w : X)
    {N : ℕ} (hN : ∀ z : X, (ball z (4*r)).ncard ≤ N)
    {B : ℝ} (hB : 0 ≤ B) (hcutU : ∀ x, |deriv (scoreCutoff 0.70 0.75) x| ≤ B)
    (hcutD : ∀ x, |deriv (scoreCutoff 0.55 0.60) x| ≤ B) :
    ∃ T : Finset X,
      (∀ t : ℝ, Function.support (cosetWeight r Λ 0.70 0.75 0.80 (P+t • jump v w)) ⊆ T) ∧
      (∀ t : ℝ, Function.support (cosetWeight r Λ 0.55 0.60 0.65 (P+t • jump v w)) ⊆ T) ∧
      let U := fun Q (y : T) => cosetGibbs r Λ 0.70 0.75 0.80 Q y.1
      let D := fun Q (j : FitIndex T h₆) => cosetGibbs r Λ 0.55 0.60 0.65 Q j.1.1 *
        cosetLocalFit hr Λ h₄ h₆ Q j.1.1 j.2
      let Y := fun Q => Sum.elim (U Q) (D Q)
      (∑ i, (Dd (jump v w) (fun Q => Y Q i) P)^2 / Y P i) ≤
        (16*(N:ℝ)*B^2*Real.exp (-(0.05*Λ))+(17/4)*Λ^2)*(dist v w/r)^2 :=
  exists_fittedField_fisher_jump_bound_of_score_bound hr hΛ h₂ h₄ h₆ P hP v w (centreWindow_diff_le hr v w) hN hB hcutU hcutD

end Bost.LocallyCompact
