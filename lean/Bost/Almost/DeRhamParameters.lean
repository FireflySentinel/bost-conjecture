module

public import Bost.Lafforgue.Poincare.Theta

@[expose] public section

noncomputable section
open scoped ENNReal unitInterval

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

def pathExponent (p : ℝ) (z : I) : ℝ := (1 - z.val) * p + z.val * 2

theorem continuous_pathExponent (p : ℝ) : Continuous (pathExponent p) := by
  unfold pathExponent
  fun_prop

theorem pathExponent_one_lt {p : ℝ} (hp : 1 < p) (z : I) : 1 < pathExponent p z := by
  have h := z.property
  unfold pathExponent
  change 0 ≤ z.val ∧ z.val ≤ 1 at h
  by_cases hz : z.val = 1
  · rw [hz]
    norm_num
  · nlinarith [mul_pos (sub_pos.mpr (lt_of_le_of_ne h.2 hz)) (sub_pos.mpr hp)]

theorem regionA_weight_path {s β : ℝ} {p : ℝ≥0∞} (hs : C.region s p) (hβ : 0 ≤ β) (z : I) :
    C.regionA s (z.val * β) p := by
  have hz : 0 ≤ z.val * β := mul_nonneg z.property.1 hβ
  exact ⟨hs.2.2.1.le,hz,hs.1,hs.2.1,lt_add_of_pos_of_le hs.2.2.1 hz,
    hs.2.2.2.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hz) ENNReal.toReal_nonneg)⟩

theorem regionA_erase_path {s β : ℝ} {p : ℝ≥0∞} (hs : 0 ≤ s) (hβ : C.region β p) (z : I) :
    C.regionA ((1-z.val)*s) β p := by
  have hz : 0 ≤ (1-z.val)*s := mul_nonneg (sub_nonneg.mpr z.property.2) hs
  exact ⟨hz,hβ.2.2.1.le,hβ.1,hβ.2.1,lt_add_of_le_of_pos hz hβ.2.2.1,
    hβ.2.2.2.trans_le (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hz) ENNReal.toReal_nonneg)⟩

theorem regionA_exponent_path {β p : ℝ} (hp : 1 < p) (hβp : C.region β (ENNReal.ofReal p))
    (hβ₂ : C.region β 2) (z : I) :
    C.regionA 0 β (ENNReal.ofReal (pathExponent p z)) := by
  have hpz := pathExponent_one_lt hp z
  have hpz₀ : 0 ≤ pathExponent p z := by linarith
  have hk := hβp.2.2.2
  have hk₂ := hβ₂.2.2.2
  rw [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hk
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [ht] at hk₂
  refine ⟨le_rfl,hβ₂.2.2.1.le,?_,ENNReal.ofReal_ne_top,?_,?_⟩
  · exact ENNReal.one_lt_ofReal.mpr hpz
  · simpa only [zero_add] using hβ₂.2.2.1
  · rw [zero_add,ENNReal.toReal_ofReal hpz₀]
    have hm : min p 2 ≤ pathExponent p z := by
      unfold pathExponent
      have h₁ := mul_le_mul_of_nonneg_left (min_le_left p 2) (sub_nonneg.mpr z.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right p 2) z.property.1
      nlinarith
    have hc : ((Module.finrank ℝ V : ℝ)-1)*Real.sqrt C.curv < β * min p 2 := by
      rcases le_total p 2 with hp₂ | h₂p
      · simpa only [min_eq_left hp₂] using hk
      · simpa only [min_eq_right h₂p] using hk₂
    exact hc.trans_le (mul_le_mul_of_nonneg_left hm hβ₂.2.2.1.le)

theorem exists_weight_path_endpoint {p : ℝ} (hp : 1 < p) :
    ∃ β > 0, C.region β (ENNReal.ofReal p) ∧ C.region β 2 := by
  let κ : ℝ := ((Module.finrank ℝ V : ℝ)-1) * Real.sqrt C.curv
  let β := |κ| + 1
  have hβ : 0 < β := by dsimp [β]; positivity
  have hk : κ < β := (le_abs_self κ).trans_lt (lt_add_one _)
  refine ⟨β,hβ,⟨ENNReal.one_lt_ofReal.mpr hp,ENNReal.ofReal_ne_top,hβ,?_⟩,⟨by norm_num,by norm_num,hβ,?_⟩⟩
  · change κ < β * (ENNReal.ofReal p).toReal
    rw [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)]
    exact hk.trans_le (le_mul_of_one_le_right hβ.le hp.le)
  · change κ < β * (2 : ℝ≥0∞).toReal
    norm_num
    linarith

theorem exists_initial_graph_exponent {s : ℝ} (hs : 0 < s) :
    ∃ p : ℝ, 1 < p ∧ C.region s (ENNReal.ofReal p) := by
  let κ : ℝ := ((Module.finrank ℝ V : ℝ)-1) * Real.sqrt C.curv
  let p := |κ| / s + 2
  have hκ : 0 ≤ |κ| / s := div_nonneg (abs_nonneg _) hs.le
  have hp : 1 < p := by dsimp [p]; linarith
  refine ⟨p,hp,ENNReal.one_lt_ofReal.mpr hp,ENNReal.ofReal_ne_top,hs,?_⟩
  change κ < s * (ENNReal.ofReal p).toReal
  rw [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)]
  have he : s * p = |κ| + 2*s := by
    dsimp only [p]
    field_simp
  rw [he]
  linarith [le_abs_self κ]

def dualParameter (b : ℝ × Set.Ioi (1 : ℝ)) : ℝ × Set.Ioi (0 : ℝ) :=
  (-b.1,⟨Real.conjExponent b.2.val,(Real.HolderConjugate.conjExponent b.2.property).symm.pos⟩)

theorem continuous_dualParameter : Continuous dualParameter := by
  apply continuous_fst.neg.prodMk
  have h : Continuous fun b : ℝ × Set.Ioi (1 : ℝ) => b.2.val := continuous_subtype_val.comp continuous_snd
  exact (h.div (h.sub continuous_const) (fun b => sub_ne_zero.mpr (ne_of_gt b.2.property))).subtype_mk _

theorem dualParameter_holderConjugate (b : ℝ × Set.Ioi (1 : ℝ)) :
    (ENNReal.ofReal b.2.val).HolderConjugate (ENNReal.ofReal (dualParameter b).2.val) := by
  have hr := Real.HolderConjugate.conjExponent b.2.property
  apply ENNReal.HolderConjugate.of_toReal
  change (ENNReal.ofReal b.2.val).toReal.HolderConjugate (ENNReal.ofReal (Real.conjExponent b.2.val)).toReal
  rw [ENNReal.toReal_ofReal hr.pos.le,ENNReal.toReal_ofReal hr.symm.pos.le]
  exact hr

end Bost.Lafforgue.Chart

namespace Bost.Lafforgue.Chart

open Set
open scoped ENNReal unitInterval

def deRhamPathRamp (k : ℝ) (z : I) : I := projIcc 0 1 zero_le_one (3*z.val-k)

theorem continuous_deRhamPathRamp (k : ℝ) : Continuous (deRhamPathRamp k) :=
  continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

private theorem deRhamPathRamp_eq_zero (k : ℝ) (z : I) (hz : 3*z.val≤k) : deRhamPathRamp k z=0 :=
  projIcc_of_le_left zero_le_one (sub_nonpos.mpr hz)

private theorem deRhamPathRamp_eq_one (k : ℝ) (z : I) (hz : k+1≤3*z.val) : deRhamPathRamp k z=1 :=
  projIcc_of_right_le zero_le_one (le_sub_iff_add_le.mpr (by linarith))

def deRhamPathWeight (s : ℝ) (z : I) : ℝ := (1-(deRhamPathRamp 1 z).val)*s

def deRhamPathTwist (β : ℝ) (z : I) : ℝ := (deRhamPathRamp 0 z).val*β

def deRhamPathExponent (p : ℝ) (z : I) : ℝ := pathExponent p (deRhamPathRamp 2 z)

def deRhamPathDualExponent (p : ℝ) (z : I) : ℝ := Real.conjExponent (deRhamPathExponent p z)

theorem continuous_deRhamPathWeight (s : ℝ) : Continuous (deRhamPathWeight s) :=
  (continuous_const.sub (continuous_subtype_val.comp (continuous_deRhamPathRamp 1))).mul continuous_const

theorem continuous_deRhamPathTwist (β : ℝ) : Continuous (deRhamPathTwist β) :=
  (continuous_subtype_val.comp (continuous_deRhamPathRamp 0)).mul continuous_const

theorem continuous_deRhamPathExponent (p : ℝ) : Continuous (deRhamPathExponent p) :=
  (continuous_pathExponent p).comp (continuous_deRhamPathRamp 2)

theorem deRhamPathExponent_one_lt {p : ℝ} (hp : 1 < p) (z : I) : 1 < deRhamPathExponent p z :=
  pathExponent_one_lt hp (deRhamPathRamp 2 z)

theorem deRhamPathDualExponent_one_lt {p : ℝ} (hp : 1 < p) (z : I) : 1 < deRhamPathDualExponent p z :=
  (Real.HolderConjugate.conjExponent (deRhamPathExponent_one_lt hp z)).symm.lt

theorem continuous_deRhamPathDualExponent {p : ℝ} (hp : 1 < p) :
    Continuous (deRhamPathDualExponent p) :=
  (continuous_deRhamPathExponent p).div ((continuous_deRhamPathExponent p).sub continuous_const)
    (fun z => sub_ne_zero.mpr (deRhamPathExponent_one_lt hp z).ne')

theorem deRhamPath_holderConjugate {p : ℝ} (hp : 1 < p) (z : I) :
    (ENNReal.ofReal (deRhamPathExponent p z)).HolderConjugate (ENNReal.ofReal (deRhamPathDualExponent p z)) :=
  dualParameter_holderConjugate (0,⟨deRhamPathExponent p z,deRhamPathExponent_one_lt hp z⟩)

theorem deRhamPathWeight_nonneg {s : ℝ} (hs : 0≤s) (z : I) : 0≤deRhamPathWeight s z :=
  mul_nonneg (sub_nonneg.mpr (deRhamPathRamp 1 z).property.2) hs

theorem deRhamPathWeight_le {s : ℝ} (hs : 0≤s) (z : I) : deRhamPathWeight s z≤s := by
  have h := (deRhamPathRamp 1 z).property.1
  unfold deRhamPathWeight
  exact mul_le_of_le_one_left hs (sub_le_self _ h)

@[simp] theorem deRhamPathTwist_zero (β : ℝ) : deRhamPathTwist β 0=0 := by
  rw [deRhamPathTwist,deRhamPathRamp_eq_zero 0 0 (by norm_num)]
  norm_num

@[simp] theorem deRhamPathWeight_one (s : ℝ) : deRhamPathWeight s 1=0 := by
  rw [deRhamPathWeight,deRhamPathRamp_eq_one 1 1 (by norm_num)]
  norm_num

@[simp] theorem deRhamPathTwist_one (β : ℝ) : deRhamPathTwist β 1=β := by
  rw [deRhamPathTwist,deRhamPathRamp_eq_one 0 1 (by norm_num)]
  norm_num

@[simp] theorem deRhamPathExponent_one (p : ℝ) : deRhamPathExponent p 1=2 := by
  rw [deRhamPathExponent,deRhamPathRamp_eq_one 2 1 (by norm_num)]
  norm_num [pathExponent]

@[simp] theorem deRhamPathDualExponent_one (p : ℝ) : deRhamPathDualExponent p 1=2 := by
  rw [deRhamPathDualExponent,deRhamPathExponent_one]
  exact Real.HolderConjugate.two_two.conjExponent_eq

theorem deRhamPath_fixed_twist_or_fixed_weight_exponent (s β p : ℝ) (z : I) :
    deRhamPathTwist β z=β ∨ deRhamPathWeight s z=s ∧ deRhamPathExponent p z=p := by
  by_cases h : 3*z.val≤1
  · right
    have h₂ : 3*z.val≤2 := h.trans (by norm_num)
    rw [deRhamPathWeight,deRhamPathExponent,deRhamPathRamp_eq_zero 1 z h,deRhamPathRamp_eq_zero 2 z h₂]
    norm_num [pathExponent]
  · left
    rw [deRhamPathTwist,deRhamPathRamp_eq_one 0 z (by linarith [lt_of_not_ge h])]
    norm_num

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

theorem deRhamPath_region {s β p : ℝ} (hp : 1 < p) (hs : C.region s (ENNReal.ofReal p))
    (hβp : C.region β (ENNReal.ofReal p)) (hβ₂ : C.region β 2) (z : I) :
    C.regionA (deRhamPathWeight s z) (deRhamPathTwist β z) (ENNReal.ofReal (deRhamPathExponent p z)) := by
  by_cases h₁ : 3*z.val≤1
  · have h₂ : deRhamPathRamp 2 z=0 := deRhamPathRamp_eq_zero 2 z (by linarith)
    rw [deRhamPathWeight,deRhamPathExponent,deRhamPathRamp_eq_zero 1 z h₁,h₂]
    simpa only [deRhamPathTwist,Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero,pathExponent] using
      C.regionA_weight_path hs hβ₂.2.2.1.le (deRhamPathRamp 0 z)
  · have h₀ : deRhamPathRamp 0 z=1 := deRhamPathRamp_eq_one 0 z (by linarith [lt_of_not_ge h₁])
    by_cases h₂ : 3*z.val≤2
    · rw [deRhamPathTwist,deRhamPathExponent,h₀,deRhamPathRamp_eq_zero 2 z h₂]
      simpa only [deRhamPathWeight,Set.Icc.coe_one,Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero,pathExponent] using
        C.regionA_erase_path hs.2.2.1.le hβp (deRhamPathRamp 1 z)
    · have h₂' : deRhamPathRamp 1 z=1 :=
        deRhamPathRamp_eq_one 1 z (by linarith [lt_of_not_ge h₂])
      rw [deRhamPathWeight,deRhamPathTwist,h₂',h₀]
      simpa only [Set.Icc.coe_one,sub_self,zero_mul,one_mul,deRhamPathExponent] using
        C.regionA_exponent_path hp hβp hβ₂ (deRhamPathRamp 2 z)

theorem exists_deRhamPathExponent {s β : ℝ} (hs : 0 < s) (hβ : C.region β 2) :
    ∃ p : ℝ, 1 < p ∧ C.region s (ENNReal.ofReal p) ∧ C.region β (ENNReal.ofReal p) := by
  obtain ⟨r,hr,hsr⟩ := C.exists_initial_graph_exponent hs
  let p := max r 2
  have hp : 1 < p := hr.trans_le (le_max_left _ _)
  have h (t a : ℝ) (ha : 0 ≤ a) (hap : a ≤ p) (ht : C.region t (ENNReal.ofReal a)) :
      C.region t (ENNReal.ofReal p) := by
    refine ⟨ENNReal.one_lt_ofReal.mpr hp,ENNReal.ofReal_ne_top,ht.2.2.1,?_⟩
    have hlt := ht.2.2.2
    rw [ENNReal.toReal_ofReal ha] at hlt
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hp.le)]
    exact hlt.trans_le (mul_le_mul_of_nonneg_left hap ht.2.2.1.le)
  refine ⟨p,hp,h s r (zero_lt_one.trans hr).le (le_max_left _ _) hsr,?_⟩
  have he : ENNReal.ofReal 2=(2 : ℝ≥0∞) := by norm_num
  exact h β 2 (by norm_num) (le_max_right _ _) (he.symm ▸ hβ)

end Bost.Lafforgue.Chart
