import Bost.An.Channel.Precision

/-! # Combining the two selectors with the prediction labels -/
open MeasureTheory
noncomputable section
namespace Bost.An.Ch
variable {H : Type} [Group H] {r m : ℕ} {L : WordLen H} {r' N ε : ℝ}

structure Cuts where
  a : ℝ → ℝ
  d : ℝ → ℝ
  ha : Cut a 0.70 0.75
  hd : Cut d 0.58 0.62
  C : ℝ
  nn : 0 ≤ C
  da : ∀ s, (deriv a s)^2 ≤ C*a s
  dd : ∀ s, (deriv d s)^2 ≤ C*d s

theorem cuts : Nonempty Cuts := by
  obtain ⟨a,A,ha,hA,da⟩ := exists_cut (by norm_num : (0.70:ℝ) < 0.75)
  obtain ⟨d,D,hd,hD,dd⟩ := exists_cut (by norm_num : (0.58:ℝ) < 0.62)
  exact ⟨⟨a,d,ha,hd,A+D,add_nonneg hA hD,
    fun s => (da s).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (ha.nonneg s)),
    fun s => (dd s).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (hd.nonneg s))⟩⟩

structure Summary (L : WordLen H) (r : ℕ) (r' N ε : ℝ) (m : ℕ) where
  cuts : Cuts
  T : Tests L r r'
  hr : 1 ≤ r
  hε : 0 < ε
  hε' : ε ≤ 1/1000
  prec : Precision T N ε m

namespace Summary
open Tests
variable (S : Summary L r r' N ε m)

abbrev Lab (L : WordLen H) (r m : ℕ) := H × Option (Word L r m)

@[instance_reducible] def action (L : WordLen H) (r m : ℕ) : MulAction H (Lab L r m) where
  smul g y := (g*y.1,y.2)
  one_smul := by rintro ⟨x,y⟩; change (1*x,y) = (x,y); rw [one_mul]
  mul_smul := by rintro g h ⟨x,y⟩; change (g*h*x,y) = (g*(h*x),y); rw [mul_assoc]

def A (P : H →₀ ℝ) (x : H) := sel L r S.cuts.a N 0.8 P x
def D (P : H →₀ ℝ) (x : H) := sel L r S.cuts.d N 0.66 P x
def W (z : H) (w : Word L r m) (P : H →₀ ℝ) := S.T.prob N w (tr z⁻¹ P)

def Y (P : H →₀ ℝ) (l : Lab L r m) : ℝ :=
  match l.2 with
  | none => S.A P l.1
  | some w => S.D P l.1 * S.W l.1 w P

def testK (x z : H) (w : Word L r m) :=
  if L.len (z⁻¹*x) ≤ 4*r then S.T.obs w (S.T.idx (z⁻¹*x)) else 0

def cross (l k : Lab L r m) := match l.2,k.2 with
  | none,some w => S.testK l.1 k.1 w
  | _,_ => 0

def K (l k : Lab L r m) := (S.cross l k + S.cross k l)/2

theorem ann (P : H →₀ ℝ) (x : H) : 0 ≤ S.A P x :=
  sel_nonneg S.hr S.cuts.ha (by norm_num) P x

theorem dnn (P : H →₀ ℝ) (x : H) : 0 ≤ S.D P x :=
  sel_nonneg S.hr S.cuts.hd (by norm_num) P x

theorem wpos (P : H →₀ ℝ) (x : H) (w : Word L r m) : 0 < S.W x w P :=
  S.T.prob_pos _ _ _

theorem wsum (P : H →₀ ℝ) (z : H) : ∑ w, S.W z w P = 1 := S.T.prob_sum N m _

theorem amass (P : H →₀ ℝ) (U : Finset H) : ∑ x ∈ U, S.A P x ≤ 1 :=
  sum_sel_le S.hr S.cuts.ha (by norm_num) P U

theorem dmass (P : H →₀ ℝ) (U : Finset H) : ∑ x ∈ U, S.D P x ≤ 1 :=
  sum_sel_le S.hr S.cuts.hd (by norm_num) P U

theorem nn (P : H →₀ ℝ) (l : Lab L r m) : 0 ≤ S.Y P l := by
  unfold Y
  split
  · exact S.ann _ _
  · exact mul_nonneg (S.dnn _ _) (S.wpos _ _ _).le

theorem cover (U : Finset H) : ∃ T : Finset H, ∀ P : H →₀ ℝ, P.support ⊆ U →
    ∀ x ∉ T, S.A P x = 0 ∧ S.D P x = 0 := by
  classical
  obtain ⟨T,hT⟩ := sel_LF (L := L) (N := N) (θ := 0.8) S.hr S.cuts.ha (by norm_num) U
  obtain ⟨R,hR⟩ := sel_LF (L := L) (N := N) (θ := 0.66) S.hr S.cuts.hd (by norm_num) U
  exact ⟨T ∪ R,fun P hp x hx => ⟨hT P hp x (fun h => hx (Finset.mem_union_left _ h)),
    hR P hp x (fun h => hx (Finset.mem_union_right _ h))⟩⟩

def box (L : WordLen H) (r m : ℕ) (T : Finset H) : Finset (Lab L r m) :=
  T ×ˢ Finset.univ

theorem outside {T : Finset H} {P : H →₀ ℝ} (ht : ∀ x ∉ T, S.A P x = 0 ∧ S.D P x = 0)
    (l : Lab L r m) (hl : l ∉ box L r m T) : S.Y P l = 0 := by
  have hh := ht l.1 (fun h => hl (Finset.mem_product.mpr ⟨h,Finset.mem_univ _⟩))
  unfold Y; split <;> simp [hh]

theorem smA (x : H) : Sm fun P => S.A P x := Sm_sel S.hr S.cuts.ha (by norm_num) x
theorem smD (x : H) : Sm fun P => S.D P x := Sm_sel S.hr S.cuts.hd (by norm_num) x
theorem smW (x : H) (w : Word L r m) : Sm (S.W x w) := (S.T.prob_sm S.hr S.prec.pos w).tr x⁻¹

theorem sm (l : Lab L r m) : Sm fun P => S.Y P l := by
  rcases l with ⟨x,_|w⟩
  · exact S.smA _
  · exact (S.smD x).mul (S.smW x w)

def field : SmoothField H where
  Lab := Lab L r m
  act := action L r m
  Y := S.Y
  equivar := by
    rintro g P ⟨x,_|w⟩
    · exact sel_tr S.hr S.cuts.ha (by norm_num) g P x
    · change S.D (tr g P) (g*x) * S.W (g*x) w (tr g P) = S.D P x * S.W x w P
      rw [D,sel_tr S.hr S.cuts.hd (by norm_num),W,tr_tr,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
      rfl
  finite_supp := by
    intro U
    obtain ⟨T,hT⟩ := S.cover U
    exact ⟨box L r m T,fun P hp => S.outside (hT P hp)⟩
  smooth := fun U l => S.sm l U
  nonneg := fun P _ => S.nn P

theorem mass (P : H →₀ ℝ) : ∑ᶠ l, S.Y P l ≤ 2 := by
  obtain ⟨T,hT⟩ := S.cover P.support
  rw [finsum_eq_sum_of_support_subset _ (s := box L r m T)]
  · rw [box,Finset.sum_product]
    simp only [Fintype.sum_option,Y,← Finset.mul_sum,S.wsum,mul_one,Finset.sum_add_distrib]
    linarith [S.amass P T,S.dmass P T]
  · exact fun l hl => Classical.byContradiction fun h => hl (S.outside (hT P subset_rfl) l h)

theorem cross_bound (l k : Lab L r m) : |S.cross l k| ≤ 1 := by
  unfold cross; split
  · unfold testK; split
    · exact abs_le.mpr ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (S.T.obs_range _ _).1,(S.T.obs_range _ _).2⟩
    · simp
  all_goals simp

theorem K_bound (l k : Lab L r m) : |S.K l k| ≤ 1 := by
  rw [K,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (S.cross l k) (S.cross k l),S.cross_bound l k,S.cross_bound k l]

theorem cross_left (g : H) (l k : Lab L r m) :
    S.cross (g*l.1,l.2) (g*k.1,k.2) = S.cross l k := by
  rcases l with ⟨x,_|w⟩ <;> rcases k with ⟨y,_|q⟩ <;> simp [cross,testK,mul_assoc]

end Summary
end Bost.An.Ch
