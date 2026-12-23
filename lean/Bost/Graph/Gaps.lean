module

public import Bost.LocallyCompact.PositionRanks

@[expose] public section

noncomputable section
open scoped Classical

namespace Bost.Graph

open Bost.Proper.Layers

variable {X : Type*}

def mass (z : EFin X) (k : ℕ) : ℝ := (probabilityLayers z).rankValue k

def gap (z : EFin X) (j : ℕ) : ℝ := j * (mass z j - mass z (j+1))

def heavySet (z : EFin X) (j : ℕ) : Finset X := (probabilityLayers z).rankLabel j

def dist1 (z z' : EFin X) : ℝ := ∑ᶠ x, |z.val x - z'.val x|

theorem gap_eq_rankGap (z : EFin X) (j : ℕ) : gap z j = (probabilityLayers z).rankGap j := rfl

theorem gap_nonneg (z : EFin X) (j : ℕ) : 0 ≤ gap z j := rankGap_nonneg _ j

theorem dist1_nonneg (z z' : EFin X) : 0 ≤ dist1 z z' :=
  finsum_nonneg fun _ => abs_nonneg _

theorem dist1_comm (z z' : EFin X) : dist1 z z' = dist1 z' z := by
  unfold dist1
  congr 1
  funext x
  exact abs_sub_comm _ _

theorem abs_sub_le_dist1 (z z' : EFin X) (a : X) : |z.val a - z'.val a| ≤ dist1 z z' :=
  pointwise_error_le z z' a

theorem abs_gap_sub_le (z z' : EFin X) (j : ℕ) :
    |gap z j - gap z' j| ≤ 2 * j * dist1 z z' := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [gap]
  have h := abs_rankGap_sub_le (probabilityLayers z) (probabilityLayers z') hj (dist1_nonneg z z')
    (fun a => by
      rw [probabilityLayers_profile, probabilityLayers_profile]
      exact abs_sub_le_dist1 z z' a)
  exact h

theorem sum_gap (z : EFin X) {N : ℕ} (hN : z.val.support.ncard ≤ N) :
    ∑ j ∈ Finset.Icc 1 N, gap z j = 1 :=
  sum_rankGap_probability z hN

theorem heavySet_card (z : EFin X) {j : ℕ} (h : 0 < gap z j) : (heavySet z j).card = j :=
  rankLabel_card _ h

theorem heavy (z z' : EFin X) {j : ℕ} (hj : 0 < j) (h : dist1 z z' < gap z j / (2 * j)) :
    0 < gap z' j ∧ heavySet z j = heavySet z' j := by
  set ε := dist1 z z'
  have hε : 0 ≤ ε := dist1_nonneg z z'
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hgz : 0 < gap z j := by
    have := hε.trans_lt h
    exact (div_pos_iff_of_pos_right (by positivity)).mp this
  have hsmall : 2 * j * ε < gap z j := by
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have hgz' : 0 < gap z' j := by
    have := abs_le.mp (abs_gap_sub_le z z' j)
    linarith [this.1]
  refine ⟨hgz', ?_⟩
  let L := probabilityLayers z
  let M := probabilityLayers z'
  have hw : 2 * ε < L.weight (L.rankLabel j) := by
    have he := L.rankGap_eq_rankLabel_weight hgz
    change gap z j = _ at he
    have : (j : ℝ) * (2 * ε) < j * L.weight (L.rankLabel j) := by nlinarith
    exact lt_of_mul_lt_mul_left this hj'.le
  exact eq_of_card_eq_of_profile_error L M (L.rankLabel_mem hgz) (M.rankLabel_mem hgz')
    ((L.rankLabel_card hgz).trans (M.rankLabel_card hgz').symm) hw (fun a => by
      rw [probabilityLayers_profile, probabilityLayers_profile]
      exact abs_sub_le_dist1 z z' a)

section Translate

variable {G : Type*} [Group G] [MulAction G X]

def translate (g : G) (z : EFin X) : EFin X :=
  ⟨fun x => z.val (g⁻¹ • x), fun _ => z.property.1 _,
    z.property.2.1.preimage (MulAction.injective g⁻¹).injOn,
    (finsum_comp_equiv (MulAction.toPerm g⁻¹)).trans z.property.2.2⟩

@[simp] theorem translate_apply (g : G) (z : EFin X) (x : X) :
    (translate g z).val x = z.val (g⁻¹ • x) := rfl

theorem translate_mul (g h : G) (z : EFin X) :
    translate (g * h) z = translate g (translate h z) :=
  Subtype.ext (funext fun x => by simp [mul_smul])

theorem translate_one (z : EFin X) : translate (1 : G) z = z :=
  Subtype.ext (funext fun x => by simp)

private theorem rankValue_eq_of_profile (L M : Bost.Proper.Layers X) (h : L.profile = M.profile) {k : ℕ}
    (hk : 0 < k) : L.rankValue k = M.rankValue k := by
  have := L.abs_rankValue_sub_le M hk le_rfl (fun a => by rw [h, sub_self, abs_zero])
  linarith [abs_nonneg (L.rankValue k - M.rankValue k), abs_le.mp this]

private theorem rankGap_eq_of_profile (L M : Bost.Proper.Layers X) (h : L.profile = M.profile) (j : ℕ) :
    L.rankGap j = M.rankGap j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [rankGap]
  unfold rankGap
  rw [rankValue_eq_of_profile L M h hj, rankValue_eq_of_profile L M h (Nat.succ_pos j)]

private theorem rankValue_relabel (L : Bost.Proper.Layers X) (e : X ≃ X) (k : ℕ) :
    (L.relabel e).rankValue k = L.rankValue k := by
  unfold rankValue relabel
  simp only [Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr
  · ext D
    simp [Equiv.finsetCongr_apply, Finset.card_map]
  · intro D _
    exact congrArg L.weight ((Equiv.symm_apply_eq _).mpr rfl)

private theorem rankGap_relabel (L : Bost.Proper.Layers X) (e : X ≃ X) (j : ℕ) :
    (L.relabel e).rankGap j = L.rankGap j := by
  unfold rankGap
  rw [rankValue_relabel, rankValue_relabel]

private theorem profile_translate (g : G) (z : EFin X) :
    (probabilityLayers (translate g z)).profile =
      ((probabilityLayers z).relabel (MulAction.toPerm g)).profile := by
  funext a
  rw [relabel_profile, probabilityLayers_profile, probabilityLayers_profile]
  rfl

theorem gap_translate (g : G) (z : EFin X) (j : ℕ) : gap (translate g z) j = gap z j := by
  rw [gap_eq_rankGap, gap_eq_rankGap, rankGap_eq_of_profile _ _ (profile_translate g z),
    rankGap_relabel]

theorem heavySet_translate (g : G) (z : EFin X) (j : ℕ) :
    heavySet (translate g z) j = (heavySet z j).map (MulAction.toPerm g).toEmbedding := by
  let L := probabilityLayers z
  let M := probabilityLayers (translate g z)
  let L' := L.relabel (MulAction.toPerm g)
  by_cases hp : 0 < L.rankGap j
  · have hp' : 0 < M.rankGap j := by
      rw [rankGap_eq_of_profile _ _ (profile_translate g z), rankGap_relabel]
      exact hp
    have hmem : (L.rankLabel j).map (MulAction.toPerm g).toEmbedding ∈ L'.sets :=
      Finset.mem_map.mpr ⟨_, L.rankLabel_mem hp, rfl⟩
    have hpos : 2 * (0 : ℝ) < M.weight (M.rankLabel j) := by
      rw [mul_zero]
      exact M.pos _ (M.rankLabel_mem hp')
    have hc : (M.rankLabel j).card = ((L.rankLabel j).map (MulAction.toPerm g).toEmbedding).card := by
      rw [Finset.card_map, M.rankLabel_card hp', L.rankLabel_card hp]
    exact eq_of_card_eq_of_profile_error M L' (M.rankLabel_mem hp') hmem hc hpos (fun a => by
        rw [profile_translate g z, sub_self, abs_zero])
  · have hp' : ¬ 0 < M.rankGap j := by
      rw [rankGap_eq_of_profile _ _ (profile_translate g z), rankGap_relabel]
      exact hp
    change M.rankLabel j = (L.rankLabel j).map _
    rw [rankLabel, dite_eq_right_iff.mpr (fun h => absurd h hp'), rankLabel,
      dite_eq_right_iff.mpr (fun h => absurd h hp), Finset.map_empty]

end Translate

end Bost.Graph
