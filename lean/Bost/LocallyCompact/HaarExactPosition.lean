module

public import Bost.LocallyCompact.HaarTransportSupport
public import Bost.LocallyCompact.PositionRanks

@[expose] public section

noncomputable section
open scoped Pointwise Classical
open Filter MeasureTheory MeasureTheory.Measure
open Bost.Proper.Layers

namespace Bost.LocallyCompact

variable {𝕜 G A X ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  {α : IsometricAction 𝕜 G A} [α.StronglyContinuous] {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ]
  [Fintype ι] [DecidableEq ι] [MulAction G X]

def rankPosition (J : Finset ℕ) (z : ι → EFin X) (i : ι) (j : ↥J) : Finset X :=
  (probabilityLayers (z i)).rankLabel j.val

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem transport_rankPosition_antitone (z : ι → EFin X) {J K : Finset ℕ} (h : J ⊆ K) :
    HaarCrossedProduct.transportSubalgebra (α := α) (μ := μ) (rankPosition K z) ≤
      HaarCrossedProduct.transportSubalgebra (α := α) (μ := μ) (rankPosition J z) := by
  intro M hM i k
  filter_upwards [hM i k] with g hg hn
  apply hg
  intro he
  apply hn
  funext j
  exact congrFun he ⟨j.val,h j.property⟩

omit [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A] in
omit [IsScalarTower ℝ 𝕜 A] in
theorem mem_transportSubalgebra_of_window (m : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.Icc 1 m)
    (z : ι → EFin X) {δ : ℝ} (hδ : 0 < δ)
    (M : Matrix ι ι (HaarCrossedProduct α μ))
    (hM : ∀ i k, ∀ᵐ g ∂μ, M i k g ≠ 0 →
      (∀ a, |(z i).val a - (z k).val (g⁻¹ • a)| ≤ δ / m) ∧
      (∀ j ∈ J, 3 * δ < (probabilityLayers (z i)).rankGap j ∧
        3 * δ < (probabilityLayers (z k)).rankGap j)) :
    M ∈ HaarCrossedProduct.transportSubalgebra (rankPosition J z) := by
  intro i k
  filter_upwards [hM i k] with g hg hno
  by_contra hz
  obtain ⟨hclose,hgap⟩ := hg hz
  apply hno
  change g • rankPosition J z k = rankPosition J z i
  funext j
  have hj₀ := (Finset.mem_Icc.mp (hJ j.property)).1
  have hjm := (Finset.mem_Icc.mp (hJ j.property)).2
  have hm : (0 : ℝ) < m := by exact_mod_cast hj₀.trans hjm
  obtain ⟨h₁,h₂⟩ := hgap j.val j.property
  let L := probabilityLayers (z i)
  let R := probabilityLayers (z k)
  have hL : 0 < L.rankGap j.val := (by positivity : 0 < 3 * δ).trans h₁
  have hR : 0 < R.rankGap j.val := (by positivity : 0 < 3 * δ).trans h₂
  have hwide : 2 * (δ / m) < L.weight (L.rankLabel j.val) := by
    have hj : (0 : ℝ) < j.val := by exact_mod_cast hj₀
    have hjm' : (j.val : ℝ) ≤ m := by exact_mod_cast hjm
    have hsmall : (j.val : ℝ) * (δ / m) ≤ δ := by
      calc
        _ ≤ (m : ℝ) * (δ / m) := mul_le_mul_of_nonneg_right hjm' (div_nonneg hδ.le hm.le)
        _ = δ := mul_div_cancel₀ _ hm.ne'
    apply lt_of_mul_lt_mul_left _ hj.le
    rw [← L.rankGap_eq_rankLabel_weight hL]
    nlinarith
  let e : X ≃ X := MulAction.toPerm g
  have he : L.rankLabel j.val = e.finsetCongr (R.rankLabel j.val) := by
    refine eq_relabel_of_card_eq_of_profile_error L R e (L.rankLabel_mem hL) (R.rankLabel_mem hR)
      (by rw [L.rankLabel_card hL, R.rankLabel_card hR]) hwide ?_
    intro a
    change |(probabilityLayers (z i)).profile a -
      (probabilityLayers (z k)).profile (g⁻¹ • a)| ≤ δ / m
    rw [probabilityLayers_profile, probabilityLayers_profile]
    exact hclose a
  change g • R.rankLabel j.val = L.rankLabel j.val
  rw [he]
  ext a
  simp only [Equiv.finsetCongr_apply, Finset.mem_map, Finset.mem_smul_finset]
  rfl

end Bost.LocallyCompact
