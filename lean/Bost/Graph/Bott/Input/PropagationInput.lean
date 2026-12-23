module

public import Bost.Graph.Bott.Props

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure WithLp

namespace Bost.Graph.Bott

universe u w

open LocallyCompact in
theorem propagationInput : PropagationInput.{u, w} := by
  intro G _ _ _ _ _ _ _ _ μ _ A _ α _ X _ N z a δ hz hδ
  have hsum : ∀ i, ∑ᶠ x, z i x = 1 := fun i => by
    rw [finsum_eq_sum_of_support_subset _ (Finsupp.fun_support_eq (z i)).subset]
    exact (hz i).2
  let w : Fin N → EFin X := fun i => ⟨fun x => z i x, (hz i).1, (z i).support.finite_toSet.subset (Finsupp.fun_support_eq (z i)).subset,
    hsum i⟩
  let p : Fin N → ProbabilityPosition X := w
  have hL1 : ∀ m m' : X →₀ ℝ, Statement.distL1 m m' = ∑ᶠ x, |m x - m' x| := fun m m' => by
    rw [Statement.distL1, Finsupp.sum]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro x hx
    simp only [Function.mem_support, ne_eq, abs_eq_zero] at hx
    simpa [sub_eq_zero] using hx
  have htr : ∀ (g : G) (m : X →₀ ℝ) (x : X), Statement.translate g m x = m (g⁻¹ • x) := by
    intro g m x
    have h := Finsupp.mapDomain_apply_of_injective (MulAction.injective g) m (g⁻¹ • x)
    rw [smul_inv_smul] at h
    exact h
  have hd1 : ∀ i j, Statement.distL1 (z i) (z j) = dist (p i) (p j) := by
    intro i j
    show _ = ∑ᶠ x, |z i x - z j x|
    exact hL1 _ _
  have hd2 : ∀ i j (g : G),
      Statement.distL1 (z i) (Statement.translate g (z j)) = dist (p i) (g • p j) := by
    intro i j g
    show _ = ∑ᶠ x, |z i x - z j (g⁻¹ • x)|
    rw [hL1]
    exact finsum_congr fun x => by rw [htr]
  have htwo : ∀ q q' : ProbabilityPosition X, dist q q' ≤ 2 := fun q q' => by
    classical
    let U := q.finite_support.toFinset ∪ q'.finite_support.toFinset
    have hq : Function.support q ⊆ U := fun x hx => by simp [U, hx]
    have hq' : Function.support q' ⊆ U := fun x hx => by simp [U, hx]
    have s1 : ∑ x ∈ U, q x = 1 :=
      (finsum_eq_sum_of_support_subset _ hq).symm.trans (show EFin X from q).property.2.2
    have s2 : ∑ x ∈ U, q' x = 1 :=
      (finsum_eq_sum_of_support_subset _ hq').symm.trans (show EFin X from q').property.2.2
    change ProbabilityPosition.distance q q' ≤ 2
    rw [ProbabilityPosition.distance_eq_sum q q' U hq hq']
    calc ∑ x ∈ U, |q x - q' x| ≤ ∑ x ∈ U, (q x + q' x) := Finset.sum_le_sum fun x _ => by
          have h1 : 0 ≤ q x := (show EFin X from q).property.1 x
          have h2 : 0 ≤ q' x := (show EFin X from q').property.1 x
          rw [abs_le]
          constructor <;> linarith
      _ = 2 := by rw [Finset.sum_add_distrib, s1, s2]; norm_num
  obtain ⟨r, ⟨hr0, hr⟩, hrδ⟩ := exists_lt_of_csInf_lt
    (s := {r | 0 ≤ r ∧ Statement.Propagates z r a})
    ⟨2, show (0 : ℝ) ≤ 2 ∧ Statement.Propagates z 2 a from ⟨by norm_num, fun i j =>
      ⟨fun _ => (hd1 i j).trans_le (htwo _ _),
        ae_of_all _ fun g _ => (hd2 i j g).trans_le (htwo _ _)⟩⟩⟩ hδ
  have hp : HaarCrossedProduct.Propagates p r a := by
    intro i j
    refine ⟨?_, ?_⟩
    · by_cases h : (ofLp (a i j)).fst = 0
      · exact Or.inl h
      · exact Or.inr (by rw [← hd1]; exact (hr i j).1 h)
    · refine (hr i j).2.mono fun g hg hgS => ?_
      by_contra hne
      exact hgS (show dist (p i) (g • p j) ≤ r by rw [← hd2]; exact hg hne)
  exact ⟨w, r, hr0, hrδ, fun i x => rfl, hp⟩

end Bost.Graph.Bott
