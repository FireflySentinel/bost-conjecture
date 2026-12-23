module

public import Bost.KK.RealTensor.Interval

@[expose] public noncomputable section

open scoped TensorProduct

namespace Bost.KK.RealTensor

universe u

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] {E A : Type u}
  [NonUnitalNormedRing E] [StarRing E] [CStarRing E] [NormedSpace ℝ E] [StarModule ℝ E]
  [IsScalarTower ℝ E E] [SMulCommClass ℝ E E] [CompleteSpace E]
  [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace ℝ A] [StarModule ℝ A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]

theorem norm_le_of_central_square {w z : Carrier C(T, E) A} {c : ℝ} (hc : 0 ≤ c)
    {ι : Type*} [Fintype ι] (y : ι → Carrier C(T, E) A)
    (h : star w * w + ∑ i, star (y i) * y i = (c ^ 2) • (star z * z)) : ‖w‖ ≤ c * ‖z‖ := by
  let : PartialOrder (Ambient C(T, E) A) := CStarAlgebra.spectralOrder _
  have : StarOrderedRing (Ambient C(T, E) A) := CStarAlgebra.spectralOrderedRing _
  have hle : star (w : Ambient C(T, E) A) * w ≤ ((c ^ 2) • (star z * z) : Carrier C(T, E) A) := by
    rw [← h]
    refine le_add_of_nonneg_right ?_
    change 0 ≤ (subalgebra C(T, E) A).subtype (∑ i, star (y i) * y i)
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => star_mul_self_nonneg (y i : Ambient C(T, E) A)
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
    (star_mul_self_nonneg (w : Ambient C(T, E) A))
  rw [CStarRing.norm_star_mul_self] at hn
  change ‖w‖ * ‖w‖ ≤ ‖(c ^ 2) • (star z * z)‖ at hn
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg c)] at hn
  have hz : ‖star z * z‖ = ‖z‖ * ‖z‖ := CStarRing.norm_star_mul_self
  rw [hz] at hn
  nlinarith [norm_nonneg w, mul_nonneg hc (norm_nonneg z)]

theorem norm_sum_central_le {ι : Type*} [Fintype ι] (g : ι → C(T, ℝ))
    (hg : ∑ i, g i * g i = 1) (u : ι → Carrier C(T, E) A) {c : ℝ} (hc : 0 ≤ c)
    (hu : ∀ i, ‖u i‖ ≤ c) :
    ‖∑ i, centralMultiplier (g i * g i) (u i)‖ ≤ c := by
  have : Fact (Statement.IsCStar ℝ (Carrier C(T, E) A)) := ⟨isCStar _ _⟩
  let M (i : ι) := centralMultiplier (T := T) (E := E) (A := A) (g i)
  let w := ∑ i, M i (M i (u i))
  have hw : w = ∑ i, centralMultiplier (g i * g i) (u i) :=
    Finset.sum_congr rfl fun i _ => centralMultiplier_comp (g i) (g i) (u i)
  have hsum (x : Carrier C(T, E) A) : ∑ i, M i (M i x) = x := by
    have h : ∑ i, M i (M i x) = centralMultiplier (∑ i, g i * g i) x := by
      rw [centralMultiplier_sum]
      exact Finset.sum_congr rfl fun i _ => centralMultiplier_comp (g i) (g i) x
    rw [h, hg, centralMultiplier_one]
  have hdef (i : ι) : ∃ f : Carrier C(T, E) A,
      star f = f ∧ f * f - (2 * c) • f + star (u i) * u i = 0 :=
    exists_defect_of_le (u i) hc (hu i)
  choose f hfs hf using hdef
  have hbound (z : Carrier C(T, E) A) : ‖w * z‖ ≤ c * ‖z‖ := by
    let v (i : ι) : Carrier C(T, E) A := u i * z
    let q (i : ι) : Carrier C(T, E) A := c • z - f i * z
    have hsq (i : ι) : star (v i) * v i + star (q i) * q i = (c ^ 2) • (star z * z) := by
      have h' : star (u i) * u i = (2 * c) • f i - f i * f i := by
        rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← hf i]
        abel
      have h₁ : star (v i) * v i = star z * (star (u i) * u i * z) := by
        change star (u i * z) * (u i * z) = _
        rw [star_mul, mul_assoc, mul_assoc]
      have h₂ : star (q i) * q i = (c ^ 2) • (star z * z) - (2 * c) • (star z * (f i * z)) +
          star z * (f i * f i * z) := by
        change star (c • z - f i * z) * (c • z - f i * z) = _
        rw [star_sub, star_smul, star_mul, hfs i, star_trivial]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
        module
      rw [h₁, h₂, h', sub_mul, smul_mul_assoc, mul_sub, mul_smul_comm]
      module
    let y : ι × ι ⊕ ι → Carrier C(T, E) A :=
      Sum.elim (fun p => (Real.sqrt 2)⁻¹ • (M p.1 (M p.2 (v p.1 - v p.2))))
        (fun i => M i (q i))
    have hwz : w * z = ∑ i, M i (M i (v i)) := by
      change (∑ i, M i (M i (u i))) * z = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      change M i (M i (u i)) * z = M i (M i (u i * z))
      rw [centralMultiplier_left, centralMultiplier_left]
    have hmm (i j : ι) (a b : Carrier C(T, E) A) :
        star (M i (M j a)) * M i (M j b) = M i (M i (M j (M j (star a * b)))) := by
      change star (centralMultiplier (g i) (centralMultiplier (g j) a)) *
          centralMultiplier (g i) (centralMultiplier (g j) b) =
        centralMultiplier (g i) (centralMultiplier (g i)
          (centralMultiplier (g j) (centralMultiplier (g j) (star a * b))))
      rw [centralMultiplier_star, centralMultiplier_star, ← centralMultiplier_left,
        ← centralMultiplier_right, ← centralMultiplier_left, ← centralMultiplier_right]
    have hm (i : ι) (a b : Carrier C(T, E) A) :
        star (M i a) * M i b = M i (M i (star a * b)) := by
      change star (centralMultiplier (g i) a) * centralMultiplier (g i) b =
        centralMultiplier (g i) (centralMultiplier (g i) (star a * b))
      rw [centralMultiplier_star, ← centralMultiplier_left, ← centralMultiplier_right]
    have hconv : star (w * z) * (w * z) +
        ∑ p : ι × ι, star (y (.inl p)) * y (.inl p) = ∑ i, M i (M i (star (v i) * v i)) := by
      let F (i j : ι) (x : Carrier C(T, E) A) := M i (M i (M j (M j x)))
      have hF (i j : ι) (x : Carrier C(T, E) A) : F i j x = F j i x := by
        change centralMultiplier (g i) (centralMultiplier (g i)
            (centralMultiplier (g j) (centralMultiplier (g j) x))) =
          centralMultiplier (g j) (centralMultiplier (g j)
            (centralMultiplier (g i) (centralMultiplier (g i) x)))
        simp only [centralMultiplier_comp]
        congr 1
        ring_nf
      have hF₁ (i : ι) (x : Carrier C(T, E) A) : ∑ j, F i j x = M i (M i x) := by
        change ∑ j, M i (M i (M j (M j x))) = M i (M i x)
        rw [← map_sum, ← map_sum, hsum]
      have h₁ : star (w * z) * (w * z) = ∑ i, ∑ j, F i j (star (v i) * v j) := by
        rw [hwz, star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change star (M i (M i (v i))) * M j (M j (v j)) = F i j (star (v i) * v j)
        change star (centralMultiplier (g i) (centralMultiplier (g i) (v i))) *
            centralMultiplier (g j) (centralMultiplier (g j) (v j)) =
          centralMultiplier (g i) (centralMultiplier (g i)
            (centralMultiplier (g j) (centralMultiplier (g j) (star (v i) * v j))))
        rw [centralMultiplier_star, centralMultiplier_star, ← centralMultiplier_left,
          ← centralMultiplier_left, ← centralMultiplier_right, ← centralMultiplier_right]
      have h₂ : ∑ p : ι × ι, star (y (.inl p)) * y (.inl p) =
          (2⁻¹ : ℝ) • ∑ i, ∑ j, (F i j (star (v i) * v i) - F i j (star (v i) * v j) -
            F i j (star (v j) * v i) + F i j (star (v j) * v j)) := by
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hs : ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) = 2⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
        change star ((Real.sqrt 2)⁻¹ • (M i (M j (v i - v j)))) *
            ((Real.sqrt 2)⁻¹ • (M i (M j (v i - v j)))) = _
        rw [star_smul, star_trivial, smul_mul_smul_comm, hs, hmm, star_sub, sub_mul, mul_sub,
          mul_sub]
        simp only [F, map_sub]
        congr 1
        abel
      have h₃ : ∑ i, ∑ j, F i j (star (v i) * v i) = ∑ i, M i (M i (star (v i) * v i)) :=
        Finset.sum_congr rfl fun i _ => hF₁ i _
      have h₄ : ∑ i, ∑ j, F i j (star (v j) * v j) = ∑ i, M i (M i (star (v i) * v i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hF₁ j]
        exact Finset.sum_congr rfl fun i _ => hF i j _
      have h₅ : ∑ i, ∑ j, F i j (star (v j) * v i) = ∑ i, ∑ j, F i j (star (v i) * v j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hF i j _
      rw [h₁, h₂]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h₃, h₄, h₅]
      module
    refine norm_le_of_central_square hc y ?_
    rw [Fintype.sum_sum_type, ← add_assoc, hconv]
    change (∑ i, M i (M i (star (v i) * v i))) + ∑ i, star (M i (q i)) * M i (q i) = _
    rw [show ∑ i, star (M i (q i)) * M i (q i) = ∑ i, M i (M i (star (q i) * q i)) from
        Finset.sum_congr rfl fun i _ => hm i _ _, ← Finset.sum_add_distrib]
    rw [← hsum ((c ^ 2) • (star z * z))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add, ← map_add, hsq]
  rw [← hw]
  have h₁ : ‖w * star w‖ = ‖w‖ * ‖w‖ := CStarRing.norm_self_mul_star
  have h₂ : ‖star w‖ = ‖w‖ := norm_star w
  have h : ‖w‖ * ‖w‖ ≤ c * ‖w‖ :=
    le_of_eq_of_le h₁.symm ((hbound (star w)).trans_eq (congrArg (c * ·) h₂))
  rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
  · rw [← h0]
    exact hc
  · exact le_of_mul_le_mul_right h h0

end Bost.KK.RealTensor
