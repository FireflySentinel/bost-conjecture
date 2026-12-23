module

public import Bost.Lafforgue.Poincare.TransposeDual
public import Bost.Lafforgue.Poincare.ActionPairing

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace Bost.Lafforgue

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]

namespace Chart

variable (C : Chart V Q)

noncomputable def hatEmbed (s : ℝ) (p : ℝ≥0∞) : (ℂ × C.wLp s p) →ₗ[ℂ] (ℂ × C.Amb) :=
  LinearMap.prodMap LinearMap.id (C.wLp s p).subtype

theorem hatEmbed_apply {s : ℝ} {p : ℝ≥0∞} (x : ℂ × C.wLp s p) : C.hatEmbed s p x = (x.1, (x.2 : C.Amb)) := rfl

theorem hatEmbed_injective (s : ℝ) (p : ℝ≥0∞) : Function.Injective (C.hatEmbed s p) := by
  intro x y h
  rw [C.hatEmbed_apply, C.hatEmbed_apply] at h
  exact Prod.ext (congrArg (fun v : ℂ × C.Amb => v.1) h)
    (Subtype.ext (congrArg (fun v : ℂ × C.Amb => v.2) h))

noncomputable def hatAct (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : Q) :
    (ℂ × C.wLp s p) →ₗ[ℂ] (ℂ × C.wLp s p) := LinearMap.prodMap LinearMap.id (C.actLin s p g)

theorem hatAct_embed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (g : Q) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatAct s p g x) = (x.1, C.actAmb g x.2) := rfl

theorem hatConjEmbed {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : (ℂ × C.wLp s p) →ₗ[ℂ] (ℂ × C.wLp s p)) (U : ℂ × C.Amb → ℂ × C.Amb)
    (hT : ∀ x, C.hatEmbed s p (T x) = U (C.hatEmbed s p x)) (g : Q) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatAct s p g (T (C.hatAct s p g⁻¹ x))) = C.conjOp U g (C.hatEmbed s p x) := by
  calc C.hatEmbed s p (C.hatAct s p g (T (C.hatAct s p g⁻¹ x))) =
      ((C.hatEmbed s p (T (C.hatAct s p g⁻¹ x))).1,
        C.actAmb g (C.hatEmbed s p (T (C.hatAct s p g⁻¹ x))).2) := rfl
    _ = _ := by rw [hT, C.hatAct_embed, C.hatEmbed_apply]; rfl

theorem hatAct_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (g : Q) (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (C.hatAct (-s) q g y) x = C.hatPair y (C.hatAct s p g⁻¹ x) := by
  change y.1 * x.1 + C.pairing (C.actAmb g y.2 : C.Amb) x.2 =
    y.1 * x.1 + C.pairing (y.2 : C.Amb) (C.actAmb g⁻¹ x.2)
  have h := C.pt_pairing_actAmb g (y.2 : C.Amb) (C.actAmb g⁻¹ x.2)
  rw [C.pt_actAmb_mul, mul_inv_cancel, C.pt_actAmb_one] at h
  rw [h]

theorem hatConj_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (J : (ℂ × C.wLp s p) → (ℂ × C.wLp s p))
    (Jt : (ℂ × C.wLp (-s) q) → (ℂ × C.wLp (-s) q))
    (hJ : ∀ y x, C.hatPair (Jt y) x = C.hatPair y (J x))
    (g : Q) (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) :
    C.hatPair (C.hatAct (-s) q g (Jt (C.hatAct (-s) q g⁻¹ y))) x =
      C.hatPair y (C.hatAct s p g (J (C.hatAct s p g⁻¹ x))) := by
  calc C.hatPair (C.hatAct (-s) q g (Jt (C.hatAct (-s) q g⁻¹ y))) x =
      C.hatPair (Jt (C.hatAct (-s) q g⁻¹ y)) (C.hatAct s p g⁻¹ x) := C.hatAct_pair g _ _
    _ = C.hatPair (C.hatAct (-s) q g⁻¹ y) (J (C.hatAct s p g⁻¹ x)) := hJ _ _
    _ = C.hatPair y (C.hatAct s p g (J (C.hatAct s p g⁻¹ x))) := by
      simpa only [inv_inv] using C.hatAct_pair g⁻¹ y (J (C.hatAct s p g⁻¹ x))

theorem hatPair_eq_pairHat {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (y : ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) : C.hatPair y x = C.pairHat (C.hatEmbed (-s) q y) (C.hatEmbed s p x) := rfl

theorem testF_aesm {f : V → Lam V} (hf : C.IsTestF f) : AEStronglyMeasurable f C.vol := by
  obtain ⟨ω,hω,rfl⟩ := hf
  exact (C.pt_isTest_continuous ω hω).aestronglyMeasurable

noncomputable def hatTest (s : ℝ) (p : ℝ≥0∞) (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) : ℂ × C.wLp s p :=
  (a.1, ⟨C.ambOf a.2, by obtain ⟨ω,hω,ha'⟩ := ha; rw [ha']; exact C.pt_test_mem ω hω s p⟩)

theorem hatTest_embed (s : ℝ) (p : ℝ≥0∞) (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) :
    C.hatEmbed s p (C.hatTest s p a ha) = (a.1, C.ambOf a.2) := rfl

theorem hatTest_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) (x : ℂ × C.wLp s p) :
    C.hatPair (C.hatTest (-s) q a ha) x = a.1 * x.1 + C.pairing a.2 x.2 := by
  unfold hatPair pairing
  congr 1
  exact integral_congr_ae ((C.pt_coe_ambOf (C.testF_aesm ha)).mono fun z hz => by
    change Lam.bil V (C.ambOf a.2 z) ((x.2 : C.Amb) z) = _
    rw [hz])

noncomputable def hatRankLin {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a : Fin N → ℂ × C.wLp s p) (b : Fin N → ℂ × C.wLp (-s) q) (c : Fin N → ℂ) :
    (ℂ × C.wLp s p) →ₗ[ℂ] (ℂ × C.wLp s p) :=
  ∑ i, ((C.hatPairCLM (b i)).toLinearMap).smulRight (c i • a i)

theorem hatRankLin_apply {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a : Fin N → ℂ × C.wLp s p) (b : Fin N → ℂ × C.wLp (-s) q) (c : Fin N → ℂ)
    (x : ℂ × C.wLp s p) : C.hatRankLin a b c x = ∑ i, (C.hatPair (b i) x) • (c i • a i) := by
  simp only [hatRankLin, LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, C.hatPairCLM_apply]

theorem hatRankLin_embed {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i, C.IsTestF (a i).2)
    (hb : ∀ i, C.IsTestF (b i).2) (c : Fin N → ℂ) (x : ℂ × C.wLp s p) :
    C.hatEmbed s p (C.hatRankLin (fun i => C.hatTest s p (a i) (ha i))
      (fun i => C.hatTest (-s) q (b i) (hb i)) c x) =
      C.finRankOp (fun i => c i • a i) b (C.hatEmbed s p x) := by
  rw [C.hatRankLin_apply, map_sum]
  simp only [ C.hatTest_pair, C.hatEmbed_apply, finRankOp]
  apply Prod.ext
  · simp [Prod.fst_sum, smul_eq_mul, hatTest]
  · simp only [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ • (c i • C.ambOf (a i).2) = _ • C.ambOf (c i • (a i).2)
    rw [C.pt_ambOf_smul _ (C.testF_aesm (ha i))]

theorem hatPair_sum_left {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (u : Fin N → ℂ × C.wLp (-s) q) (x : ℂ × C.wLp s p) (S : Finset (Fin N)) :
    C.hatPair (∑ i ∈ S, u i) x = ∑ i ∈ S, C.hatPair (u i) x := by
  induction S using Finset.induction_on with
  | empty => simp [C.hatPair_zero_left]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, C.hatPair_add_left, ih]

theorem hatTest_pair_right {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (a : ℂ × (V → Lam V)) (ha : C.IsTestF a.2) (y : ℂ × C.wLp (-s) q) :
    C.hatPair y (C.hatTest s p a ha) = a.1 * y.1 + C.pairing a.2 y.2 := by
  unfold hatPair pairing
  change y.1 * a.1 + (∫ z, Lam.bil V ((y.2 : C.Amb) z) (C.ambOf a.2 z) ∂C.vol) = _
  rw [mul_comm y.1 a.1]
  congr 1
  exact integral_congr_ae ((C.pt_coe_ambOf (C.testF_aesm ha)).mono fun z hz => by
    change Lam.bil V ((y.2 : C.Amb) z) (C.ambOf a.2 z) = _
    rw [hz, Lam.bil_comm])

noncomputable def hatPairLeftLin {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (x : ℂ × C.wLp s p) : (ℂ × C.wLp (-s) q) →ₗ[ℂ] ℂ where
  toFun y := C.hatPair y x
  map_add' y z := C.hatPair_add_left y z x
  map_smul' a y := C.hatPair_smul_left a y x

noncomputable def hatRankDualLin {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a : Fin N → ℂ × C.wLp s p) (b : Fin N → ℂ × C.wLp (-s) q) (c : Fin N → ℂ) :
    (ℂ × C.wLp (-s) q) →ₗ[ℂ] (ℂ × C.wLp (-s) q) :=
  ∑ i, (C.hatPairLeftLin (a i)).smulRight (c i • b i)

theorem hatRankDualLin_apply {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a : Fin N → ℂ × C.wLp s p) (b : Fin N → ℂ × C.wLp (-s) q) (c : Fin N → ℂ)
    (y : ℂ × C.wLp (-s) q) : C.hatRankDualLin a b c y = ∑ i, (C.hatPair y (a i)) • (c i • b i) := by
  simp only [hatRankDualLin, LinearMap.sum_apply, LinearMap.smulRight_apply, hatPairLeftLin, LinearMap.coe_mk,
    AddHom.coe_mk]

theorem hatRankDualLin_embed {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a b : Fin N → ℂ × (V → Lam V)) (ha : ∀ i, C.IsTestF (a i).2)
    (hb : ∀ i, C.IsTestF (b i).2) (c : Fin N → ℂ) (y : ℂ × C.wLp (-s) q) :
    C.hatEmbed (-s) q (C.hatRankDualLin (fun i => C.hatTest s p (a i) (ha i))
      (fun i => C.hatTest (-s) q (b i) (hb i)) c y) =
      C.finRankOp (fun i => c i • b i) a (C.hatEmbed (-s) q y) := by
  rw [C.hatRankDualLin_apply, map_sum]
  simp only [ C.hatTest_pair_right, C.hatEmbed_apply, finRankOp]
  apply Prod.ext
  · simp [Prod.fst_sum, smul_eq_mul, hatTest]
  · simp only [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ • (c i • C.ambOf (b i).2) = _ • C.ambOf (c i • (b i).2)
    rw [C.pt_ambOf_smul _ (C.testF_aesm (hb i))]

theorem hatRankLin_pair {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    {N : ℕ} (a : Fin N → ℂ × C.wLp s p) (b : Fin N → ℂ × C.wLp (-s) q) (c : Fin N → ℂ)
    (x : ℂ × C.wLp s p) (y : ℂ × C.wLp (-s) q) :
    C.hatPair y (C.hatRankLin a b c x) = C.hatPair (C.hatRankDualLin a b c y) x := by
  rw [C.hatRankLin_apply, C.hatRankDualLin_apply, C.hatPair_sum_left]
  have h : C.hatPair y (∑ i : Fin N, C.hatPair (b i) x • (c i • a i)) =
      ∑ i : Fin N, C.hatPair y (C.hatPair (b i) x • (c i • a i)) :=
    map_sum (C.hatPairCLM y).toLinearMap _ _
  rw [h]
  simp only [C.hatPair_smul_right, C.hatPair_smul_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end Chart

end Bost.Lafforgue
