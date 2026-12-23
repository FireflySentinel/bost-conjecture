module

public import Bost.Graded.Family
public import Bost.Graded.Localization.Crossed
public import Bost.CoefficientAssembly.CrossedProduct

@[expose] public section

noncomputable section

open scoped Matrix.Norms.Operator ENNReal unitInterval

namespace Bost.CrossedProduct

variable {𝕜 : Type} [RCLike 𝕜] {G A : Type} [Group G] [NormedRing A] [CompleteSpace A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] (α : IsometricAction 𝕜 G A)

def realRingEquiv : CrossedProduct α ≃+* CrossedProduct α.restrictScalarsReal where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem realRingEquiv_apply (x : CrossedProduct α) (g : G) :
    realRingEquiv α x g = x g := rfl

@[simp] theorem realRingEquiv_symm_apply (x : CrossedProduct α.restrictScalarsReal) (g : G) :
    (realRingEquiv α).symm x g = x g := rfl

@[simp] theorem norm_realRingEquiv (x : CrossedProduct α) : ‖realRingEquiv α x‖ = ‖x‖ := rfl
@[simp] theorem norm_realRingEquiv_symm (x : CrossedProduct α.restrictScalarsReal) :
    ‖(realRingEquiv α).symm x‖ = ‖x‖ := rfl

theorem continuous_realRingEquiv : Continuous (realRingEquiv α) :=
  (AddMonoidHomClass.isometry_of_norm (realRingEquiv α) (norm_realRingEquiv α)).continuous

theorem continuous_realRingEquiv_symm : Continuous (realRingEquiv α).symm :=
  (AddMonoidHomClass.isometry_of_norm (realRingEquiv α).symm (norm_realRingEquiv_symm α)).continuous

end Bost.CrossedProduct

namespace Bost.GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A : Type*} {ι : Type} [Group G]
    [NormedRing A] [NormedAlgebra 𝕜 A] [CompleteSpace A] [NormOneClass A]
    [Fintype ι] [DecidableEq ι] (α : IsometricAction 𝕜 G A) {m : ℕ} {Z : Type*} [TopologicalSpace Z]

open CrossedProduct

def CrossedLocalization.positionedProjection {z : ι → EFin G}
    {q p : Z → Matrix ι ι (CrossedProduct α)} (h : CrossedLocalization α m z q p)
    (hz : ∀ i, (z i).1.support.ncard ≤ m) :
    C(Z × (Fin (m + 1) → BR 𝕜),
      CoefficientAssembly.CrossedPositioned α (Proper.Simplex G) (Index 𝕜 ι (m + 1))) where
  toFun v := ⟨(finalSimplexLab m z v.2, ⟨crossedProjection α z (p v.1) v.2, h.idempotent v.1 v.2⟩),
    (CoefficientAssembly.mem_crossedEndomorphisms _ _).2 (h.simplex_positions α v.1 v.2)⟩
  continuous_toFun := ((continuous_pi fun i =>
    (continuous_finalSimplexLab m z hz i).comp continuous_snd).prodMk
    (h.continuous_projection.subtype_mk _)).subtype_mk _

omit [NormOneClass A] in
theorem crossedBottIter_one_eq_product (v : Spec.Euclid (Spec.B 𝕜))
    (p : TopK.Proj (CrossedProduct α) ι) :
    crossedBottIter α p.val 1 (fun _ => Spec.coord 𝕜 v) = TopK.product v p := rfl

end Bost.GradedLoc

namespace Bost.An

open CrossedProduct GradedLoc

variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] {G A ι : Type} [Group G]
  [NormedRing A] [CompleteSpace A] [NormOneClass A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A] [IsScalarTower ℝ 𝕜 A] [Fintype ι] [DecidableEq ι]

private theorem norm_matrix_map_iso {R S τ : Type*} [NormedRing R] [NormedRing S] [Fintype τ]
    (e : R ≃+* S) (he : ∀ x, ‖e x‖ = ‖x‖) (v : Matrix τ τ R) :
    ‖v.map e‖ = ‖v‖ := by
  refine le_antisymm (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
    (Ell1.matrix_norm_le (norm_nonneg _) fun i => ?_)
  · simpa only [Matrix.map_apply, he] using Ell1.matrix_row_sum_le v i
  · simpa only [Matrix.map_apply, he] using Ell1.matrix_row_sum_le (v.map e) i

theorem crossedLocalizedFamily {Z : Type*} [TopologicalSpace Z] (L : WordLen G) {a M : ℝ}
    (ha : 0 < a) (α : IsometricAction 𝕜 G A) {p : Z → Matrix ι ι (CrossedProduct α)}
    (hp : Continuous p) (hi : ∀ x, p x * p x = p x)
    (hm : ∀ x, ∑' g, ‖(p x).map (fun y => y g)‖ₑ * ENNReal.ofReal (Real.exp (a * L.len g)) ≤
      ENNReal.ofReal M) :
    ∃ (B : ℝ) (m K : ℕ) (ε : ℝ) (T : TransferData L (a / 2 / 2) B m K ε),
      let input (x : Z) := (p x).map (realRingEquiv α)
      let raw (x : Z) := (T.crossedEval α.restrictScalarsReal 1 (input x)).map (realRingEquiv α).symm
      let exactInput (x : Z) := (T.crossedFix α.restrictScalarsReal 1 (input x)).map (realRingEquiv α).symm
      let labels (i : T.S × ι) := T.z i.1
      CrossedFamilyTransfer α.restrictScalarsReal T input ∧
      CrossedLocalization α m labels exactInput raw ∧
      (∃ f : C(Z × (Fin (m + 1) → BR 𝕜), CoefficientAssembly.CrossedPositioned α
          (Proper.Simplex G) (Index 𝕜 (T.S × ι) (m + 1))),
        ∀ x r, (f (x, r)).val.1 = finalSimplexLab m labels r ∧
          (f (x, r)).val.2.val = crossedProjection α labels (raw x) r) ∧
      (∀ x (y : ι → Proper.Simplex G), (∀ i j g, p x i j g ≠ 0 → y i = g • y j) →
        let old (i : Index 𝕜 (T.S × ι) (m + 1)) := y (baseIndex (m + 1) i).2
        (∀ (r : Fin (m + 1) → BR 𝕜) i j g, crossedProjection α labels (raw x) r i j g ≠ 0 → old i = g • old j) ∧
        (∀ (s : I) (r : Fin (m + 1) → BR 𝕜) i j g, crossedMoveWindows α labels (exactInput x) s r i j g ≠ 0 →
          old i = g • old j) ∧
        ∀ (s : I) (r : Fin (m + 1) → BR 𝕜) i j g, crossedCorrectionPath α labels (exactInput x) (raw x) s r i j g ≠ 0 →
          old i = g • old j) := by
  let e := realRingEquiv α
  let input (x : Z) := (p x).map e
  have hc : Continuous input := hp.matrix_map (continuous_realRingEquiv α)
  have hid x : input x * input x = input x := by
    change e.toRingHom.mapMatrix (p x) * e.toRingHom.mapMatrix (p x) = e.toRingHom.mapMatrix (p x)
    rw [← map_mul, hi x]
  have hmoment x : ∑' g, ‖(input x).map (fun y => y g)‖ₑ *
      ENNReal.ofReal (Real.exp (a * L.len g)) ≤ ENNReal.ofReal M := hm x
  obtain ⟨B, m, hT⟩ := crossedFamily_of_exponentialMoment L ha α.restrictScalarsReal
    (le_of_eq norm_one) hc hid hmoment
  obtain ⟨k, ε, hε, hcontrol⟩ := Loc.choose_control 𝕜 m (m + 1)
  let K := max k 3
  obtain ⟨T, hfamily⟩ := hT K ε (le_max_right _ _) hε
  obtain ⟨C, D, hD, h⟩ := hcontrol T.Λ T.two_le
  let raw (x : Z) := (T.crossedEval α.restrictScalarsReal 1 (input x)).map e.symm
  have hraw : Continuous raw :=
    (hfamily.continuous_approx.comp (continuous_const.prodMk continuous_id)).matrix_map
      (continuous_realRingEquiv_symm α)
  have hn x : ‖raw x‖ ≤ T.Λ :=
    (norm_matrix_map_iso e.symm (norm_realRingEquiv_symm α) _).trans_le (hfamily.bounds 1 x).1
  have hδ : (T.Λ ^ K)⁻¹ ≤ (T.Λ ^ k)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith [T.two_le]) k)
      (pow_le_pow_right₀ (by linarith [T.two_le]) (le_max_left _ _))
  have hd x : ‖raw x * raw x - raw x‖ ≤ (T.Λ ^ k)⁻¹ := by
    let y := T.crossedEval α.restrictScalarsReal 1 (input x)
    change ‖e.symm.toRingHom.mapMatrix y * e.symm.toRingHom.mapMatrix y - e.symm.toRingHom.mapMatrix y‖ ≤ _
    rw [← map_mul, ← map_sub]
    exact (norm_matrix_map_iso e.symm (norm_realRingEquiv_symm α) _).trans_le
      ((hfamily.bounds 1 x).2.trans hδ)
  have hprop x i j g : raw x i j g ≠ 0 → dist1 (T.z i.1) (g • T.z j.1) ≤ ε :=
    hfamily.terminal_propagation x i j g
  have hloc := crossed_localize_of_almost α h T.two_le hD (fun i => T.z i.1)
    (fun i => T.card_supp i.1) hraw hn hd hprop
  have heq x : (T.crossedFix α.restrictScalarsReal 1 (input x)).map e.symm = idemFix (raw x) := by
    let y := T.crossedEval α.restrictScalarsReal 1 (input x)
    have hs : 4 * ‖y - y * y‖ < 1 := by
      rw [norm_sub_rev]
      linarith [(hfamily.bounds 1 x).2.trans hδ, h.eight]
    exact (idemFix_map e.symm.toRingHom (continuous_realRingEquiv_symm α) hs).symm
  let exactInput (x : Z) := (T.crossedFix α.restrictScalarsReal 1 (input x)).map e.symm
  let labels (i : T.S × ι) := T.z i.1
  have hloc' : CrossedLocalization α m labels exactInput raw := by
    change CrossedLocalization α m (fun i => T.z i.1)
      (fun x => (T.crossedFix α.restrictScalarsReal 1 (input x)).map e.symm) raw
    simpa only [heq] using hloc
  let f := hloc'.positionedProjection α (fun i => T.card_supp i.1)
  refine ⟨B, m, K, ε, T, hfamily, hloc', ⟨f, fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  intro x y hy
  have hp₁ : ∀ (i j : T.S × ι) g, raw x i j g ≠ 0 → y i.2 = g • y j.2 :=
    fun i j g => T.crossedEval_ctrl α.restrictScalarsReal 1 (input x) (y := y) hy i j g
  have hp₂ : ∀ (i j : T.S × ι) g, exactInput x i j g ≠ 0 → y i.2 = g • y j.2 :=
    fun i j g => hfamily.relative x y hy 1 i j g
  exact ⟨crossedProjection_relative α hp₁ labels, crossedMoveWindows_relative α hp₂ labels,
    crossedCorrectionPath_relative α hp₂ hp₁ labels⟩

end Bost.An
