module

public import Bost.Amenable.HigsonKasparovStage

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped ZeroAtInfty CompactlySupported

namespace Bost.Amenable.HigsonKasparov.ProperExtension

open Bost.Analytic

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {P : ProperSupportedObject.{u,v} G} {D : Bost.KK.Obj.{u} ℂ G}
  {E : EquivariantHilbertModule.{u} D.alg.action} (c : Cutoff μ P) (τ : ExtensionLift P E)
  (w : StageData P)

local notation "A" => P.obj.alg.carrier
local notation "B" => D.alg.carrier
local notation "C" => E.NormContinuousEndomorphismAlgebra
local notation "V" => E.hilbert.V
local notation "val" => E.normContinuousEndomorphism

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem module_inner_neg_left (u v : V) : E.hilbert.inner (-u) v = -E.hilbert.inner u v := by
  have h : E.hilbert.inner v (-u) = -E.hilbert.inner v u := map_neg (E.hilbert.innerLinear v) u
  rw [← E.hilbert.inner_star, h, star_neg, E.hilbert.inner_star]

theorem stage_schwarz (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (n : ℕ) (g : Fin n → G)
    (a : Fin n → A) (x : Fin n → V) :
    IsHSq (liftPairing (stageMap c τ w) g a x -
      E.hilbert.inner (liftCombination (stageMap c τ w) g a x)
        (liftCombination (stageMap c τ w) g a x)) := by
  set r := stageDamping c τ w with hr
  set e := w.element with he
  set k := w.cut with hk
  have hK : IsCompact (tsupport k ∪ ⋃ j : Fin n, tsupport (translateCut P (g j)⁻¹ k)) :=
    k.hasCompactSupport.union
      (isCompact_iUnion fun j => (translateCut P (g j)⁻¹ k).hasCompactSupport)
  obtain ⟨F, hF0, hF1⟩ := exists_unitCut hK
  have hmul (φ : C_c(P.space, ℝ))
      (h : tsupport φ ⊆ tsupport k ∪ ⋃ j : Fin n, tsupport (translateCut P (g j)⁻¹ k))
      (z : P.space) : F z * φ z = φ z := by
    by_cases hz : z ∈ tsupport φ
    · rw [hF1 z (h hz), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hFk : ∀ z, F z * k z = k z := hmul k subset_union_left
  have hFt (j : Fin n) : ∀ z, F z * translateCut P (g j)⁻¹ k z = translateCut P (g j)⁻¹ k z :=
    hmul _ ((subset_iUnion (fun i => tsupport (translateCut P (g i)⁻¹ k)) j).trans
      subset_union_right)
  have hind {y : A} (hy : Supported k y) : averaged c w.fixed τ y = averaged c F τ y :=
    averaged_independent c τ w.fixed_nonneg hF0 w.fixed_one hFk hy hy
  let cj (j : Fin n) : A := a j * P.obj.alg.action (g j) e
  let y (j : Fin n) : V := E.act (g j) ((val r).val (x j))
  let T' : V := ∑ j, (val (averaged c F τ (e * cj j))).val (y j)
  have hsc (j : Fin n) : Supported k (e * cj j) := supported_left w.toRoot _
  have hT : liftCombination (stageMap c τ w) g a x = (val r).val T' := by
    change ∑ j, (val (stageMap c τ w (g j) (a j))).val (E.act (g j) (x j)) = _
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : w.element * a j * P.obj.alg.action (g j) w.element = e * cj j := mul_assoc _ _ _
    rw [stageMap_value, h1, hind (hsc j)]
  have hstarc (j : Fin n) : star (cj j) = P.obj.alg.action (g j) e * star (a j) := by
    have h : P.obj.alg.action (g j) (star e) = star (P.obj.alg.action (g j) e) :=
      IsometricAction.PreservesStar.map_star (g j) e
    have hse : star e = e := w.selfAdjoint
    rw [hse] at h
    change star (a j * P.obj.alg.action (g j) e) = _
    rw [star_mul, ← h]
  have hS : liftPairing (stageMap c τ w) g a x =
      ∑ i, ∑ j, E.hilbert.inner (y i)
        ((val (averaged c F τ (star (cj i) * cj j))).val (y j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hY : Supported (translateCut P (g i)⁻¹ k) (star (cj i) * cj j) := by
      rw [hstarc, mul_assoc]
      exact supported_action_left w.toRoot (g i) _
    have h1 : w.element * P.obj.alg.action (g i)⁻¹ (star (a i) * a j) *
          P.obj.alg.action ((g i)⁻¹ * g j) w.element =
        P.obj.alg.action (g i)⁻¹ (star (cj i) * cj j) := by
      have h2 : P.obj.alg.action (g i)⁻¹ (P.obj.alg.action (g i) e) = e := by
        rw [← P.obj.alg.action.mul_apply, inv_mul_cancel, P.obj.alg.action.one_apply]
      have hm (q : G) (u v : A) : P.obj.alg.action q (u * v) =
          P.obj.alg.action q u * P.obj.alg.action q v := map_mul (P.obj.alg.action q) u v
      rw [hstarc]
      change e * P.obj.alg.action (g i)⁻¹ (star (a i) * a j) *
          P.obj.alg.action ((g i)⁻¹ * g j) e =
        P.obj.alg.action (g i)⁻¹
          (P.obj.alg.action (g i) e * star (a i) * (a j * P.obj.alg.action (g j) e))
      rw [P.obj.alg.action.mul_apply]
      simp only [hm, h2, mul_assoc]
    have hsup : Supported k (P.obj.alg.action (g i)⁻¹ (star (cj i) * cj j)) := by
      have h := congrArg (P.obj.alg.action (g i)⁻¹) hY
      rw [map_mul, action_central, inv_inv] at h
      have h2 : translateCut P (g i) (translateCut P (g i)⁻¹ k) = k := by
        ext z
        change k ((g i)⁻¹ • g i • z) = k z
        rw [inv_smul_smul]
      rwa [h2] at h
    have hFi : ∀ z, translateCut P (g i) F z * k z = k z := by
      intro z
      have h := hFt i (g i • z)
      change F (g i • z) * k ((g i)⁻¹ • g i • z) = k ((g i)⁻¹ • g i • z) at h
      rw [inv_smul_smul] at h
      exact h
    have h3 : E.normContinuousEndomorphismAction (g i)⁻¹
          (averaged c F τ (star (cj i) * cj j)) =
        averaged c w.fixed τ (P.obj.alg.action (g i)⁻¹ (star (cj i) * cj j)) := by
      have h := translate_averaged c τ F (g i)⁻¹ (star (cj i) * cj j)
      rw [inv_inv] at h
      have h' : averaged c (translateCut P (g i) F) τ
            (P.obj.alg.action (g i)⁻¹ (star (cj i) * cj j)) =
          averaged c w.fixed τ (P.obj.alg.action (g i)⁻¹ (star (cj i) * cj j)) :=
        averaged_independent c τ (f := translateCut P (g i) F) (f' := w.fixed) (k := k) (k' := k)
          (fun z => hF0 (g i • z)) w.fixed_nonneg hFi w.fixed_one hsup hsup
      exact h.trans h'
    have h4 : E.act ((g i)⁻¹ * g j) ((val r).val (x j)) = E.act (g i)⁻¹ (y j) := E.act_mul _ _ _
    have h5 : (val (E.normContinuousEndomorphismAction (g i)⁻¹
          (averaged c F τ (star (cj i) * cj j)))).val (E.act (g i)⁻¹ (y j)) =
        E.act (g i)⁻¹ ((val (averaged c F τ (star (cj i) * cj j))).val (y j)) :=
      operator_translate (g i)⁻¹ (averaged c F τ (star (cj i) * cj j)) (y j)
    rw [stageMap_value, ← stageDamping_adjoint, ← hr, h1, ← h3, h4, h5]
    have h6 := act_adjoint hD (g i) ((val r).val (x i))
      ((val (averaged c F τ (star (cj i) * cj j))).val (y j))
    exact h6.symm
  have hunit : averaged c F τ (e * e) = stageUnit c τ w :=
    (hind (supported_left w.toRoot _)).symm
  set z : V := -((val r).val ((val r).val T')) with hz
  obtain ⟨b, hb⟩ := averaged_positive c τ hD F (n + 1) (Fin.cons e cj) (Fin.cons z y)
  have hzT : E.hilbert.inner z T' =
      -E.hilbert.inner ((val r).val T') ((val r).val T') := by
    have h : E.hilbert.inner z T' = -E.hilbert.inner ((val r).val ((val r).val T')) T' := by
      rw [hz]
      exact module_inner_neg_left _ _
    rw [h, hr, stageDamping_adjoint]
  have hTz : E.hilbert.inner T' z =
      -E.hilbert.inner ((val r).val T') ((val r).val T') := by
    have h : E.hilbert.inner T' z = -E.hilbert.inner T' ((val r).val ((val r).val T')) :=
      map_neg (E.hilbert.innerLinear T') _
    rw [h, hr, ← stageDamping_adjoint]
  have hee : star e * e = e * e := by rw [he, w.selfAdjoint]
  have hrow : ∑ j, E.hilbert.inner z ((val (averaged c F τ (star e * cj j))).val (y j)) =
      E.hilbert.inner z T' := by
    have h : E.hilbert.inner z T' =
        ∑ j, E.hilbert.inner z ((val (averaged c F τ (e * cj j))).val (y j)) :=
      map_sum (E.hilbert.innerLinear z) _ _
    rw [h, he, w.selfAdjoint]
  have hcol : ∑ i, E.hilbert.inner (y i) ((val (averaged c F τ (star (cj i) * e))).val z) =
      E.hilbert.inner T' z := by
    have h1 (i : Fin n) : E.hilbert.inner (y i)
          ((val (averaged c F τ (star (cj i) * e))).val z) =
        E.hilbert.inner ((val (averaged c F τ (e * cj i))).val (y i)) z := by
      have h2 : star (cj i) * e = star (e * cj i) := by
        have hse : star e = e := w.selfAdjoint
        rw [star_mul e (cj i), hse]
      rw [h2, averaged_star, operator_adjoint]
    simp only [h1]
    have h3 : E.hilbert.inner z T' =
        ∑ j, E.hilbert.inner z ((val (averaged c F τ (e * cj j))).val (y j)) :=
      map_sum (E.hilbert.innerLinear z) _ _
    have h4 := congrArg star h3
    rw [star_sum] at h4
    simp only [E.hilbert.inner_star] at h4
    exact h4.symm
  simp only [Fin.sum_univ_succ (n := n), Fin.cons_zero, Fin.cons_succ,
    Finset.sum_add_distrib] at hb
  rw [hrow, hcol, ← hS, hee, hunit] at hb
  have hsq : E.hilbert.inner z ((val (stageUnit c τ w)).val z) =
      E.hilbert.inner ((val r).val T')
        ((val (r * stageUnit c τ w * r)).val ((val r).val T')) := by
    have h : (val (r * stageUnit c τ w * r)).val ((val r).val T') =
        (val r).val ((val (stageUnit c τ w)).val ((val r).val ((val r).val T'))) := rfl
    rw [h, hr, ← stageDamping_adjoint, ← hr, hz, map_neg]
    change E.hilbert.inner (-_) (-_) = _
    rw [module_inner_neg_left]
    have h2 (u v : V) : E.hilbert.inner u (-v) = -E.hilbert.inner u v :=
      map_neg (E.hilbert.innerLinear u) v
    rw [h2, neg_neg]
  have hpos : IsHSq (E.hilbert.inner ((val r).val T')
      ((val (1 - r * stageUnit c τ w * r)).val ((val r).val T'))) := by
    obtain ⟨Y, hY⟩ : ∃ Y : C, 1 - r * stageUnit c τ w * r = star Y * Y :=
      damping_compression_square (stageUnit_selfAdjoint c τ w)
    have h1 : E.hilbert.inner ((val r).val T')
          ((val (1 - r * stageUnit c τ w * r)).val ((val r).val T')) =
        E.hilbert.inner ((val Y).val ((val r).val T')) ((val Y).val ((val r).val T')) := by
      rw [hY]
      exact (operator_adjoint Y _ _).symm
    rw [h1]
    exact E.hilbert.inner_positive _
  have hfin := IsHSq.add (show IsHSq (star b * b) from ⟨b, rfl⟩) hpos
  have hsplit : E.hilbert.inner ((val r).val T')
        ((val (1 - r * stageUnit c τ w * r)).val ((val r).val T')) =
      E.hilbert.inner ((val r).val T') ((val r).val T') -
        E.hilbert.inner z ((val (stageUnit c τ w)).val z) := by
    rw [hsq]
    exact map_sub (E.hilbert.innerLinear ((val r).val T')) _ _
  rw [hsplit, ← hb, hzT, hTz] at hfin
  rw [hT]
  convert hfin using 1
  abel

omit [μ.IsMulLeftInvariant] in
theorem stage_unit_bound (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (b : A) (x : V) :
    IsHSq (((‖b‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner x x -
      E.hilbert.inner x ((val (stageMap c τ w 1 (star b * b))).val (E.act 1 x))) := by
  set r := stageDamping c τ w with hr
  set e := w.element with he
  obtain ⟨d, hd⟩ := exists_square_complement b e w.selfAdjoint
  have hsupp : Supported w.cut (e * (star b * b) * e) := by
    rw [mul_assoc]
    exact supported_left w.toRoot _
  have h1 : E.hilbert.inner x ((val (stageMap c τ w 1 (star b * b))).val (E.act 1 x)) =
      E.hilbert.inner ((val r).val x)
        ((val (averaged c w.fixed τ (e * (star b * b) * e))).val ((val r).val x)) := by
    rw [stageMap_value, ← stageDamping_adjoint, ← hr, E.act_one, P.obj.alg.action.one_apply]
  have h2 := averaged_square c τ hD w.fixed d ((val r).val x)
  rw [hd, map_sub, map_smul] at h2
  have h3 : E.hilbert.inner ((val r).val x)
        ((val (((‖b‖ ^ 2 : ℝ) : ℂ) • averaged c w.fixed τ (e * e) -
          averaged c w.fixed τ (e * (star b * b) * e))).val ((val r).val x)) =
      ((‖b‖ ^ 2 : ℝ) : ℂ) • E.hilbert.inner ((val r).val x)
          ((val (stageUnit c τ w)).val ((val r).val x)) -
        E.hilbert.inner ((val r).val x)
          ((val (averaged c w.fixed τ (e * (star b * b) * e))).val ((val r).val x)) := by
    have h4 : (val (((‖b‖ ^ 2 : ℝ) : ℂ) • averaged c w.fixed τ (e * e) -
          averaged c w.fixed τ (e * (star b * b) * e))).val ((val r).val x) =
        ((‖b‖ ^ 2 : ℝ) : ℂ) • (val (stageUnit c τ w)).val ((val r).val x) -
          (val (averaged c w.fixed τ (e * (star b * b) * e))).val ((val r).val x) := rfl
    rw [h4]
    refine (map_sub (E.hilbert.innerLinear ((val r).val x)) _ _).trans ?_
    congr 1
    exact map_smul (E.hilbert.innerLinear ((val r).val x)) _ _
  rw [h3] at h2
  have h5 : IsHSq (E.hilbert.inner x x - E.hilbert.inner ((val r).val x)
      ((val (stageUnit c τ w)).val ((val r).val x))) := by
    obtain ⟨Y, hY⟩ : ∃ Y : C, 1 - r * stageUnit c τ w * r = star Y * Y :=
      damping_compression_square (stageUnit_selfAdjoint c τ w)
    have h6 : E.hilbert.inner x x - E.hilbert.inner ((val r).val x)
          ((val (stageUnit c τ w)).val ((val r).val x)) =
        E.hilbert.inner ((val Y).val x) ((val Y).val x) := by
      have h7 : E.hilbert.inner x ((val (1 - r * stageUnit c τ w * r)).val x) =
          E.hilbert.inner ((val Y).val x) ((val Y).val x) := by
        rw [hY]
        exact (operator_adjoint Y _ _).symm
      rw [← h7]
      have h8 : E.hilbert.inner ((val r).val x)
            ((val (stageUnit c τ w)).val ((val r).val x)) =
          E.hilbert.inner x ((val (r * stageUnit c τ w * r)).val x) := by
        rw [hr, stageDamping_adjoint]
        rfl
      rw [h8]
      exact (map_sub (E.hilbert.innerLinear x) _ _).symm
    rw [h6]
    exact E.hilbert.inner_positive _
  have h9 := IsHSq.add h2 (IsHSq.smul h5 (sq_nonneg ‖b‖))
  rw [h1]
  have h10 (p q m : B) (t : ℂ) : t • p - m + t • (q - p) = t • q - m := by
    rw [smul_sub]
    abel
  rw [h10] at h9
  exact h9

theorem stage_norm_le (hD : ∀ (g : G) (b : B), D.alg.action g b = b) (g : G) (a : A) :
    ‖stageMap c τ w g a‖ ≤ ‖a‖ := by
  have hb (x : V) : ‖(val (stageMap c τ w g a)).val (E.act g x)‖ ≤ ‖a‖ * ‖x‖ := by
    have h1 := stage_schwarz c τ w hD 1 (fun _ => g) (fun _ => a) (fun _ => x)
    simp only [liftPairing, liftCombination, Fin.sum_univ_one, inv_mul_cancel] at h1
    set b := P.obj.alg.action g⁻¹ a with hbdef
    have h2 : P.obj.alg.action g⁻¹ (star a * a) = star b * b := by
      rw [map_mul, IsometricAction.PreservesStar.map_star (α := P.obj.alg.action)]
    rw [h2] at h1
    have h3 := stage_unit_bound c τ w hD b x
    have h4 := IsHSq.norm_le (E.hilbert.inner_positive _) h1
    have h5 := IsHSq.add h1 h3
    have h6 (p q m : B) : q - p + (m - q) = m - p := by abel
    rw [h6] at h5
    have h7 := IsHSq.norm_le (E.hilbert.inner_positive _) h5
    rw [E.hilbert.inner_norm, norm_smul, E.hilbert.inner_norm, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), hbdef, P.obj.alg.action.norm_apply, ← mul_pow] at h7
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h7
  refine ContinuousLinearMap.opNorm_le_bound (val (stageMap c τ w g a)).val (norm_nonneg a)
    fun y => ?_
  have h := hb (E.act g⁻¹ y)
  rwa [← E.act_mul, mul_inv_cancel, E.act_one, (E.act g⁻¹).norm_map] at h

omit [μ.IsMulLeftInvariant] in
theorem stage_continuous (a : A) : Continuous fun g => stageMap c τ w g a := by
  have h1 : Continuous fun g : G => w.element * a * P.obj.alg.action g w.element :=
    continuous_const.mul
      (IsometricAction.StronglyContinuous.continuous_orbit (α := P.obj.alg.action) w.element)
  exact continuous_const.mul (((averaged c w.fixed τ).continuous.comp h1).mul
    (IsometricAction.StronglyContinuous.continuous_orbit
      (α := E.normContinuousEndomorphismAction) (stageDamping c τ w)))

def stageLift (hD : ∀ (g : G) (b : B), D.alg.action g b = b) : CrossedLift P E where
  map := stageMap c τ w
  norm_le := stage_norm_le c τ w hD
  adjoint := stageMap_adjoint c τ w hD
  schwarz := stage_schwarz c τ w hD

omit [μ.IsMulLeftInvariant] in
theorem stage_sub_lift_mem (g : G) (a : A) :
    stageMap c τ w g a - τ.lift (w.element * a * P.obj.alg.action g w.element) ∈
      compactPart E := by
  have hee : Supported w.cut (w.element * w.element) := supported_left w.toRoot _
  have hn : ‖τ.lift (w.element * w.element)‖ ≤ 1 := by
    refine (τ.norm_le _).trans ((norm_mul_le _ _).trans ?_)
    nlinarith [w.norm_le, norm_nonneg w.element]
  have hr : stageDamping c τ w - 1 ∈ compactPart E := by
    refine (mem_compactStarIdeal _).mp (damping_sub_one_mem compactStarIdeal
      (stageUnit_selfAdjoint c τ w) hn ((mem_compactStarIdeal _).mpr ?_))
    exact averaged_sub_lift_mem c τ w.fixed w.cut w.fixed_nonneg w.fixed_one hee
  have ht : E.normContinuousEndomorphismAction g (stageDamping c τ w) - 1 ∈ compactPart E := by
    have h := compactPart_translate E g hr
    have h1 : E.normContinuousEndomorphismAction g (stageDamping c τ w - 1) =
        E.normContinuousEndomorphismAction g (stageDamping c τ w) - 1 := by
      have h2 : E.normContinuousEndomorphismAction g 1 = 1 :=
        E.normContinuousEndomorphism_injective (E.conjugation_one g)
      rw [map_sub, h2]
    rwa [h1] at h
  have hs : Supported w.cut (w.element * a * P.obj.alg.action g w.element) := by
    rw [mul_assoc]
    exact supported_left w.toRoot _
  have hm := averaged_sub_lift_mem c τ w.fixed w.cut w.fixed_nonneg w.fixed_one hs
  set r := stageDamping c τ w
  set m := averaged c w.fixed τ (w.element * a * P.obj.alg.action g w.element)
  set r' := E.normContinuousEndomorphismAction g r
  have he : stageMap c τ w g a - τ.lift (w.element * a * P.obj.alg.action g w.element) =
      (r - 1) * (m * r') + m * (r' - 1) +
        (m - τ.lift (w.element * a * P.obj.alg.action g w.element)) := by
    change r * (m * r') - _ = _
    noncomm_ring
  rw [he]
  exact (compactPart E).add_mem ((compactPart E).add_mem (compactPart_mul_right E _ hr)
    (compactPart_mul_left E _ ht)) hm

end Bost.Amenable.HigsonKasparov.ProperExtension
