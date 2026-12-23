module

public import Bost.Index.ResidualWindow

@[expose] public section

noncomputable section
open Function
open scoped Classical

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat

variable {D : Type*} [NormedRing D] [NormedAlgebra ℝ D]

theorem step_ins_old (B : ℝ) (m : ℕ) {i : ℤ} (hi : i ≤ 0)
    (F : (ℤ → ℝ) → Gr D) (w : ℤ → ℝ) :
    step B m (fun u => ins i (F u)) w = ins i (step B m F w) := by
  ext J
  let j : ℤ := (m+1:ℕ)
  have hj : i ≠ j := by dsimp [j]; omega
  have hfilter : (insert i (insert j J)).filter (· < i) = (insert i J).filter (· < i) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_insert]
    constructor
    · rintro ⟨h,hk⟩
      rcases h with h|h|h
      · exact ⟨Or.inl h,hk⟩
      · subst k
        dsimp [j] at hk
        omega
      · exact ⟨Or.inr h,hk⟩
    · exact fun ⟨h,hk⟩ => ⟨h.imp_right Or.inr,hk⟩
  change (∫ t in w m..B, ins i (F (update w j t)) (insert j J)) =
    ins i (step B m F w) J
  by_cases h : i ∈ J
  · simp only [ins_apply,ite_eq_left h,ite_eq_left (Finset.mem_insert_of_mem h),intervalIntegral.integral_zero]
  · rw [ins_apply,ite_eq_right h]
    simp only [ins_apply,Finset.mem_insert,hj,h,false_or,ite_false,hfilter,step,Gr.mk_apply]
    rw [← zsmul_integral]
    simp only [Finset.insert_comm i j,j]

theorem simplexRaw_ins_old (B : ℝ) (m : ℕ) {i : ℤ} (hi : i ≤ 0)
    (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) :
    simplexRaw B m (fun u => ins i (F u)) v = ins i (simplexRaw B m F v) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    change simplexRaw B m (step B m (fun u => ins i (F u))) v = ins i (simplexRaw B m (step B m F) v)
    rw [show step B m (fun u => ins i (F u)) = fun u => ins i (step B m F u) from
      funext (step_ins_old B m hi F),ih]

theorem simplex_ins_old (B : ℝ) (m : ℕ) {i : ℤ} (hi : i ≤ 0)
    (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) :
    ins i (simplex B m F v) = (-1:ℤ)^m • simplex B m (fun u => ins i (F u)) v := by
  ext J
  rw [Gr.smul_apply]
  change ins i (simplex B m F v) J = (-1:ℤ)^m • ((-1:ℤ)^(m*J.card) • simplexRaw B m _ v J)
  rw [simplexRaw_ins_old B m hi,ins_apply,ins_apply]
  by_cases h : i ∈ J
  · simp [h]
  · simp only [ite_eq_right h,simplex,Gr.mk_apply,Finset.card_insert_of_notMem h,Nat.mul_succ,pow_add]
    simp only [smul_smul]
    congr 1; ac_rfl

theorem GCD.ins {q : WithTop ℕ∞} {F : (ℤ → ℝ) → Gr D} (hf : GCD q F) (i : ℤ) :
    GCD q (fun w => ins i (F w)) := by
  intro I
  by_cases h : i ∈ I
  · simpa only [ins_apply,ite_eq_left h] using CD.const (n:=q) (0:D)
  · simpa only [ins_apply,ite_eq_right h] using (hf (insert i I)).zsmul ((-1:ℤ)^((insert i I).filter (· < i)).card)

theorem simplex_interior_old (B : ℝ) (m : ℕ) (U : Finset ℤ)
    (hU : ∀ i ∈ U, i ≤ 0) (F : (ℤ → ℝ) → Gr D) (hF : GCD 0 F) (v : ℤ → ℝ) :
    interior U (simplex B m F v) = (-1:ℤ)^m • simplex B m (fun w => interior U (F w)) v := by
  simp only [interior_apply]
  rw [simplex_finset_sum U (fun i w => ins i (F w)) (fun i _ => GCD.ins hF i),Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => simplex_ins_old B m (hU i hi) F v

theorem simplexRaw_congr_future (B : ℝ) (m : ℕ) (F H : (ℤ → ℝ) → Gr D)
    (h : ∀ w J, future m ⊆ J → F w J = H w J) :
    simplexRaw B m F = simplexRaw B m H := by
  induction m generalizing F H with
  | zero =>
    funext w
    ext I
    exact h w I (by simp [future])
  | succ m ih =>
    rw [simplexRaw,simplexRaw]
    apply ih
    intro w K hK
    change (∫ t in w m..B, F (update w ((m+1:ℕ):ℤ) t) (insert ((m+1:ℕ):ℤ) K)) =
      ∫ t in w m..B, H (update w ((m+1:ℕ):ℤ) t) (insert ((m+1:ℕ):ℤ) K)
    refine intervalIntegral.integral_congr fun t _ => h _ _ fun i hi => ?_
    have hi' := Finset.mem_Ioc.mp hi
    by_cases e : i = ((m+1:ℕ):ℤ)
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (hK (Finset.mem_Ioc.mpr ⟨hi'.1,by omega⟩))

theorem simplex_interior_addFuture (B : ℝ) (m : ℕ) (U : Finset ℤ) (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) :
    simplex B m (fun w => interior (U ∪ future m) (F w)) v =
      simplex B m (fun w => interior U (F w)) v := by
  have he := simplexRaw_congr_future B m (fun w => interior (U ∪ future m) (F w))
    (fun w => interior U (F w)) (fun w J hJ => ?_)
  · ext I
    simp only [simplex,Gr.mk_apply,he]
  · simp only [interior_apply,Gr.sum_apply]
    symm
    refine Finset.sum_subset Finset.subset_union_left fun i hi hn => ?_
    rw [ins_apply,ite_eq_left (hJ ((Finset.mem_union.mp hi).resolve_left hn))]

theorem simplexRaw_translate_fixed (B t : ℝ) (m : ℕ) (F : (ℤ → ℝ) → Gr D) (v : ℤ → ℝ) :
    simplexRaw (B+t) m F (translate v t) = simplexRaw B m (fun w => F (translate w t)) v := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    change simplexRaw (B+t) m (step (B+t) m F) (translate v t) =
      simplexRaw B m (step B m (fun w => F (translate w t))) v
    rw [ih]
    congr 1
    funext w
    ext I
    change (∫ r in (w m+t)..(B+t), F (update (translate w t) ((m+1:ℕ):ℤ) r) (insert ((m+1:ℕ):ℤ) I)) =
      ∫ r in w m..B, F (translate (update w ((m+1:ℕ):ℤ) r) t) (insert ((m+1:ℕ):ℤ) I)
    rw [← intervalIntegral.integral_comp_add_right]
    apply intervalIntegral.integral_congr
    intro r hr
    have he : update (translate w t) ((m+1:ℕ):ℤ) (r+t) = translate (update w ((m+1:ℕ):ℤ) r) t := by
      funext j
      by_cases h : j = ((m+1:ℕ):ℤ)
      · subst j; simp [update_self,Gr.translate]
      · rw [update_of_ne h]
        change w j+t = update w _ r j+t
        rw [update_of_ne h]
    simp only [he]

omit [NormedAlgebra ℝ D] in
theorem ins_push_shift (m i : ℤ) (a : Gr D) :
    ins i (push (Reidx.shift m) a) = push (Reidx.shift m) (ins (i-m) a) := by
  ext I
  simp only [ins_apply,push_shift_apply]
  have h₁ : i-m ∈ I.image (·-m) ↔ i ∈ I := by
    rw [Finset.mem_image]
    exact ⟨fun ⟨j,hj,e⟩ => (show j = i by omega) ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,ite_eq_left (h₁.mpr hi)]
  · rw [ite_eq_right hi,ite_eq_right (fun h => hi (h₁.mp h))]
    have hC : (((insert i I).image (·-m)).filter (· < i-m)).card =
        ((insert i I).filter (· < i)).card := by
      rw [Finset.filter_image,Finset.card_image_of_injective _ (fun _ _ e => by omega)]
      congr 1
      ext j
      simp [Finset.mem_filter]
    rw [Finset.image_insert] at hC
    simp only [Finset.image_insert,hC]

omit [NormedAlgebra ℝ D] in
theorem interior_push_shift (m : ℤ) (U : Finset ℤ) (a : Gr D) :
    interior U (push (Reidx.shift m) a) =
      push (Reidx.shift m) (interior (U.image (·-m)) a) := by
  simp only [interior_apply,map_sum]
  rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
  exact Finset.sum_congr rfl fun i _ => ins_push_shift m i a

omit [NormedAlgebra ℝ D] in
theorem interior_zero_of_supported {a : Gr D} {U : Finset ℤ}
    (hS : ∀ I i, i ∈ I → i ∉ U → a I = 0)
    (hH : ∀ᶠ W : Finset ℤ in Filter.atTop, interior W a = 0) :
    interior U a = 0 := by
  obtain ⟨W,hW⟩ := (hH.and (Filter.eventually_ge_atTop U)).exists
  have he : interior U a = interior W a := by
    simp only [interior_apply]
    refine Finset.sum_subset hW.2 fun i hi hn => ?_
    ext I
    by_cases h : i ∈ I
    · simp only [ins_apply,ite_eq_left h,Gr.zero_apply]
    · rw [ins_apply,ite_eq_right h,hS _ _ (Finset.mem_insert_self _ _) hn,smul_zero,Gr.zero_apply]
  exact he.trans hW.1

omit [NormedAlgebra ℝ D] in
theorem interior_oldPart {X : Type*} [CompleteSpace D]
    {f : Setting.Form X D} {b : ℤ → X} {v : ℤ → ℝ} {U : Finset ℤ}
    (hU : ∀ i ∈ U, i ≤ 0) :
    interior U (Setting.oldPart f b v) =
      (⟨fun I => if ∀ i ∈ I, i ≤ (0:ℤ) then interior U (f b v) I else 0⟩ : Gr D) := by
  ext I
  simp only [interior_apply,Gr.sum_apply]
  by_cases hI : ∀ i ∈ I, i ≤ 0
  · rw [ite_eq_left hI]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : i ∈ I
    · simp only [ins_apply,ite_eq_left h]
    · rw [ins_apply,ins_apply,ite_eq_right h,ite_eq_right h,Setting.oldPart_eq _ _ _ _]
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hU _ hi
      · exact hI _ hj
  · rw [ite_eq_right hI]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases h : i ∈ I
    · simp only [ins_apply,ite_eq_left h]
    · rw [ins_apply,ite_eq_right h]
      change _ • (if ∀ j ∈ insert i I, j ≤ (0:ℤ) then _ else 0) = 0
      rw [ite_eq_right (fun h => hI (fun j hj => h j (Finset.mem_insert_of_mem hj))),smul_zero]

end Bost.Index

namespace Bost.Index

open Bost.An Bost.An.Gr Bost.An.Ops Bost.LocallyCompact.VectorKernelSampling
open MeasureTheory MeasureTheory.VectorMeasure

variable {Y D : Type*} [MeasurableSpace Y] [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem vectorIntegral_finset_sum (μ : VectorMeasure Y D) {ι : Type*} (U : Finset ι)
    (F : ι → Y → D) (hF : ∀ i ∈ U, μ.Integrable (F i)) :
    (∫ᵛ y, ∑ i ∈ U, F i y ∂[rowMul; μ]) = ∑ i ∈ U, ∫ᵛ y, F i y ∂[rowMul; μ] := by
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,VectorMeasure.integral_zero]
  | @insert i U hnot ih =>
    have h₁ := hF i (Finset.mem_insert_self _ _)
    have h₂ j (hj : j ∈ U) := hF j (Finset.mem_insert_of_mem hj)
    have hz : μ.Integrable (fun y => ∑ j ∈ U, F j y) := integrable_finsetSum _ h₂
    simp only [Finset.sum_insert hnot]
    simpa only [Pi.add_apply,ih h₂] using (VectorMeasure.integral_add (B:=rowMul) h₁ hz)

omit [CompleteSpace D] in
theorem interior_vectorIntegral (μ : VectorMeasure Y D) (U : Finset ℤ) (F : Y → Gr D)
    (hF : ∀ I, μ.Integrable (fun y => F y I)) :
    interior U (⟨fun I => ∫ᵛ y, F y I ∂[rowMul; μ]⟩ : Gr D) =
      ⟨fun I => ∫ᵛ y, interior U (F y) I ∂[rowMul; μ]⟩ := by
  ext I
  simp only [interior_apply,Gr.sum_apply]
  rw [vectorIntegral_finset_sum μ U (fun i y => ins i (F y) I)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp only [ins_apply,ite_eq_left hi,VectorMeasure.integral_zero]
    · simp only [ins_apply,ite_eq_right hi,← Int.cast_smul_eq_zsmul ℝ]
      simpa only [Pi.smul_apply,Int.cast_pow] using (VectorMeasure.integral_smul (μ:=μ) (B:=rowMul)
        (f:=fun y => F y (insert i I)) (((-1:ℤ)^((insert i I).filter (· < i)).card):ℝ)).symm
  · intro i _
    by_cases hi : i ∈ I
    · simp only [ins_apply,ite_eq_left hi]
      exact integrable_zero Y D μ.variation
    · simp only [ins_apply,ite_eq_right hi,← Int.cast_smul_eq_zsmul ℝ]
      let z : ℤ := (-1:ℤ)^((insert i I).filter (· < i)).card
      let c : ℝ := Int.cast z
      have he : (fun y => c • F y (insert i I)) = c • (fun y => F y (insert i I)) :=
        funext fun y => Pi.smul_apply c (fun z => F z (insert i I)) y
      change μ.Integrable (fun y => c • F y (insert i I))
      rw [he]
      exact VectorMeasure.Integrable.smul c (hF (insert i I))

end Bost.Index

namespace Bost.Index.Setting

open Bost.An Bost.An.Gr Bost.An.Ops Bost.An.Kernel Bost.Index.Concat
  Bost.LocallyCompact Bost.LocallyCompact.VectorKernelSampling
open MeasureTheory MeasureTheory.VectorMeasure

variable {G X Gh D : Type*} [Group G] [MulAction G X] [Monoid Gh] [MeasurableSpace Gh]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D] (S : Setting G X Gh D)

theorem T_interior (m : ℕ) (B : ℝ) (a : Form X ℝ) (f : Form X D) (b : ℤ → X) (v : ℤ → ℝ)
    (U : Finset ℤ) (hU : ∀ i ∈ U, i ≤ 0)
    (hF : ∀ g : Fin (m+1) → Gh, GCD 0 (S.integrand m a f b g))
    (hInt : ∀ I, (S.W.P (m+1)).Integrable (fun g => simplex (v 0+B) m (S.integrand m a f b g) v I)) :
    Gr.interior U (S.T m B a f b v) =
      ⟨fun I => ∫ᵛ g, (-1:ℤ)^m • simplex (v 0+B) m
        (fun w => Gr.interior (U ∪ future m) (S.integrand m a f b g w)) v I
        ∂[rowMul; S.W.P (m+1)]⟩ := by
  unfold T Increments.vint
  rw [interior_vectorIntegral _ _ _ hInt]
  ext I
  apply VectorMeasure.integral_congr_ae
  refine ae_of_all _ fun g => ?_
  dsimp only
  rw [simplex_interior_old _ _ _ hU _ (hF g),simplex_interior_addFuture _ _ U _ v]
  rfl

end Bost.Index.Setting
