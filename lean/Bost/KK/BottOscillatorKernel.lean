module

public import Bost.KK.BottOscillatorReblock

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

theorem energy_eq_zero (n : Level) : energy n=0 ↔ n=0 := by
  constructor
  · intro h
    funext j
    have hle : (n j:ℝ) ≤ ∑ k : Fin 8,(n k:ℝ) := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    change 2*∑ k : Fin 8,(n k:ℝ)=0 at h
    have : (n j:ℝ)=0 := by linarith [Nat.cast_nonneg (α:=ℝ) (n j)]
    exact_mod_cast this
  · rintro rfl; simp [energy]

theorem allowed_zero (s : Occupation) (hs : allowed 0 s) : s=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact hs i hi rfl

def vacuumBlock : Block 𝕜 0 := blockVector 𝕜 ∅ (by simp [allowed])

def vacuum : OscillatorSpace 𝕜 := lp.single (E:=fun n : Level => Block 𝕜 n) 2 0 (vacuumBlock 𝕜)

theorem vacuumBlock_val : (vacuumBlock 𝕜).val=spinVacuum 𝕜 := by
  simp [vacuumBlock,blockVector,spinVector,spinList]

theorem vacuum_eq_oscVector : vacuum 𝕜=oscVector 𝕜 0 ∅ := by
  have h : excitation (0 : Level) ∅ = 0 := by funext i; simp [excitation,occupation]
  have hs {n : Level} (hn : n=0) (v : Block 𝕜 n) (hv : v.val=(vacuumBlock 𝕜).val) :
      lp.single (E:=fun n : Level => Block 𝕜 n) 2 n v = vacuum 𝕜 := by
    subst n
    rw [vacuum,show v=vacuumBlock 𝕜 from Subtype.ext hv]
  exact (hs h _ rfl).symm

theorem vacuumBlock_norm : ‖vacuumBlock 𝕜‖=1 := by
  change ‖(vacuumBlock 𝕜).val‖=1
  rw [vacuumBlock_val,spinVacuum_norm]

theorem vacuum_norm : ‖vacuum 𝕜‖=1 := by rw [vacuum,lp.norm_single (by norm_num),vacuumBlock_norm]

theorem vacuumBlock_spans (x : Block 𝕜 0) : ∃ c : 𝕜, x=c • vacuumBlock 𝕜 := by
  let c := ⟪vacuumBlock 𝕜,x⟫_𝕜
  refine ⟨c,sub_eq_zero.mp (eq_zero_of_block_inner 𝕜 0 _ ?_)⟩
  intro s hs
  have he := allowed_zero s hs
  subst s
  change ⟪vacuumBlock 𝕜,x-c • vacuumBlock 𝕜⟫_𝕜=0
  have he : ⟪vacuumBlock 𝕜,c • vacuumBlock 𝕜⟫_𝕜 = c * ⟪vacuumBlock 𝕜,vacuumBlock 𝕜⟫_𝕜 :=
    inner_smul_right (𝕜:=𝕜) (vacuumBlock 𝕜) (vacuumBlock 𝕜) c
  rw [inner_sub_right,he,inner_self_eq_norm_sq_to_K,vacuumBlock_norm]
  simp [c]

theorem zeroBlockOperator (x : Block 𝕜 0) : blockOperator 𝕜 0 x=0 := by
  apply norm_eq_zero.mp
  have h := blockOperator_norm_sq 𝕜 0 x
  rw [(energy_eq_zero _).2 rfl,zero_mul] at h
  nlinarith [norm_nonneg (blockOperator 𝕜 0 x)]

theorem boundedTransform_vacuum : boundedTransform 𝕜 (vacuum 𝕜)=0 := by
  apply lp.ext
  funext n
  change blockTransform 𝕜 n (vacuum 𝕜 n)=0
  by_cases hn : n=0
  · subst n
    rw [vacuum,lp.single_apply_self]
    change ((Real.sqrt (1+energy (0 : Level)):ℝ):𝕜)⁻¹ • blockOperator 𝕜 0 (vacuumBlock 𝕜)=0
    rw [zeroBlockOperator,smul_zero]
  · rw [vacuum,lp.single_apply_ne _ _ _ hn,map_zero]

theorem boundedTransform_ker_iff (x : OscillatorSpace 𝕜) :
    boundedTransform 𝕜 x=0 ↔ ∃ c : 𝕜, x=c • vacuum 𝕜 := by
  constructor
  · intro hx
    have hn (n : Level) (h : n≠0) : x n=0 := by
      have hz : blockTransform 𝕜 n (x n)=0 := congrArg (fun v : OscillatorSpace 𝕜 => v n) hx
      have hs := blockTransform_square 𝕜 n (x n)
      rw [hz,map_zero] at hs
      have he : 0 < energy n := lt_of_le_of_ne (energy_nonneg n) (Ne.symm ((energy_eq_zero n).not.mpr h))
      have hd : ((energy n/(1+energy n):ℝ):𝕜)≠0 := by
        exact_mod_cast (div_pos he (by positivity)).ne'
      exact (smul_eq_zero.mp hs.symm).resolve_left hd
    obtain ⟨c,hc⟩ := vacuumBlock_spans 𝕜 (x 0)
    refine ⟨c,lp.ext (funext fun n => ?_)⟩
    change x n=c • vacuum 𝕜 n
    by_cases h : n=0
    · subst n; rw [vacuum,lp.single_apply_self]; exact hc
    · rw [hn n h,vacuum,lp.single_apply_ne _ _ _ h,smul_zero]
  · rintro ⟨c,rfl⟩; rw [map_smul,boundedTransform_vacuum,smul_zero]

theorem vacuum_even : grading 𝕜 (vacuum 𝕜)=vacuum 𝕜 := by
  apply lp.ext
  funext n
  change blockParity 𝕜 n (vacuum 𝕜 n)=vacuum 𝕜 n
  by_cases hn : n=0
  · subst n
    rw [vacuum,lp.single_apply_self]
    apply Subtype.ext
    change Pop 𝕜 (vacuumBlock 𝕜).val=(vacuumBlock 𝕜).val
    rw [vacuumBlock_val,Pop_spinVacuum]
  · rw [vacuum,lp.single_apply_ne _ _ _ hn,map_zero]

end Bost.KK.BottOscillator
