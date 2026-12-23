module

public import Bost.KK.BottOscillatorTransport

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

def eigenSign (s : Occupation) (v : SpinSpace 𝕜) : Prop := ∀ i, Jop 𝕜 i v = if i∈s then -v else v

theorem eigenSign_spinVector (s : Occupation) : eigenSign 𝕜 s (spinVector 𝕜 s) := fun i => Jop_spinVector 𝕜 i s

theorem inner_of_diff_eigenSign {s t : Occupation} (h : s≠t) {v : SpinSpace 𝕜} (hv : eigenSign 𝕜 s v) :
    ⟪spinVector 𝕜 t,v⟫_𝕜 = 0 := by
  have hj : ∃ j, (j ∈ s ∧ j ∉ t) ∨ (j ∉ s ∧ j ∈ t) := by
    by_contra he
    push Not at he
    apply h
    ext j
    exact ⟨(he j).1,fun ht => by_contra fun hs => (he j).2 hs ht⟩
  obtain ⟨j,hj|hj⟩ := hj
  all_goals
    have he := Jop_selfAdjoint 𝕜 j (spinVector 𝕜 t) v
    rw [Jop_spinVector,hv j] at he
    simp [hj.1,hj.2,inner_neg_left,inner_neg_right] at he
    first | linear_combination (-1/2 : 𝕜) * he | linear_combination (1/2 : 𝕜) * he

theorem eigenSign_span {s : Occupation} {v : SpinSpace 𝕜} (hv : eigenSign 𝕜 s v) :
    ∃ c : 𝕜, v=c • spinVector 𝕜 s := by
  let c := ⟪spinVector 𝕜 s,v⟫_𝕜
  refine ⟨c,sub_eq_zero.mp (eq_zero_of_spin_inner 𝕜 _ ?_)⟩
  intro t
  rw [inner_sub_right,inner_smul_right,orthonormal_iff_ite.mp (spinVector_orthonormal 𝕜)]
  by_cases h : t=s
  · subst t; simp [c]
  · rw [inner_of_diff_eigenSign 𝕜 (Ne.symm h) hv,ite_eq_right h,mul_zero,sub_zero]

def toggle (s : Occupation) (i : Fin 8) : Occupation := if i∈s then s.erase i else insert i s

theorem eigenSign_Xop (s : Occupation) (i : Fin 8) (v : SpinSpace 𝕜) (hv : eigenSign 𝕜 s v) :
    eigenSign 𝕜 (toggle s i) (Xop 𝕜 i v) := by
  intro j
  by_cases h : j=i
  · subst j
    rw [Jop_Xop_same,hv i]
    by_cases hi : i∈s <;> simp [toggle,hi]
  · have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T v) (Jop_Xop_other 𝕜 h).eq
    change Jop 𝕜 j (Xop 𝕜 i v) = Xop 𝕜 i (Jop 𝕜 j v) at he
    rw [he,hv j]
    by_cases hi : i∈s <;> by_cases hj : j∈s <;> simp [toggle,hi,hj,h]

theorem eigenSign_mem_block {n : Level} {s : Occupation} {v : SpinSpace 𝕜} (hv : eigenSign 𝕜 s v) (hs : allowed n s) : v ∈ Block 𝕜 n := by
  intro i hi
  rw [hv i,ite_eq_right (fun h => hs i h hi)]

theorem actualTensor_smul (α : Level) (c : 𝕜) (v : SpinSpace 𝕜) : actualTensor 𝕜 α (c • v)=c • actualTensor 𝕜 α v := by
  apply PiLp.ext
  intro i
  change (c*v i) • hermiteLp 𝕜 α = c • (v i • hermiteLp 𝕜 α)
  rw [smul_smul]

theorem actualEquiv_tensor {α : Level} {s : Occupation} {v : SpinSpace 𝕜} (hv : eigenSign 𝕜 s v) :
    actualEquiv 𝕜 (actualTensor 𝕜 α v) = lp.single (E:=fun n : Level => Block 𝕜 n) 2 (excitation α s)
      ⟨v,eigenSign_mem_block 𝕜 hv (allowed_excitation α s)⟩ := by
  obtain ⟨c,rfl⟩ := eigenSign_span 𝕜 hv
  rw [actualTensor_smul,map_smul,actualEquiv_basis,oscVector,← lp.single_smul]
  rfl

theorem actualEquiv_tensor_at {α n : Level} {s : Occupation} (h : excitation α s=n) {v : SpinSpace 𝕜}
    (hv : eigenSign 𝕜 s v) (hb : v ∈ Block 𝕜 n) :
    actualEquiv 𝕜 (actualTensor 𝕜 α v) = lp.single (E:=fun n : Level => Block 𝕜 n) 2 n ⟨v,hb⟩ := by
  subst n
  exact actualEquiv_tensor 𝕜 hv

def ladderLevel (α : Level) (s : Occupation) (i : Fin 8) : Level := if i∈s then up i α else dn i α

theorem excitation_ladder (α : Level) (s : Occupation) (i : Fin 8) (h : excitation α s i≠0) :
    excitation (ladderLevel α s i) (toggle s i)=excitation α s := by
  funext j
  by_cases hj : j=i
  · subst j
    by_cases hi : i∈s
    · simp [excitation,occupation,toggle,ladderLevel,up,hi]
    · have ha : α i≠0 := by simpa [excitation,occupation,hi] using h
      simp [excitation,occupation,toggle,ladderLevel,dn,hi, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr ha)]
  · by_cases hi : i∈s <;> simp [excitation,occupation,toggle,ladderLevel,up,dn,hi,hj]

theorem Xop_mem_ladderBlock {α : Level} {s : Occupation} (i : Fin 8) (h : excitation α s i≠0) :
    Xop 𝕜 i (spinVector 𝕜 s) ∈ Block 𝕜 (excitation α s) := by
  apply eigenSign_mem_block 𝕜 (eigenSign_Xop 𝕜 s i _ (eigenSign_spinVector 𝕜 s))
  rw [← excitation_ladder α s i h]
  exact allowed_excitation _ _

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator

open Amenable
variable (𝕜 : Type) [RCLike 𝕜]

def termBlock (n : Level) (x : Block 𝕜 n) (i : Fin 8) : Block 𝕜 n :=
  ⟨weight 𝕜 n i • Xop 𝕜 i x.val,fun j hj => by
    rw [map_smul]
    by_cases h : j=i
    · subst j; simp [weight,hj]
    · have he := congrArg (fun T : SpinSpace 𝕜 →L[𝕜] SpinSpace 𝕜 => T x.val) (Jop_Xop_other 𝕜 h).eq
      change Jop 𝕜 j (Xop 𝕜 i x.val)=Xop 𝕜 i (Jop 𝕜 j x.val) at he
      rw [he,x.property j hj]⟩

theorem termBlock_sum (n : Level) (x : Block 𝕜 n) : ∑ i,termBlock 𝕜 n x i = blockOperator 𝕜 n x := by
  apply Subtype.ext
  change (∑ i,termBlock 𝕜 n x i).val = rawBlock 𝕜 n x.val
  rw [rawBlock_eq,sum_apply]
  simp only [Submodule.coe_sum,termBlock,smul_apply]

def coreB (α : Level) (s : Occupation) : ActualSpace 𝕜 :=
  ∑ i : Fin 8, weight 𝕜 (excitation α s) i • actualTensor 𝕜 (ladderLevel α s i) (Xop 𝕜 i (spinVector 𝕜 s))

theorem actualEquiv_coreTerm (α : Level) (s : Occupation) (i : Fin 8) :
    actualEquiv 𝕜 (weight 𝕜 (excitation α s) i • actualTensor 𝕜 (ladderLevel α s i) (Xop 𝕜 i (spinVector 𝕜 s))) =
      lp.single (E:=fun n : Level => Block 𝕜 n) 2 (excitation α s)
        (termBlock 𝕜 (excitation α s) (blockVector 𝕜 s (allowed_excitation α s)) i) := by
  by_cases h : excitation α s i=0
  · have ht : termBlock 𝕜 (excitation α s) (blockVector 𝕜 s (allowed_excitation α s)) i=0 := by
      apply Subtype.ext; simp [termBlock,weight,h]
    simp [weight,h,ht]
  · rw [map_smul,actualEquiv_tensor_at 𝕜 (excitation_ladder α s i h)
      (eigenSign_Xop 𝕜 s i _ (eigenSign_spinVector 𝕜 s)) (Xop_mem_ladderBlock 𝕜 i h),← lp.single_smul]
    rfl

theorem actualEquiv_coreB (α : Level) (s : Occupation) :
    actualEquiv 𝕜 (coreB 𝕜 α s) = lp.single (E:=fun n : Level => Block 𝕜 n) 2 (excitation α s)
      (blockOperator 𝕜 (excitation α s) (blockVector 𝕜 s (allowed_excitation α s))) := by
  rw [coreB,map_sum]
  simp_rw [actualEquiv_coreTerm]
  let x := blockVector 𝕜 s (allowed_excitation α s)
  change ∑ i : Fin 8,lp.single (E:=fun n : Level => Block 𝕜 n) 2 (excitation α s) (termBlock 𝕜 _ x i) = _
  have he := (map_sum (lp.singleContinuousLinearMap 𝕜 (fun n : Level => Block 𝕜 n) 2 (excitation α s))
    (fun i : Fin 8 => termBlock 𝕜 _ x i) Finset.univ).symm
  rw [← termBlock_sum 𝕜 _ x]
  exact he

theorem actualQ_core (a : ℝ) (ha : 0<a) (α : Level) (s : Occupation) :
    actualQ 𝕜 a ha (actualTensor 𝕜 α (spinVector 𝕜 s)) =
      (a^2+energy (excitation α s))⁻¹ • actualTensor 𝕜 α (spinVector 𝕜 s) := by
  apply (actualEquiv 𝕜).injective
  rw [actualQ,actualEquiv_transport,actualEquiv_basis,RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,actualEquiv_basis]
  apply lp.ext
  funext n
  rw [Q_apply,lp.coeFn_smul,Pi.smul_apply,← RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  change (a^2+energy n)⁻¹ • oscVector 𝕜 α s n = (a^2+energy (excitation α s))⁻¹ • oscVector 𝕜 α s n
  by_cases h : n=excitation α s
  · subst n; rfl
  · rw [oscVector,lp.single_apply_ne _ _ _ h,smul_zero,smul_zero]

theorem actualR_core (a : ℝ) (ha : 0<a) (α : Level) (s : Occupation) :
    actualR 𝕜 a ha (actualTensor 𝕜 α (spinVector 𝕜 s)) = (a^2+energy (excitation α s))⁻¹ • coreB 𝕜 α s := by
  apply (actualEquiv 𝕜).injective
  rw [actualR,actualEquiv_transport,actualEquiv_basis,RCLike.real_smul_eq_coe_smul (K:=𝕜),map_smul,actualEquiv_coreB]
  apply lp.ext
  funext n
  rw [R_apply,lp.coeFn_smul,Pi.smul_apply,← RCLike.real_smul_eq_coe_smul (K:=𝕜)]
  by_cases h : n=excitation α s
  · subst n; rw [oscVector,lp.single_apply_self,lp.single_apply_self]
  · rw [oscVector,lp.single_apply_ne _ _ _ h,map_zero,smul_zero]
    rw [lp.single_apply_ne _ _ _ h,smul_zero]

theorem actualTransform_core (α : Level) (s : Occupation) :
    actualTransform 𝕜 (actualTensor 𝕜 α (spinVector 𝕜 s)) =
      ((Real.sqrt (1+energy (excitation α s)):ℝ):𝕜)⁻¹ • coreB 𝕜 α s := by
  apply (actualEquiv 𝕜).injective
  rw [actualTransform,actualEquiv_transport,actualEquiv_basis,map_smul,actualEquiv_coreB]
  apply lp.ext
  funext n
  rw [boundedTransform_apply,lp.coeFn_smul,Pi.smul_apply]
  change ((Real.sqrt (1+energy n):ℝ):𝕜)⁻¹ • blockOperator 𝕜 n (oscVector 𝕜 α s n) = _
  by_cases h : n=excitation α s
  · subst n; rw [oscVector,lp.single_apply_self,lp.single_apply_self]
  · rw [oscVector,lp.single_apply_ne _ _ _ h,map_zero,smul_zero]
    rw [lp.single_apply_ne _ _ _ h,smul_zero]

end Bost.KK.BottOscillator
