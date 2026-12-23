module

public import Bost.KK.BottOscillatorBasis
public import Bost.KK.BottOscillator
public import Bost.KK.BottOscillatorHermite

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap

namespace Bost.KK.BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

abbrev Occupation := Finset (Fin 8)

def allowed (n : Level) (s : Occupation) : Prop := ∀ i∈s, n i≠0

def occupation (s : Occupation) : Level := fun i => if i∈s then 1 else 0

def excitation (α : Level) (s : Occupation) : Level := α + occupation s

theorem allowed_excitation (α : Level) (s : Occupation) : allowed (excitation α s) s := by
  intro i hi
  simp [excitation,occupation,hi]

theorem excitation_sub_occupation (n : Level) (s : Occupation) (h : allowed n s) :
    excitation (n-occupation s) s = n := by
  funext i
  change n i - occupation s i + occupation s i = n i
  by_cases hi : i∈s
  · simpa [occupation,hi] using (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (h i hi)))
  · simp [occupation,hi]

theorem excitation_injective (s : Occupation) : Function.Injective (fun α => excitation α s) := by
  intro α β h
  funext i
  have he := congrFun h i
  change α i+occupation s i=β i+occupation s i at he
  omega

def blockVector {n : Level} (s : Occupation) (h : allowed n s) : Block 𝕜 n :=
  ⟨spinVector 𝕜 s,fun i hi => by
    have he : i∉s := fun hs => h i hs hi
    rw [Jop_spinVector,ite_eq_right he]⟩

def spinONB : OrthonormalBasis Occupation 𝕜 (SpinSpace 𝕜) :=
  (spinBasis 𝕜).toOrthonormalBasis (by
    have h : ⇑(spinBasis 𝕜)=spinVector 𝕜 := funext (spinBasis_apply 𝕜)
    rw [h]
    exact spinVector_orthonormal 𝕜)

theorem spinONB_apply (s : Occupation) : spinONB 𝕜 s = spinVector 𝕜 s := by
  simp [spinONB,spinBasis_apply]

theorem eq_zero_of_spin_inner (v : SpinSpace 𝕜) (hv : ∀ s, ⟪spinVector 𝕜 s,v⟫_𝕜=0) : v=0 := by
  apply (spinONB 𝕜).repr.injective
  ext s
  rw [map_zero,OrthonormalBasis.repr_apply_apply,spinONB_apply,hv]
  rfl

theorem inner_zero_of_not_allowed (n : Level) (x : Block 𝕜 n) (s : Occupation) (hs : ¬ allowed n s) :
    ⟪spinVector 𝕜 s,x.val⟫_𝕜 = 0 := by
  unfold allowed at hs
  push Not at hs
  obtain ⟨i,hi,hn⟩ := hs
  have he := Jop_selfAdjoint 𝕜 i (spinVector 𝕜 s) x.val
  rw [Jop_spinVector,ite_eq_left hi,x.property i hn,inner_neg_left] at he
  linear_combination (-1/2 : 𝕜) * he

theorem eq_zero_of_block_inner (n : Level) (x : Block 𝕜 n)
    (hx : ∀ (s : Occupation) (h : allowed n s), ⟪blockVector 𝕜 s h,x⟫_𝕜 = 0) : x=0 := by
  apply Subtype.ext
  apply eq_zero_of_spin_inner
  intro s
  by_cases hs : allowed n s
  · exact hx s hs
  · exact inner_zero_of_not_allowed 𝕜 n x s hs

def oscVector (α : Level) (s : Occupation) : OscillatorSpace 𝕜 :=
  lp.single (E:=fun n : Level => Block 𝕜 n) 2 (excitation α s) (blockVector 𝕜 s (allowed_excitation α s))

theorem single_inner_eq {n m : Level} (h : n=m) (v : Block 𝕜 n) (w : Block 𝕜 m) :
    ⟪lp.single (E:=fun n : Level => Block 𝕜 n) 2 n v,lp.single (E:=fun n : Level => Block 𝕜 n) 2 m w⟫_𝕜 = ⟪v.val,w.val⟫_𝕜 := by
  subst m
  rw [lp.inner_single_left,lp.single_apply_self]
  rfl

theorem oscVector_orthonormal : Orthonormal 𝕜 (fun a : Level × Occupation => oscVector 𝕜 a.1 a.2) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨α,s⟩ ⟨β,t⟩
  change ⟪oscVector 𝕜 α s,oscVector 𝕜 β t⟫_𝕜 = if (α,s)=(β,t) then 1 else 0
  by_cases h : excitation α s = excitation β t
  · have he : ⟪oscVector 𝕜 α s,oscVector 𝕜 β t⟫_𝕜 = ⟪spinVector 𝕜 s,spinVector 𝕜 t⟫_𝕜 := by
      exact single_inner_eq 𝕜 h _ _
    rw [he,orthonormal_iff_ite.mp (spinVector_orthonormal 𝕜)]
    have hp : (α,s)=(β,t) ↔ s=t := by
      constructor
      · exact congrArg Prod.snd
      · intro hs; subst t; exact Prod.ext (excitation_injective s h) rfl
    simp [hp]
  · have hp : (α,s)≠(β,t) := fun hp => h (congrArg (fun p : Level × Occupation => excitation p.1 p.2) hp)
    rw [ite_eq_right hp,oscVector,lp.inner_single_left,oscVector,lp.single_apply_ne _ _ _ h,inner_zero_right]

theorem eq_zero_of_osc_inner (x : OscillatorSpace 𝕜) (hx : ∀ α s, ⟪oscVector 𝕜 α s,x⟫_𝕜=0) : x=0 := by
  apply lp.ext
  funext n
  apply eq_zero_of_block_inner
  intro s h
  have he := hx (n-occupation s) s
  rw [oscVector,lp.inner_single_left] at he
  change ⟪spinVector 𝕜 s,(x (excitation (n-occupation s) s)).val⟫_𝕜=0 at he
  rw [excitation_sub_occupation n s h] at he
  exact he

def oscBasis : HilbertBasis (Level × Occupation) 𝕜 (OscillatorSpace 𝕜) :=
  HilbertBasis.mkOfOrthogonalEqBot (oscVector_orthonormal 𝕜) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine eq_zero_of_osc_inner 𝕜 x fun α s => ?_
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨(α,s),rfl⟩))

theorem oscBasis_apply (α : Level) (s : Occupation) : oscBasis 𝕜 (α,s)=oscVector 𝕜 α s :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (α,s)

end Bost.KK.BottOscillator

namespace Bost.KK.BottOscillator

variable (𝕜 : Type) [RCLike 𝕜]

abbrev ActualSpace := PiLp 2 (fun _ : SpinPair => EuclideanL2 𝕜)

def actualTensor (α : Level) (v : SpinSpace 𝕜) : ActualSpace 𝕜 :=
  WithLp.toLp 2 fun i => v i • hermiteLp 𝕜 α

theorem actualTensor_inner (α β : Level) (v w : SpinSpace 𝕜) :
    ⟪actualTensor 𝕜 α v,actualTensor 𝕜 β w⟫_𝕜 = ⟪v,w⟫_𝕜 * ⟪hermiteLp 𝕜 α,hermiteLp 𝕜 β⟫_𝕜 := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪v i • hermiteLp 𝕜 α,w i • hermiteLp 𝕜 β⟫_𝕜 = ⟪v i,w i⟫_𝕜 * ⟪hermiteLp 𝕜 α,hermiteLp 𝕜 β⟫_𝕜
  rw [inner_smul_left,inner_smul_right,RCLike.inner_apply]
  ring

theorem actualVector_orthonormal : Orthonormal 𝕜 (fun a : Level × Occupation => actualTensor 𝕜 a.1 (spinVector 𝕜 a.2)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨α,s⟩ ⟨β,t⟩
  rw [actualTensor_inner,orthonormal_iff_ite.mp (spinVector_orthonormal 𝕜),orthonormal_iff_ite.mp (orthonormal_hermiteLp 𝕜)]
  by_cases h : α=β <;> by_cases hs : s=t <;> simp [h,hs]

theorem actualTensor_inner_left (α : Level) (v : SpinSpace 𝕜) (x : ActualSpace 𝕜) :
    ⟪actualTensor 𝕜 α v,x⟫_𝕜 = ⟪v,WithLp.toLp 2 (fun i => ⟪hermiteLp 𝕜 α,x i⟫_𝕜)⟫_𝕜 := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪v i • hermiteLp 𝕜 α,x i⟫_𝕜 = ⟪v i,⟪hermiteLp 𝕜 α,x i⟫_𝕜⟫_𝕜
  rw [inner_smul_left,RCLike.inner_apply,mul_comm]

theorem eq_zero_of_actual_inner (x : ActualSpace 𝕜)
    (hx : ∀ α s, ⟪actualTensor 𝕜 α (spinVector 𝕜 s),x⟫_𝕜=0) : x=0 := by
  have he (α : Level) : (WithLp.toLp 2 (fun i => ⟪hermiteLp 𝕜 α,x i⟫_𝕜) : SpinSpace 𝕜)=0 := by
    apply eq_zero_of_spin_inner 𝕜
    intro s
    rw [← actualTensor_inner_left]
    exact hx α s
  apply PiLp.ext
  intro i
  change x i=0
  apply eq_zero_of_inner_hermiteLp 𝕜
  intro α
  exact congrArg (fun v : SpinSpace 𝕜 => v i) (he α)

def actualBasis : HilbertBasis (Level × Occupation) 𝕜 (ActualSpace 𝕜) :=
  HilbertBasis.mkOfOrthogonalEqBot (actualVector_orthonormal 𝕜) (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    refine eq_zero_of_actual_inner 𝕜 x fun α s => ?_
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span ⟨(α,s),rfl⟩))

theorem actualBasis_apply (α : Level) (s : Occupation) : actualBasis 𝕜 (α,s) = actualTensor 𝕜 α (spinVector 𝕜 s) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) (α,s)

def actualEquiv : ActualSpace 𝕜 ≃ₗᵢ[𝕜] OscillatorSpace 𝕜 :=
  (actualBasis 𝕜).repr.trans (oscBasis 𝕜).repr.symm

theorem actualEquiv_basis (α : Level) (s : Occupation) :
    actualEquiv 𝕜 (actualTensor 𝕜 α (spinVector 𝕜 s)) = oscVector 𝕜 α s := by
  rw [← actualBasis_apply,← oscBasis_apply]
  change (oscBasis 𝕜).repr.symm ((actualBasis 𝕜).repr (actualBasis 𝕜 (α,s))) = _
  rw [HilbertBasis.repr_self,HilbertBasis.repr_symm_single]

end Bost.KK.BottOscillator
