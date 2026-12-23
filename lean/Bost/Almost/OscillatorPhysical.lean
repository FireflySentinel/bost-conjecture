module

public import Bost.Almost.OscillatorKernel
public import Bost.Amenable.HS

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set

namespace Bost.Amenable


variable {m : ℕ}

def oscillatorExcitation (α : Fin m → ℕ) (L : Finset (Fin m)) : Fin m → ℕ :=
  fun j => α j + if j ∈ L then 1 else 0

theorem oscillatorExcitation_active (α : Fin m → ℕ) (L : Finset (Fin m)) :
    L ⊆ excitationActive (oscillatorExcitation α L) := by
  intro j hj
  apply Finset.mem_filter.2
  exact ⟨Finset.mem_univ _,by simp [oscillatorExcitation,hj]⟩

theorem oscillatorExcitation_injective (L : Finset (Fin m)) : Function.Injective (fun α => oscillatorExcitation α L) := by
  intro α β h
  funext j
  exact Nat.add_right_cancel (congrFun h j)

def oscillatorBasisVector (α : Fin m → ℕ) (L : Finset (Fin m)) : OscillatorSpace m :=
  lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 (oscillatorExcitation α L)
    ⟨eK L,Submodule.subset_span ⟨L,oscillatorExcitation_active α L,rfl⟩⟩

theorem oscillatorSingle_inner (n n' : Fin m → ℕ) (x : ExcitationBlock n) (y : ExcitationBlock n') :
    ⟪lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 n x,
      lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 n' y⟫_ℂ =
      if n=n' then ⟪x.val,y.val⟫_ℂ else 0 := by
  classical
  rw [lp.inner_single_left]
  by_cases h : n=n'
  · subst n'
    rw [lp.single_apply_self,ite_eq_left rfl]
    rfl
  · rw [lp.single_apply_ne _ _ _ h,inner_zero_right,ite_eq_right h]

theorem oscillatorBasisVector_inner (α β : Fin m → ℕ) (L K : Finset (Fin m)) :
    ⟪oscillatorBasisVector α L,oscillatorBasisVector β K⟫_ℂ = if α = β ∧ L = K then 1 else 0 := by
  classical
  rw [oscillatorBasisVector,oscillatorBasisVector,oscillatorSingle_inner]
  change (if oscillatorExcitation α L = oscillatorExcitation β K then ⟪eK L,eK K⟫_ℂ else 0) = _
  rw [inner_eK]
  by_cases hn : oscillatorExcitation α L = oscillatorExcitation β K
  · rw [ite_eq_left hn]
    by_cases hL : L = K
    · subst K
      have heq := oscillatorExcitation_injective L hn
      simp [heq]
    · simp [hL]
  · rw [ite_eq_right hn]
    have hne : ¬(α=β ∧ L=K) := fun h => hn (congrArg₂ oscillatorExcitation h.1 h.2)
    simp [hne]

theorem oscillatorBasis_orthonormal : Orthonormal ℂ
    (fun p : (Fin m → ℕ) × Finset (Fin m) => oscillatorBasisVector p.1 p.2) := by
  rw [orthonormal_iff_ite]
  rintro ⟨α,L⟩ ⟨β,K⟩
  rw [oscillatorBasisVector_inner]
  simp [Prod.ext_iff]

theorem oscillatorExcitation_surjective_on_active (n : Fin m → ℕ) (L : Finset (Fin m)) (hL : L ⊆ excitationActive n) :
    ∃ α, oscillatorExcitation α L = n := by
  refine ⟨fun j => n j - if j ∈ L then 1 else 0,?_⟩
  funext j
  by_cases hj : j ∈ L
  · have hn : n j ≠ 0 := (Finset.mem_filter.mp (hL hj)).2
    simp only [oscillatorExcitation,hj,ite_eq_left]
    omega
  · simp [oscillatorExcitation,hj]

theorem oscillatorBasisVector_inner_atBlock (x : OscillatorSpace m) (α : Fin m → ℕ) (L : Finset (Fin m)) :
    ⟪oscillatorBasisVector α L,x⟫_ℂ = ⟪eK L,(x (oscillatorExcitation α L)).val⟫_ℂ := by
  rw [oscillatorBasisVector,lp.inner_single_left]
  rfl

theorem oscillatorBasis_orthogonal_eq_bot :
    (Submodule.span ℂ (range (fun p : (Fin m → ℕ) × Finset (Fin m) => oscillatorBasisVector p.1 p.2)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_orthogonal'] at hx
  have hz (α : Fin m → ℕ) (L : Finset (Fin m)) : ⟪eK L,(x (oscillatorExcitation α L)).val⟫_ℂ = 0 := by
    rw [← oscillatorBasisVector_inner_atBlock]
    exact inner_eq_zero_symm.mp (hx _ (Submodule.subset_span ⟨(α,L),rfl⟩))
  apply lp.ext
  funext n
  apply Subtype.ext
  change (x n).val = 0
  have hl : ∀ y ∈ excitationSubspace n, ⟪y,(x n).val⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨L,hL,rfl⟩ := hy
      obtain ⟨α,hα⟩ := oscillatorExcitation_surjective_on_active n L hL
      exact Eq.mp (congrArg (fun n => ⟪eK L,(x n).val⟫_ℂ = 0) hα) (hz α L)
    | zero => simp
    | add y z hy hz hy' hz' => rw [inner_add_left,hy',hz',add_zero]
    | smul a y hy hy' => rw [inner_smul_left,hy',mul_zero]
  exact inner_self_eq_zero.mp (hl _ (x n).property)

def oscillatorHilbertBasis (m : ℕ) : HilbertBasis ((Fin m → ℕ) × Finset (Fin m)) ℂ (OscillatorSpace m) :=
  HilbertBasis.mkOfOrthogonalEqBot oscillatorBasis_orthonormal oscillatorBasis_orthogonal_eq_bot

@[simp] theorem oscillatorHilbertBasis_apply (α : Fin m → ℕ) (L : Finset (Fin m)) :
    oscillatorHilbertBasis m (α,L) = oscillatorBasisVector α L := by
  rw [oscillatorHilbertBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]

def oscillatorPhysicalEquiv (m : ℕ) : HS m m ≃ₗᵢ[ℂ] OscillatorSpace m :=
  (hsBasis m m).repr.trans (oscillatorHilbertBasis m).repr.symm

theorem oscillatorPhysicalEquiv_apply (α : Fin m → ℕ) (L : Finset (Fin m)) :
    oscillatorPhysicalEquiv m (hsv α L) = oscillatorBasisVector α L := by
  change (oscillatorHilbertBasis m).repr.symm ((hsBasis m m).repr (hsv α L)) = _
  rw [← show hsBasis m m (α,L) = hsv α L by rw [hsBasis,HilbertBasis.coe_mkOfOrthogonalEqBot],HilbertBasis.repr_self,
    HilbertBasis.repr_symm_single,oscillatorHilbertBasis_apply]

def oscillatorPhysicalTransform (m : ℕ) : HS m m →L[ℂ] HS m m :=
  (oscillatorPhysicalEquiv m).symm.toLinearIsometry.toContinuousLinearMap.comp
    (oscillatorTransform.comp (oscillatorPhysicalEquiv m).toLinearIsometry.toContinuousLinearMap)

theorem oscillatorPhysicalTransform_selfAdjoint (x y : HS m m) :
    ⟪oscillatorPhysicalTransform m x,y⟫_ℂ = ⟪x,oscillatorPhysicalTransform m y⟫_ℂ := by
  have h₁ : ⟪oscillatorPhysicalEquiv m (oscillatorPhysicalTransform m x),oscillatorPhysicalEquiv m y⟫_ℂ =
      ⟪oscillatorPhysicalTransform m x,y⟫_ℂ :=
    by simp [inner_eq_sum_norm_sq_div_four, ← (oscillatorPhysicalEquiv m).norm_map]
  have h₂ : ⟪oscillatorPhysicalEquiv m x,oscillatorPhysicalEquiv m (oscillatorPhysicalTransform m y)⟫_ℂ =
      ⟪x,oscillatorPhysicalTransform m y⟫_ℂ :=
    by simp [inner_eq_sum_norm_sq_div_four, ← (oscillatorPhysicalEquiv m).norm_map]
  refine h₁.symm.trans (Eq.trans ?_ h₂)
  change ⟪oscillatorPhysicalEquiv m ((oscillatorPhysicalEquiv m).symm (oscillatorTransform (oscillatorPhysicalEquiv m x))),
      oscillatorPhysicalEquiv m y⟫_ℂ = ⟪oscillatorPhysicalEquiv m x,
      oscillatorPhysicalEquiv m ((oscillatorPhysicalEquiv m).symm (oscillatorTransform (oscillatorPhysicalEquiv m y)))⟫_ℂ
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,oscillatorTransform_selfAdjoint]

end Bost.Amenable
