module

public import Bost.Almost.OscillatorCompact

@[expose] public section

noncomputable section
open scoped InnerProductSpace ENNReal
open ContinuousLinearMap Set

namespace Bost.Amenable


variable {m : ℕ}

theorem excitationEnergy_eq_zero (n : Fin m → ℕ) : excitationEnergy n = 0 ↔ n = 0 := by
  constructor
  · intro h
    funext j
    have hle : (n j:ℝ) ≤ ∑ k : Fin m, (n k:ℝ) := Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
    change 2*∑ k : Fin m, (n k:ℝ) = 0 at h
    have : (n j:ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (n j)]
    exact_mod_cast this
  · rintro rfl
    simp [excitationEnergy]

theorem excitationSubspace_zero :
    excitationSubspace (0 : Fin m → ℕ) = Submodule.span ℂ ({eK (∅ : Finset (Fin m))} : Set (Fock m)) := by
  unfold excitationSubspace
  congr 1
  ext v
  constructor
  · rintro ⟨L,hL,rfl⟩
    have h : L = ∅ := Finset.subset_empty.mp (hL.trans (by simp [excitationActive]))
    subst L
    exact mem_singleton _
  · intro hv
    refine ⟨∅,Finset.empty_subset _,?_⟩
    exact (mem_singleton_iff.mp hv).symm

def oscillatorVacuumBlock (m : ℕ) : ExcitationBlock (0 : Fin m → ℕ) :=
  ⟨eK (∅ : Finset (Fin m)),Submodule.subset_span ⟨∅,Finset.empty_subset _,rfl⟩⟩

def oscillatorVacuum (m : ℕ) : OscillatorSpace m := lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 0 (oscillatorVacuumBlock m)

theorem oscillatorVacuumBlock_norm : ‖oscillatorVacuumBlock m‖ = 1 := by
  change ‖eK (∅ : Finset (Fin m))‖ = 1
  rw [eK]
  exact EuclideanSpace.orthonormal_single.norm_eq_one _

theorem oscillatorVacuum_norm : ‖oscillatorVacuum m‖ = 1 := by
  rw [oscillatorVacuum,lp.norm_single (by norm_num),oscillatorVacuumBlock_norm]

theorem oscillatorBlock_zero (x : ExcitationBlock (0 : Fin m → ℕ)) : oscillatorBlockOperator 0 x = 0 := by
  apply norm_eq_zero.mp
  have h := oscillatorBlockOperator_norm_sq 0 x
  rw [(excitationEnergy_eq_zero _).2 rfl,zero_mul] at h
  nlinarith [norm_nonneg (oscillatorBlockOperator 0 x)]

theorem oscillatorTransform_ker_iff (x : OscillatorSpace m) :
    oscillatorTransform x = 0 ↔ ∃ c : ℂ, x = c • oscillatorVacuum m := by
  constructor
  · intro hx
    have hn (n : Fin m → ℕ) (h : n ≠ 0) : x n = 0 := by
      have hz : oscillatorBlockTransform n (x n) = 0 :=
        congrArg (fun w : OscillatorSpace m => w n) hx
      have hs := oscillatorBlockTransform_square n (x n)
      rw [hz,map_zero] at hs
      have he : 0 < excitationEnergy n := lt_of_le_of_ne (excitationEnergy_nonneg n) (Ne.symm ((excitationEnergy_eq_zero n).not.mpr h))
      have hd : ((excitationEnergy n/(1+excitationEnergy n):ℝ):ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos he (by positivity)).ne'
      exact (smul_eq_zero.mp hs.symm).resolve_left hd
    have hv : (x 0).val ∈ Submodule.span ℂ ({eK (∅ : Finset (Fin m))} : Set (Fock m)) :=
      excitationSubspace_zero (m := m) ▸ (x 0).property
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨c,lp.ext (funext fun n => ?_)⟩
    by_cases h : n = 0
    · subst n
      change x 0 = c • lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 0 (oscillatorVacuumBlock m) 0
      rw [lp.single_apply_self]
      exact Subtype.ext hc.symm
    · change x n = c • lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 0 (oscillatorVacuumBlock m) n
      rw [hn n h,lp.single_apply_ne _ _ _ h,smul_zero]
  · rintro ⟨c,rfl⟩
    rw [map_smul]
    suffices h : oscillatorTransform (oscillatorVacuum m) = 0 by rw [h,smul_zero]
    apply lp.ext
    funext n
    change oscillatorBlockTransform n (lp.single (E := fun n : Fin m → ℕ => ExcitationBlock n) 2 0 (oscillatorVacuumBlock m) n) = 0
    by_cases h : n = 0
    · subst n
      rw [lp.single_apply_self]
      change ((Real.sqrt (1+excitationEnergy (0 : Fin m → ℕ)):ℝ):ℂ)⁻¹ • oscillatorBlockOperator 0 (oscillatorVacuumBlock m) = 0
      rw [oscillatorBlock_zero,smul_zero]
    · rw [lp.single_apply_ne _ _ _ h,map_zero]

theorem oscillatorParity_preserves (n : Fin m → ℕ) (x : Fock m) (hx : x ∈ ExcitationBlock n) :
    par m x ∈ ExcitationBlock n := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L,hL,rfl⟩ := hx
    rw [par_eK]
    exact (ExcitationBlock n).smul_mem _ (Submodule.subset_span ⟨L,hL,rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy hx' hy' => rw [map_add]; exact Submodule.add_mem _ hx' hy'
  | smul a x hx hx' => rw [map_smul]; exact Submodule.smul_mem _ a hx'

def oscillatorBlockParity (n : Fin m → ℕ) : ExcitationBlock n →L[ℂ] ExcitationBlock n :=
  ((par m).restrict (oscillatorParity_preserves n)).toContinuousLinearMap

theorem oscillatorBlockParity_square (n : Fin m → ℕ) (x : ExcitationBlock n) :
    oscillatorBlockParity n (oscillatorBlockParity n x) = x :=
  Subtype.ext (congrArg (fun T : Module.End ℂ (Fock m) => T x.val) par_mul_par)

theorem oscillatorBlockParity_selfAdjoint (n : Fin m → ℕ) (x y : ExcitationBlock n) :
    ⟪oscillatorBlockParity n x,y⟫_ℂ = ⟪x,oscillatorBlockParity n y⟫_ℂ := inner_par x.val y.val

theorem oscillatorBlockParity_norm (n : Fin m → ℕ) (x : ExcitationBlock n) :
    ‖oscillatorBlockParity n x‖ = ‖x‖ := by
  have h := oscillatorBlockParity_selfAdjoint n x (oscillatorBlockParity n x)
  rw [oscillatorBlockParity_square,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  have hh : ((‖oscillatorBlockParity n x‖^2:ℝ):ℂ) = ((‖x‖^2:ℝ):ℂ) := by push_cast; exact h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective hh)

theorem oscillatorBlockParity_odd (n : Fin m → ℕ) (x : ExcitationBlock n) :
    oscillatorBlockParity n (oscillatorBlockTransform n x) = -oscillatorBlockTransform n (oscillatorBlockParity n x) := by
  have h := congrArg (fun T : Module.End ℂ (Fock m) => T x.val) (excitationOperator_odd n)
  apply Subtype.ext
  change par m (((Real.sqrt (1+excitationEnergy n):ℝ):ℂ)⁻¹ • excitationOperator n x.val) =
    -(((Real.sqrt (1+excitationEnergy n):ℝ):ℂ)⁻¹ • excitationOperator n (par m x.val))
  rw [map_smul]
  change par m (excitationOperator n x.val) = -(excitationOperator n (par m x.val)) at h
  rw [h,smul_neg]

theorem oscillatorVacuum_even : oscillatorBlockParity (0 : Fin m → ℕ) (oscillatorVacuumBlock m) = oscillatorVacuumBlock m := by
  apply Subtype.ext
  change par m (eK ∅) = _
  rw [par_eK]
  simp [oscillatorVacuumBlock]

end Bost.Amenable
