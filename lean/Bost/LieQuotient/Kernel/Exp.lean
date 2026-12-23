module

public import Bost.LieQuotient.Kernel.Flag
public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

open Filter Topology TensorProduct

namespace Bost.LieQuotient

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]

theorem mem_of_tendsto_apply (S : Submodule ℝ (Module.End ℝ V)) {f : ℕ → Module.End ℝ V}
    {g : Module.End ℝ V} (hf : ∀ N, f N ∈ S)
    (hg : ∀ v, Tendsto (fun N => f N v) atTop (𝓝 (g v))) : g ∈ S := by
  let b := Module.finBasis ℝ V
  let ev : Module.End ℝ V →ₗ[ℝ] (Fin (Module.finrank ℝ V) → V) :=
    LinearMap.pi fun i => LinearMap.applyₗ (b i)
  have hev : Function.Injective ev := fun x y h => b.ext fun i => congrFun h i
  have hclosed : IsClosed ((S.map ev : Submodule ℝ _) : Set (Fin (Module.finrank ℝ V) → V)) :=
    Submodule.closed_of_finiteDimensional _
  have hlim : Tendsto (fun N => ev (f N)) atTop (𝓝 (ev g)) :=
    tendsto_pi_nhds.mpr fun i => hg (b i)
  obtain ⟨x, hx, hxg⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun N => Submodule.mem_map_of_mem (hf N))
  rwa [hev hxg] at hx

def baseChangeStab (P : Submodule ℂ (ℂ ⊗[ℝ] V)) : Submodule ℝ (Module.End ℝ V) where
  carrier := {f | ∀ p ∈ P, f.baseChange ℂ p ∈ P}
  add_mem' := fun {f g} hf hg p hp => by
    rw [LinearMap.baseChange_add, LinearMap.add_apply]
    exact P.add_mem (hf p hp) (hg p hp)
  zero_mem' := fun p _ => by
    rw [LinearMap.baseChange_zero, LinearMap.zero_apply]
    exact P.zero_mem
  smul_mem' := fun c f hf p hp => by
    rw [LinearMap.baseChange_smul, LinearMap.smul_apply]
    exact P.smul_of_tower_mem c (hf p hp)

variable (𝔥 : LieSubalgebra ℝ (Module.End ℝ V))

def expSet : Set (V ≃ₗ[ℝ] V) :=
  {g | ∃ x ∈ 𝔥, ∀ v, HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((x ^ n) v)) (g v)}

theorem isSolvable_closure_expSet [LieAlgebra.IsSolvable 𝔥] :
    Group.IsSolvable (Subgroup.closure (expSet 𝔥)) := by
  let bc : (V ≃ₗ[ℝ] V) →* ((ℂ ⊗[ℝ] V) ≃ₗ[ℂ] (ℂ ⊗[ℝ] V)) :=
    { toFun := fun g => g.baseChange ℝ ℂ V V
      map_one' := LinearEquiv.baseChange_one ℝ ℂ V
      map_mul' := fun g h => LinearEquiv.baseChange_mul ℝ ℂ V g h }
  have hbc : Function.Injective bc := by
    intro g h hgh
    ext v
    have := congrArg (fun F : (ℂ ⊗[ℝ] V) ≃ₗ[ℂ] (ℂ ⊗[ℝ] V) =>
      TensorProduct.lid ℝ V ((Complex.reLm.rTensor V) (F ((1 : ℂ) ⊗ₜ v)))) hgh
    simpa [bc] using this
  let G := (lieStab (ℂ ⊗[ℝ] 𝔥) (ℂ ⊗[ℝ] V)).comap bc
  have hG : Group.IsSolvable G := by
    have := isSolvable_lieStab (ℂ ⊗[ℝ] 𝔥) _ (ℂ ⊗[ℝ] V) rfl
    exact Group.isSolvable_of_isSolvable_injective (f := bc.subgroupComap _)
      (fun x y h => Subtype.ext (hbc (congrArg Subtype.val h)))
  have hle : Subgroup.closure (expSet 𝔥) ≤ G := by
    rw [Subgroup.closure_le]
    rintro g ⟨x, hx, hg⟩
    show ∀ P : LieSubmodule ℂ (ℂ ⊗[ℝ] 𝔥) (ℂ ⊗[ℝ] V), ∀ p ∈ P, bc g p ∈ P
    intro P p hp
    have hx' : LieModule.toEnd ℝ 𝔥 V ⟨x, hx⟩ = x := by
      ext v
      rfl
    have hpow : ∀ n, ∀ q ∈ P, (x.baseChange ℂ ^ n) q ∈ P := by
      intro n
      induction n with
      | zero => exact fun q hq => hq
      | succ n ih =>
        intro q hq
        rw [pow_succ', Module.End.mul_apply]
        have h1 := P.lie_mem (x := (1 : ℂ) ⊗ₜ[ℝ] (⟨x, hx⟩ : 𝔥)) (ih q hq)
        rwa [← LieModule.toEnd_apply_apply (R := ℂ) (L := ℂ ⊗[ℝ] 𝔥) (M := ℂ ⊗[ℝ] V),
          LieModule.toEnd_baseChange, hx'] at h1
    have hS : (g : Module.End ℝ V) ∈ baseChangeStab P.toSubmodule := by
      refine mem_of_tendsto_apply _
        (f := fun N => ∑ n ∈ Finset.range N, ((n.factorial : ℝ)⁻¹) • x ^ n) ?_ ?_
      · intro N
        refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
        intro q hq
        rw [LinearMap.baseChange_pow]
        exact hpow n q hq
      · intro v
        refine (hg v).tendsto_sum_nat.congr fun N => ?_
        simp [LinearMap.sum_apply]
    exact hS p hp
  exact Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
    (Subgroup.inclusion_injective hle)

end Bost.LieQuotient
