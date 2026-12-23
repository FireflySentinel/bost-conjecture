module

public import Bost.Amenable.HigsonKasparovDirectSumField
public import Bost.Amenable.HigsonKasparovCompressWeight

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open FockSpace

namespace CompactWeight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (h : CompactWeight H) (V W : Submodule ℝ H) [FiniteDimensional ℝ V]
  [FiniteDimensional ℝ W] (hVW : V ≤ W) (hW : Vᗮ ⊓ W ≤ h.domain)

def compressedSumBasis : HilbertBasis ((h.compress W).Index ⊕ Fin (Module.finrank ℝ ↥(Vᗮ ⊓ W))) ℝ Vᗮ :=
  ⟨(orthogonalSplit V W hVW).trans
    ((h.compress W).diagonalization.directSum (zeroDiagonalization ↥(Vᗮ ⊓ W))).basis.repr⟩

omit [FiniteDimensional ℝ V] in
theorem compressedSumBasis_apply (i : (h.compress W).Index ⊕ Fin (Module.finrank ℝ ↥(Vᗮ ⊓ W))) :
    h.compressedSumBasis V W hVW i=(orthogonalSplit V W hVW).symm
      (((h.compress W).diagonalization.directSum (zeroDiagonalization ↥(Vᗮ ⊓ W))).basis i) := by
  classical
  rw [← HilbertBasis.repr_symm_single]
  change (orthogonalSplit V W hVW).symm (((h.compress W).diagonalization.directSum
    (zeroDiagonalization ↥(Vᗮ ⊓ W))).basis.repr.symm (lp.single 2 i 1))=_
  rw [HilbertBasis.repr_symm_single]

omit [FiniteDimensional ℝ V] in
theorem coe_compressedSumBasis_inl (i : (h.compress W).Index) :
    (h.compressedSumBasis V W hVW (Sum.inl i) : H)=((h.compress W).basis i : H) := by
  rw [compressedSumBasis_apply,coe_orthogonalSplit_symm,Diagonalization.directSum_basis]
  change ((h.compress W).basis i : H)+((0 : ↥(Vᗮ ⊓ W)) : H)=_
  rw [ZeroMemClass.coe_zero,add_zero]

omit [FiniteDimensional ℝ V] in
theorem coe_compressedSumBasis_inr (i : Fin (Module.finrank ℝ ↥(Vᗮ ⊓ W))) :
    (h.compressedSumBasis V W hVW (Sum.inr i) : H) ∈ Vᗮ ⊓ W := by
  rw [compressedSumBasis_apply,coe_orthogonalSplit_symm,Diagonalization.directSum_basis]
  change ((0 : Wᗮ) : H)+(((zeroDiagonalization ↥(Vᗮ ⊓ W)).basis i : ↥(Vᗮ ⊓ W)) : H) ∈ _
  rw [ZeroMemClass.coe_zero,zero_add]
  exact SetLike.coe_mem _

def compressedSum : Diagonalization (h.compress V).domain (h.compressedSumWeight V W hW)
    ((h.compress W).Index ⊕ Fin (Module.finrank ℝ ↥(Vᗮ ⊓ W))) where
  basis := h.compressedSumBasis V W hVW
  weight := Sum.elim (h.compress W).energy fun _ => 0
  mem i := by
    refine (h.mem_compress_domain V _).mpr ?_
    rcases i with i | i
    · rw [coe_compressedSumBasis_inl]
      exact (h.mem_compress_domain W _).mp ((h.compress W).diagonalization.mem i)
    · exact hW (h.coe_compressedSumBasis_inr V W hVW i)
  eigen i := by
    have key (x : (h.compress V).domain) (hx : (x:Vᗮ)=h.compressedSumBasis V W hVW i) :
        h.compressedSumWeight V W hW x=
          Sum.elim (h.compress W).energy (fun _ => 0) i • (x:Vᗮ) := by
      rcases i with i | i
      · let u : (h.compress W).domain :=
          ⟨(h.compress W).basis i,(h.compress W).diagonalization.mem i⟩
        have hu : ((x:Vᗮ):H)=((u:Wᗮ):H) := by
          rw [hx]
          exact h.coe_compressedSumBasis_inl V W hVW i
        have he : (h.compress W).weight u=(h.compress W).energy i • (u:Wᗮ) :=
          (h.compress W).diagonalization.eigen i
        refine Subtype.ext ?_
        rw [h.compressedSumWeight_left V W hVW hW x u hu,he]
        change (h.compress W).energy i • ((u:Wᗮ):H)=(h.compress W).energy i • ((x:Vᗮ):H)
        rw [hu]
      · have hm : ((x:Vᗮ):H) ∈ Vᗮ ⊓ W := by
          rw [hx]
          exact h.coe_compressedSumBasis_inr V W hVW i
        rw [h.compressedSumWeight_right V W hW x hm]
        exact (zero_smul ℝ (x:Vᗮ)).symm
    exact key _ rfl
  symmetric x y := by
    change ⟪(h.compress V).weight x-h.compressError V W hW x,(y:Vᗮ)⟫_ℝ=
      ⟪(x:Vᗮ),(h.compress V).weight y-h.compressError V W hW y⟫_ℝ
    rw [inner_sub_left,inner_sub_right,(h.compress V).weight_symmetric,
      h.inner_compressError]

theorem compressedSum_weight_nonneg
    (i : (h.compress W).Index ⊕ Fin (Module.finrank ℝ ↥(Vᗮ ⊓ W))) :
    0 ≤ (h.compressedSum V W hVW hW).weight i := by
  rcases i with i | i
  · exact (h.compress W).energy_nonneg i
  · exact le_rfl

theorem fieldHom_compressedSum (f : C₀(ℝ,ℂ)) (x : ℝ)
    (ξ : Fock (WithLp 2 (Wᗮ × ↥(Vᗮ ⊓ W)))) :
    (h.compressedSum V W hVW hW).oddTransform.fieldHom f x
        (secondQuantizationEquiv (orthogonalSplit V W hVW).symm ξ)=
      secondQuantizationEquiv (orthogonalSplit V W hVW).symm
        (((h.compress W).diagonalization.directSum
          (zeroDiagonalization ↥(Vᗮ ⊓ W))).oddTransform.fieldHom f x ξ) :=
  Diagonalization.fieldHom_transport _ (h.compressedSum V W hVW hW)
    (orthogonalSplit V W hVW).symm (h.compressedSumBasis_apply V W hVW) rfl f x ξ

theorem fieldHom_perturb_compressedSum (r α : ℝ) (f : C₀(ℝ,ℂ)) (x : ℝ)
    (ξ : Fock (WithLp 2 (Wᗮ × ↥(Vᗮ ⊓ W)))) :
    ((h.compressedSum V W hVW hW).perturb r α).oddTransform.fieldHom f x
        (secondQuantizationEquiv (orthogonalSplit V W hVW).symm ξ)=
      secondQuantizationEquiv (orthogonalSplit V W hVW).symm
        ((((h.compress W).diagonalization.perturb r α).directSum
          ((zeroDiagonalization ↥(Vᗮ ⊓ W)).perturb r α)).oddTransform.fieldHom f x ξ) := by
  rw [← Diagonalization.fieldHom_perturb_directSum]
  exact Diagonalization.fieldHom_transport
    (((h.compress W).diagonalization.directSum (zeroDiagonalization ↥(Vᗮ ⊓ W))).perturb r α)
    ((h.compressedSum V W hVW hW).perturb r α)
    (orthogonalSplit V W hVW).symm (h.compressedSumBasis_apply V W hVW) rfl f x ξ

include hVW in
theorem tendsto_fieldHom_compressedSum [SeparableSpace H] (r : {α : ℝ // 0<α} → ℝ)
    (hr : ∀ α,0<r α) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun α : {α : ℝ // 0<α} =>
      ‖((h.compressedSum V W hVW hW).perturb (r α) α.val).oddTransform.fieldHom f-
        ((h.compress V).diagonalization.perturb (r α) α.val).oddTransform.fieldHom f‖)
      (comap Subtype.val (𝓝 0)) (𝓝 0) :=
  Diagonalization.tendsto_fieldHom_perturbation (h.compressedSum V W hVW hW)
    (h.compress V).diagonalization (h.compressedSum_weight_nonneg V W hVW hW)
    (h.compressError V W hW) (h.compressError_selfAdjoint V W hW)
    (h.compress_weight_eq_sum V W hW) r hr f

end CompactWeight

end Bost.Amenable.HigsonKasparov
