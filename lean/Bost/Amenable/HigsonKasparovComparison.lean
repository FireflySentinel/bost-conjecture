module

public import Bost.Amenable.HigsonKasparovDiagonal

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap TopologicalSpace
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*}

namespace Diagonalization

variable (E : Diagonalization D h ι)

def reweight (h' : D →ₗ[ℝ] H) (w : ι → ℝ) (he : ∀ i,h' ⟨E.basis i,E.mem i⟩=w i • E.basis i)
    (hs : ∀ x y : D,⟪h' x,(y:H)⟫_ℝ=⟪(x:H),h' y⟫_ℝ) : Diagonalization D h' ι :=
  ⟨E.basis,w,E.mem,he,hs⟩

theorem coe_component (ν : Multiset ι) (a : Fock H) :
    (E.component ν a : Fock H)=(E.block ν).starProjection a := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (E.component ν a).property
    fun w hw => ?_).symm
  have h := E.inner_component ν ⟨w,hw⟩ a
  rw [Submodule.coe_inner] at h
  change ⟪w,(E.component ν a : Fock H)⟫_ℂ=⟪w,a⟫_ℂ at h
  exact inner_eq_zero_symm.mp (by rw [inner_sub_right,h,sub_self])

theorem norm_actMap_le (h' : D →ₗ[ℝ] H) (w : ι → ℝ)
    (he : ∀ i,h' ⟨E.basis i,E.mem i⟩=w i • E.basis i)
    (hs : ∀ x y : D,⟪h' x,(y:H)⟫_ℝ=⟪(x:H),h' y⟫_ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ i,|w i| ≤ M*|E.weight i|) (c : Mode D →₀ ℂ) :
    ‖actMap D h' c‖ ≤ M*‖actMap D h c‖ := by
  let E' := E.reweight h' w he hs
  have hc (ν : Multiset ι) : ‖E'.component ν (coreMap D c)‖=‖E.component ν (coreMap D c)‖ := by
    rw [← Submodule.norm_coe,← Submodule.norm_coe,E'.coe_component,E.coe_component]
    rfl
  have hen (ν : Multiset ι) : E'.energy ν ≤ M^2*E.energy ν := by
    have h₁ : (ν.map fun i => E'.weight i^2).sum ≤ (ν.map fun i => M^2*E.weight i^2).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun i _ => ?_
      change w i^2 ≤ M^2*E.weight i^2
      rw [← sq_abs (w i),← sq_abs (E.weight i),← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hw i) 2
    rw [Multiset.sum_map_mul_left] at h₁
    unfold energy
    linarith
  have h₂ : ‖actMap D h' c‖^2 ≤ M^2*‖actMap D h c‖^2 := by
    refine hasSum_le (fun ν => ?_) (E'.hasSum_norm_action c)
      ((E.hasSum_norm_action c).mul_left (M^2))
    rw [hc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hen ν) (sq_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp ?_
  rwa [mul_pow]

def bott : Diagonalization D D.subtype ι :=
  E.reweight D.subtype (fun _ => 1) (fun i => (one_smul ℝ (E.basis i)).symm) fun _ _ => rfl

include E in
theorem norm_bott_le {r : ℝ} (hr : 0 ≤ r) (hw : ∀ i,r ≤ |E.weight i|) (c : Mode D →₀ ℂ) :
    r*‖actMap D D.subtype c‖ ≤ ‖actMap D h c‖ := by
  have h₁ := E.norm_actMap_le (r • D.subtype) (fun _ => r) (fun _ => rfl)
    (fun x y => by
      change ⟪r • (x:H),(y:H)⟫_ℝ=⟪(x:H),r • (y:H)⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_right]) zero_le_one
    (fun i => by
      rw [one_mul,abs_of_nonneg hr]
      exact hw i) c
  have h₂ : actMap D (r • D.subtype) c=(r:ℂ) • actMap D D.subtype c := by
    have hf : image D (r • D.subtype)=fun p => (r:ℂ) • image D D.subtype p :=
      funext (image_smul D r D.subtype)
    simp only [actMap,hf,Finsupp.linearCombination_apply,Finsupp.smul_sum,smul_comm _ (r:ℂ)]
  rwa [h₂,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr,one_mul] at h₁

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
