module

public import Bost.Amenable.HigsonKasparovBottDirac
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

@[expose] public noncomputable section

universe u

open Set Filter Topology Module.End
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

variable (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

structure CompactWeight where
  resolvent : H →L[ℝ] H
  compact : IsCompactOperator resolvent
  symmetric : ∀ x y : H,⟪resolvent x,y⟫_ℝ=⟪x,resolvent y⟫_ℝ
  injective : Function.Injective resolvent
  positive : ∀ x,‖resolvent x‖^2 ≤ ⟪resolvent x,x⟫_ℝ

namespace CompactWeight

variable {H} (h : CompactWeight H)

def domain : Submodule ℝ H := LinearMap.range h.resolvent.toLinearMap

def preimage : h.domain ≃ₗ[ℝ] H :=
  (LinearEquiv.ofInjective h.resolvent.toLinearMap h.injective).symm

omit [CompleteSpace H] in
theorem resolvent_preimage (x : h.domain) : h.resolvent (h.preimage x)=x :=
  congrArg Subtype.val ((LinearEquiv.ofInjective h.resolvent.toLinearMap h.injective).apply_symm_apply x)

def toDomain (x : H) : h.domain := ⟨h.resolvent x,⟨x,rfl⟩⟩

omit [CompleteSpace H] in
theorem preimage_toDomain (x : H) : h.preimage (h.toDomain x)=x :=
  h.injective (h.resolvent_preimage _)

def weight : h.domain →ₗ[ℝ] H := h.preimage.toLinearMap-h.domain.subtype

omit [CompleteSpace H] in
theorem weight_apply (x : h.domain) : h.weight x=h.preimage x-(x:H) := rfl

omit [CompleteSpace H] in
theorem weight_toDomain (x : H) : h.weight (h.toDomain x)=x-h.resolvent x := by
  rw [weight_apply,preimage_toDomain]
  rfl

omit [CompleteSpace H] in
theorem weight_symmetric (x y : h.domain) : ⟪h.weight x,(y:H)⟫_ℝ=⟪(x:H),h.weight y⟫_ℝ := by
  rw [weight_apply,weight_apply,inner_sub_left,inner_sub_right]
  congr 1
  calc
    ⟪h.preimage x,(y:H)⟫_ℝ=⟪h.preimage x,h.resolvent (h.preimage y)⟫_ℝ := by
      rw [resolvent_preimage]
    _=⟪h.resolvent (h.preimage x),h.preimage y⟫_ℝ := (h.symmetric _ _).symm
    _=⟪(x:H),h.preimage y⟫_ℝ := by rw [resolvent_preimage]

omit [CompleteSpace H] in
theorem weight_nonneg (x : h.domain) : 0 ≤ ⟪h.weight x,(x:H)⟫_ℝ := by
  have h₁ := h.positive (h.preimage x)
  rw [resolvent_preimage] at h₁
  rw [weight_apply,inner_sub_left,real_inner_self_eq_norm_sq,sub_nonneg,real_inner_comm]
  exact h₁

section Compress

variable (W : Submodule ℝ H) [FiniteDimensional ℝ W]

def corner : W →ₗ[ℝ] W :=
  W.orthogonalProjectionOnto.toLinearMap ∘ₗ h.resolvent.toLinearMap ∘ₗ W.subtype

omit [CompleteSpace H] in
theorem corner_injective : Function.Injective (h.corner W) := by
  refine (injective_iff_map_eq_zero _).mpr fun w hw => ?_
  have h₁ : ⟪h.resolvent w,(w:H)⟫_ℝ=0 := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w (h.resolvent w)]
    change ⟪h.corner W w,w⟫_ℝ=0
    rw [hw,inner_zero_left]
  have h₂ := h.positive w
  rw [h₁] at h₂
  have h₃ : h.resolvent w=0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h₂ (sq_nonneg _)))
  exact Subtype.ext (h.injective (h₃.trans (map_zero _).symm))

def cornerEquiv : W ≃ₗ[ℝ] W := LinearEquiv.ofInjectiveEndo (h.corner W) (h.corner_injective W)

def correction : H →L[ℝ] W :=
  (h.cornerEquiv W).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (W.orthogonalProjectionOnto.comp h.resolvent)

omit [CompleteSpace H] in
theorem corner_correction (u : H) :
    W.orthogonalProjectionOnto (h.resolvent (h.correction W u : H))=
      W.orthogonalProjectionOnto (h.resolvent u) :=
  (h.cornerEquiv W).apply_symm_apply (W.orthogonalProjectionOnto (h.resolvent u))

def compressedLift : Wᗮ →L[ℝ] H :=
  h.resolvent.comp (Wᗮ.subtypeL-W.subtypeL.comp ((h.correction W).comp Wᗮ.subtypeL))

omit [CompleteSpace H] in
theorem compressedLift_apply (u : Wᗮ) :
    h.compressedLift W u=h.resolvent ((u:H)-(h.correction W u : H)) := rfl

omit [CompleteSpace H] in
theorem compressedLift_mem (u : Wᗮ) : h.compressedLift W u ∈ Wᗮ := by
  rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff,compressedLift_apply,map_sub,map_sub,
    h.corner_correction,sub_self]

def compressedResolvent : Wᗮ →L[ℝ] Wᗮ :=
  (h.compressedLift W).codRestrict Wᗮ (h.compressedLift_mem W)

omit [CompleteSpace H] in
theorem inner_compressedResolvent (u v : Wᗮ) :
    ⟪h.compressedResolvent W u,v⟫_ℝ=⟪h.compressedLift W u,(v:H)-(h.correction W v : H)⟫_ℝ := by
  change ⟪h.compressedLift W u,(v:H)⟫_ℝ=_
  rw [inner_sub_right,Submodule.inner_left_of_mem_orthogonal (h.correction W v).property
    (h.compressedLift_mem W u),sub_zero]

omit [CompleteSpace H] in
theorem compressedResolvent_symmetric (u v : Wᗮ) :
    ⟪h.compressedResolvent W u,v⟫_ℝ=⟪u,h.compressedResolvent W v⟫_ℝ := by
  rw [real_inner_comm (h.compressedResolvent W v) u,inner_compressedResolvent,
    inner_compressedResolvent,compressedLift_apply,compressedLift_apply,h.symmetric,real_inner_comm]

omit [CompleteSpace H] in
theorem compressedResolvent_injective : Function.Injective (h.compressedResolvent W) := by
  refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
  have h₁ : (u:H)-(h.correction W u : H)=0 := by
    have h₂ : h.compressedLift W u=0 := congrArg Subtype.val hu
    exact h.injective (h₂.trans (map_zero _).symm)
  have h₃ : (u:H) ∈ W := by
    rw [sub_eq_zero.mp h₁]
    exact (h.correction W u).property
  exact Subtype.ext (inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h₃ u.property))

omit [CompleteSpace H] in
theorem compressedResolvent_positive (u : Wᗮ) :
    ‖h.compressedResolvent W u‖^2 ≤ ⟪h.compressedResolvent W u,u⟫_ℝ := by
  rw [inner_compressedResolvent]
  exact h.positive _

omit [CompleteSpace H] in
theorem compressedResolvent_compact : IsCompactOperator (h.compressedResolvent W) := by
  have h₁ : IsCompactOperator (h.compressedLift W) := h.compact.comp_clm _
  exact h₁.codRestrict (h.compressedLift_mem W) W.isClosed_orthogonal

def compress : CompactWeight Wᗮ where
  resolvent := h.compressedResolvent W
  compact := h.compressedResolvent_compact W
  symmetric := h.compressedResolvent_symmetric W
  injective := h.compressedResolvent_injective W
  positive := h.compressedResolvent_positive W

omit [CompleteSpace H] in
theorem mem_compress_domain (x : Wᗮ) :
    x ∈ (h.compress W).domain ↔ (x:H) ∈ h.domain := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨_,(h.compressedLift_apply W u).symm⟩
  intro hx
  let z := h.preimage ⟨x,hx⟩
  have hz : h.resolvent z=x := h.resolvent_preimage ⟨x,hx⟩
  let q : W := W.orthogonalProjectionOnto z
  let u : Wᗮ := ⟨z-q,W.sub_starProjection_mem_orthogonal z⟩
  have hc : h.correction W u=-q := by
    refine (h.cornerEquiv W).injective ?_
    change W.orthogonalProjectionOnto (h.resolvent (h.correction W u : H))=
      W.orthogonalProjectionOnto (h.resolvent ((-q : W) : H))
    rw [h.corner_correction]
    change W.orthogonalProjectionOnto (h.resolvent (z-q))=_
    rw [map_sub,map_sub,hz,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal x.property,
      zero_sub,Submodule.coe_neg,map_neg,map_neg]
  refine ⟨u,Subtype.ext ?_⟩
  change h.compressedLift W u=x
  rw [compressedLift_apply,hc,Submodule.coe_neg,sub_neg_eq_add]
  change h.resolvent (z-q+q)=x
  rw [sub_add_cancel,hz]

omit [CompleteSpace H] in
theorem compress_weight (x : (h.compress W).domain) (hx : (x.val:H) ∈ h.domain) :
    (((h.compress W).weight x : Wᗮ) : H)=(h.weight ⟨x.val,hx⟩ : H)-
      W.starProjection (h.weight ⟨x.val,hx⟩) := by
  let u := (h.compress W).preimage x
  have hu : h.compressedLift W u=(x.val:H) :=
    congrArg Subtype.val ((h.compress W).resolvent_preimage x)
  have hz : h.preimage ⟨x.val,hx⟩=(u:H)-(h.correction W u : H) := by
    refine h.injective ?_
    rw [h.resolvent_preimage,← h.compressedLift_apply]
    exact hu.symm
  change (u:H)-(x.val:H)=_
  have h₁ : W.starProjection (u:H)=0 :=
    W.starProjection_apply_eq_zero_iff.mpr u.property
  have h₂ : W.starProjection (x.val:H)=0 := W.starProjection_apply_eq_zero_iff.mpr x.val.property
  have h₃ : W.starProjection (h.correction W u : H)=h.correction W u :=
    W.starProjection_eq_self_iff.mpr (h.correction W u).property
  rw [weight_apply,hz,map_sub,map_sub,h₁,h₂,h₃]
  module

end Compress

omit [CompleteSpace H] in
theorem eigenvalue_bounds {μ : ℝ} {v : H} (hv : v ≠ 0) (he : h.resolvent v=μ • v) : 0<μ ∧ μ ≤ 1 := by
  have h₁ := h.positive v
  rw [he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,real_inner_smul_left,
    real_inner_self_eq_norm_sq] at h₁
  have h₂ : 0<‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) 2
  have h₃ : μ^2 ≤ μ := le_of_mul_le_mul_right h₁ h₂
  have h₄ : μ ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at he
    exact hv (h.injective (he.trans (map_zero _).symm))
  have h₅ : 0<μ := (lt_of_lt_of_le (by positivity) h₃)
  exact ⟨h₅,by nlinarith⟩

theorem exists_eigenbasis : ∃ (ι : Type u) (b : HilbertBasis ι ℝ H) (μ : ι → ℝ),
    ∀ i,h.resolvent (b i)=μ i • b i := by
  classical
  let V (c : ULift.{u} ℝ) : Submodule ℝ H := eigenspace (h.resolvent : H →ₗ[ℝ] H) c.down
  have hV (c : ULift.{u} ℝ) : FiniteDimensional ℝ (V c) := by
    by_cases hc : c.down=0
    · have h₀ : V c=⊥ := by
        refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
        have h₁ : h.resolvent x=c.down • x := mem_eigenspace_iff.mp hx
        rw [hc,zero_smul] at h₁
        exact h.injective (h₁.trans (map_zero _).symm)
      rw [h₀]
      infer_instance
    · exact ContinuousLinearMap.finite_dimensional_eigenspace h.compact _ hc
  have hinv (c : ULift.{u} ℝ) (x : H) (hx : x ∈ V c) : h.resolvent x ∈ V c := by
    have h₁ : h.resolvent x=c.down • x := mem_eigenspace_iff.mp hx
    rw [h₁]
    exact (V c).smul_mem _ hx
  have horth (c d : ULift.{u} ℝ) (hcd : c ≠ d) (x : H) (hx : x ∈ V c) (y : H) (hy : y ∈ V d) :
      ⟪x,y⟫_ℝ=0 := by
    have hsym : (h.resolvent : H →ₗ[ℝ] H).IsSymmetric := h.symmetric
    exact hsym.orthogonalFamily_eigenspaces (fun e => hcd (ULift.down_injective e)) ⟨x,hx⟩ ⟨y,hy⟩
  let S (c : ULift.{u} ℝ) : V c →ₗ[ℝ] V c := (h.resolvent : H →ₗ[ℝ] H).restrict (hinv c)
  have hS (c : ULift.{u} ℝ) : (S c).IsSymmetric := fun x y => h.symmetric x y
  let e (c : ULift.{u} ℝ) := (hS c).eigenvectorBasis (n:=Module.finrank ℝ (V c)) rfl
  let b (j : Σ c,Fin (Module.finrank ℝ (V c))) : H := (e j.1 j.2 : H)
  let μ (j : Σ c,Fin (Module.finrank ℝ (V c))) : ℝ := (hS j.1).eigenvalues rfl j.2
  have he (j : Σ c,Fin (Module.finrank ℝ (V c))) : h.resolvent (b j)=μ j • b j :=
    congrArg Subtype.val ((hS j.1).apply_eigenvectorBasis rfl j.2)
  have hb : Orthonormal ℝ b := by
    refine ⟨fun j => (e j.1).orthonormal.1 j.2,fun j k hjk => ?_⟩
    obtain ⟨c,j⟩ := j
    obtain ⟨d,k⟩ := k
    by_cases hcd : c=d
    · subst hcd
      exact (e c).orthonormal.2 fun h' => hjk (congrArg (Sigma.mk c) h')
    · exact horth c d hcd _ (e c j).property _ (e d k).property
  have htot : (Submodule.span ℝ (range b))ᗮ=⊥ := by
    have h₁ : (⨆ c : ℝ,eigenspace (h.resolvent : H →ₗ[ℝ] H) c) ≤ Submodule.span ℝ (range b) := by
      refine iSup_le fun c x hx => ?_
      let y : V ⟨c⟩ := ⟨x,hx⟩
      have h₂ : y=∑ j,(e ⟨c⟩).repr y j • e ⟨c⟩ j := ((e ⟨c⟩).sum_repr y).symm
      have h₃ : x=∑ j,(e ⟨c⟩).repr y j • b ⟨⟨c⟩,j⟩ := by
        have h₄ := congrArg (V ⟨c⟩).subtype h₂
        rw [map_sum] at h₄
        exact h₄
      rw [h₃]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
    refine le_bot_iff.mp (le_trans (Submodule.orthogonal_le h₁) ?_)
    exact (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h.compact h.symmetric).le
  refine ⟨_,HilbertBasis.mkOfOrthogonalEqBot hb htot,μ,fun j => ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact he j

def Index : Type u := h.exists_eigenbasis.choose

def basis : HilbertBasis h.Index ℝ H := h.exists_eigenbasis.choose_spec.choose

def eigenvalue : h.Index → ℝ := h.exists_eigenbasis.choose_spec.choose_spec.choose

theorem resolvent_basis (i : h.Index) : h.resolvent (h.basis i)=h.eigenvalue i • h.basis i :=
  h.exists_eigenbasis.choose_spec.choose_spec.choose_spec i

theorem eigenvalue_pos (i : h.Index) : 0<h.eigenvalue i :=
  (h.eigenvalue_bounds (h.basis.orthonormal.ne_zero i) (h.resolvent_basis i)).1

theorem eigenvalue_le_one (i : h.Index) : h.eigenvalue i ≤ 1 :=
  (h.eigenvalue_bounds (h.basis.orthonormal.ne_zero i) (h.resolvent_basis i)).2

theorem basis_eq (i : h.Index) : h.basis i=h.resolvent ((h.eigenvalue i)⁻¹ • h.basis i) := by
  rw [map_smul,resolvent_basis,smul_smul,inv_mul_cancel₀ (h.eigenvalue_pos i).ne',one_smul]

theorem tendsto_eigenvalue : Tendsto h.eigenvalue cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [eventually_cofinite]
  by_contra hinf
  have hI : Set.Infinite {i | ¬dist (h.eigenvalue i) 0<ε} := hinf
  let f := hI.natEmbedding
  have hf (n : ℕ) : ε ≤ h.eigenvalue (f n) := by
    have h₁ := (f n).property
    rw [mem_ofPred_eq,not_lt,Real.dist_eq,sub_zero,abs_of_pos (h.eigenvalue_pos _)] at h₁
    exact h₁
  have hK := h.compact.isCompact_closure_image_closedBall 1
  have hmem (n : ℕ) : h.resolvent (h.basis (f n)) ∈
      closure (h.resolvent '' Metric.closedBall 0 1) :=
    subset_closure ⟨_,by rw [mem_closedBall_zero_iff,h.basis.orthonormal.1],rfl⟩
  obtain ⟨y,-,φ,hφ,hy⟩ := hK.tendsto_subseq hmem
  have hd := hy.cauchySeq
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hd ε hε
  have h₂ := hN N le_rfl (N+1) (Nat.le_succ N)
  have hne : (f (φ N) : h.Index) ≠ f (φ (N+1)) := fun e =>
    (hφ (Nat.lt_succ_self N)).ne (f.injective (Subtype.ext e))
  refine absurd h₂ (not_lt.mpr ?_)
  rw [Function.comp_apply,Function.comp_apply,dist_eq_norm,resolvent_basis,resolvent_basis]
  refine (sq_le_sq₀ hε.le (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real,norm_smul,norm_smul,h.basis.orthonormal.1,h.basis.orthonormal.1,
    real_inner_smul_left,real_inner_smul_right,h.basis.orthonormal.2 hne,mul_zero,mul_zero,
    mul_zero,sub_zero,mul_one,mul_one,Real.norm_of_nonneg (h.eigenvalue_pos _).le,
    Real.norm_of_nonneg (h.eigenvalue_pos _).le]
  nlinarith [hf (φ N),sq_nonneg (h.eigenvalue (f (φ (N+1)))),hε.le]

def energy (i : h.Index) : ℝ := (h.eigenvalue i)⁻¹-1

theorem energy_nonneg (i : h.Index) : 0 ≤ h.energy i :=
  sub_nonneg.mpr ((one_le_inv₀ (h.eigenvalue_pos i)).mpr (h.eigenvalue_le_one i))

theorem tendsto_energy : Tendsto h.energy cofinite atTop := by
  have h₁ : Tendsto h.eigenvalue cofinite (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.tendsto_eigenvalue,.of_forall h.eigenvalue_pos⟩
  exact tendsto_atTop_add_const_right _ (-1) (tendsto_inv_nhdsGT_zero.comp h₁)

def diagonalization : FockSpace.Diagonalization h.domain h.weight h.Index where
  basis := h.basis
  weight := h.energy
  mem i := ⟨_,(h.basis_eq i).symm⟩
  eigen i := by
    have h₁ : (⟨h.basis i,⟨_,(h.basis_eq i).symm⟩⟩ : h.domain)=
        h.toDomain ((h.eigenvalue i)⁻¹ • h.basis i) := Subtype.ext (h.basis_eq i)
    rw [h₁,weight_toDomain,← h.basis_eq,energy,sub_smul,one_smul]
  symmetric := h.weight_symmetric

end CompactWeight

end Bost.Amenable.HigsonKasparov
