module

public import Bost.Amenable.HigsonKasparovPerturbation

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

theorem comparable {k₁ k₂ : D →ₗ[ℝ] H} {κ : Type*} [CompleteSpace H] [SeparableSpace H]
    (F₁ : Diagonalization D k₁ ι) (F₂ : Diagonalization D k₂ κ) {r α : ℝ} (hr : 0<r) (hα : 0<α)
    (hw : ∀ i,r ≤ |F₁.weight i|) (t : H →L[ℝ] H) (ht : IsSelfAdjoint t)
    (hk : ∀ x : D,k₂ x=k₁ x+(r*α) • t x) :
    OddTransform.Comparable F₁.oddTransform F₂.oddTransform (α*‖t‖) := by
  refine ⟨rfl,{u | F₁.root u ∈ LinearMap.range (coreMap D)},F₁.dense_coreDomain,fun u hu => ?_⟩
  obtain ⟨c,hc⟩ := hu
  obtain ⟨u',hu₁,hu₂⟩ := F₁.exists_graph c
  obtain ⟨v,hv₁,hv₂⟩ := F₂.exists_graph c
  have he : u=u' := F₁.root_injective (hc.symm.trans hu₁.symm)
  refine ⟨v,hv₁.trans hc,?_⟩
  change ‖F₂.transform v-F₁.transform u‖ ≤ α*‖t‖*‖F₁.transform u‖
  rw [he,hu₂,hv₂]
  have hrα : 0 ≤ r*α := (mul_pos hr hα).le
  have hsa : IsSelfAdjoint ((r*α) • t) := IsSelfAdjoint.smul (IsSelfAdjoint.all (r*α)) ht
  have h₁ := norm_action_sub_le k₁ k₂ ((r*α) • t) hsa hk c
  rw [norm_smul,Real.norm_of_nonneg hrα] at h₁
  have h₂ := F₁.norm_bott_le hr.le hw c
  refine h₁.trans ?_
  calc
    _ = α*‖t‖*(r*‖actMap D D.subtype c‖) := by ring
    _ ≤ α*‖t‖*‖actMap D k₁ c‖ :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg hα.le (norm_nonneg _))

def perturb (r α : ℝ) : Diagonalization D (r • (D.subtype+α • h)) ι :=
  E.reweight _ (fun i => r*(1+α*E.weight i))
    (fun i => by
      change r • (E.basis i+α • h ⟨E.basis i,E.mem i⟩)=_
      rw [E.eigen,smul_smul,show E.basis i+(α*E.weight i) • E.basis i=
        (1+α*E.weight i) • E.basis i by rw [add_smul,one_smul],smul_smul])
    (fun x y => by
      change ⟪r • ((x:H)+α • h x),(y:H)⟫_ℝ=⟪(x:H),r • ((y:H)+α • h y)⟫_ℝ
      rw [real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,E.symmetric])

theorem le_abs_perturb_weight (hp : ∀ i,0 ≤ E.weight i) {r α : ℝ} (hr : 0<r) (hα : 0<α) (i : ι) :
    r ≤ |(E.perturb r α).weight i| := by
  change r ≤ |r*(1+α*E.weight i)|
  have h : 1 ≤ 1+α*E.weight i := le_add_of_nonneg_right (mul_nonneg hα.le (hp i))
  rw [abs_of_nonneg (mul_nonneg hr.le (zero_le_one.trans h))]
  exact le_mul_of_one_le_right hr.le h

def rotate (U : H ≃ₗᵢ[ℝ] H) (hU : ∀ x ∈ D,U x ∈ D) (hU' : ∀ x ∈ D,U.symm x ∈ D) :
    Diagonalization D ((U.toLinearEquiv : H →ₗ[ℝ] H) ∘ₗ h ∘ₗ
      ((U.symm.toLinearEquiv : H →ₗ[ℝ] H).restrict hU')) ι where
  basis := ⟨U.symm.trans E.basis.repr⟩
  weight := E.weight
  mem i := by
    classical
    rw [← HilbertBasis.repr_symm_single]
    change U (E.basis.repr.symm (lp.single 2 i 1)) ∈ D
    rw [HilbertBasis.repr_symm_single]
    exact hU _ (E.mem i)
  eigen i := by
    classical
    have hb : (⟨U.symm.trans E.basis.repr⟩ : HilbertBasis ι ℝ H) i=U (E.basis i) := by
      rw [← HilbertBasis.repr_symm_single]
      change U (E.basis.repr.symm (lp.single 2 i 1))=_
      rw [HilbertBasis.repr_symm_single]
    have hx : ∀ hm,((U.symm.toLinearEquiv : H →ₗ[ℝ] H).restrict hU')
        ⟨(⟨U.symm.trans E.basis.repr⟩ : HilbertBasis ι ℝ H) i,hm⟩=⟨E.basis i,E.mem i⟩ := by
      intro hm
      refine Subtype.ext ?_
      change U.symm ((⟨U.symm.trans E.basis.repr⟩ : HilbertBasis ι ℝ H) i)=E.basis i
      rw [hb,U.symm_apply_apply]
    change U (h (((U.symm.toLinearEquiv : H →ₗ[ℝ] H).restrict hU') ⟨_,_⟩))=_
    rw [hx,E.eigen,map_smul,hb]
  symmetric x y := by
    change ⟪U (h ⟨U.symm x,hU' x x.property⟩),(y:H)⟫_ℝ=⟪(x:H),U (h ⟨U.symm y,hU' y y.property⟩)⟫_ℝ
    have h₁ (a b : H) : ⟪U a,b⟫_ℝ=⟪a,U.symm b⟫_ℝ := by
      rw [← U.inner_map_map a,U.apply_symm_apply]
    have h₂ (a b : H) : ⟪a,U b⟫_ℝ=⟪U.symm a,b⟫_ℝ := by
      rw [← U.inner_map_map (U.symm a),U.apply_symm_apply]
    rw [h₁,h₂]
    exact E.symmetric ⟨_,hU' x x.property⟩ ⟨_,hU' y y.property⟩

variable (U : H ≃ₗᵢ[ℝ] H) (hU : ∀ x ∈ D,U x ∈ D) (hU' : ∀ x ∈ D,U.symm x ∈ D)

theorem rotate_basis [DecidableEq ι] (i : ι) : (E.rotate U hU hU').basis i=U (E.basis i) := by
  rw [← HilbertBasis.repr_symm_single]
  change U (E.basis.repr.symm (lp.single 2 i 1))=_
  rw [HilbertBasis.repr_symm_single]

theorem rotate_basisVector (p : Mode ι) :
    (E.rotate U hU hU').basisVector p=secondQuantizationEquiv U (E.basisVector p) := by
  classical
  have h : (E.rotate U hU hU').basis=fun i => U (E.basis i) :=
    funext (E.rotate_basis U hU hU')
  rw [basisVector,basisVector,secondQuantizationEquiv_monomial,h]
  rfl

theorem rotate_action (p : Mode ι) :
    (E.rotate U hU hU').action p=secondQuantizationEquiv U (E.action p) := by
  simp only [action,rotate_basisVector,map_smul,map_add,map_sum]
  rfl

theorem transform_basisVector (p : Mode ι) :
    E.transform (E.basisVector p)=(E.scale (count p) : ℂ) • E.action p := by
  have h := E.blockDiagonal_block E.transformBlock E.norm_transformBlock_le (count p)
    ⟨E.basisVector p,E.basisVector_mem p⟩
  refine h.trans ?_
  change (E.scale (count p) : ℂ) • (E.blockOperator (count p)
    ⟨E.basisVector p,E.basisVector_mem p⟩ : Fock H)=_
  rw [E.blockOperator_basisVector]

theorem root_basisVector (p : Mode ι) :
    E.root (E.basisVector p)=(E.scale (count p) : ℂ) • E.basisVector p :=
  E.blockDiagonal_block E.rootBlock (fun ν => (E.norm_rootBlock_le ν).trans (E.scale_le_one ν))
    (count p) ⟨E.basisVector p,E.basisVector_mem p⟩

theorem rotate_transform (a : Fock H) :
    (E.rotate U hU hU').transform (secondQuantizationEquiv U a)=
      secondQuantizationEquiv U (E.transform a) := by
  let Γ := (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap
  have h : (E.rotate U hU hU').transform.comp Γ=Γ.comp E.transform := by
    refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
    rintro _ ⟨p,rfl⟩
    change (E.rotate U hU hU').transform (secondQuantizationEquiv U (E.basisVector p))=
      secondQuantizationEquiv U (E.transform (E.basisVector p))
    rw [← E.rotate_basisVector U hU hU',transform_basisVector,transform_basisVector,map_smul,
      rotate_action]
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T a) h

theorem rotate_root (a : Fock H) :
    (E.rotate U hU hU').root (secondQuantizationEquiv U a)=
      secondQuantizationEquiv U (E.root a) := by
  let Γ := (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap
  have h : (E.rotate U hU hU').root.comp Γ=Γ.comp E.root := by
    refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
    rintro _ ⟨p,rfl⟩
    change (E.rotate U hU hU').root (secondQuantizationEquiv U (E.basisVector p))=
      secondQuantizationEquiv U (E.root (E.basisVector p))
    rw [← E.rotate_basisVector U hU hU',root_basisVector,root_basisVector,map_smul,
      ← E.rotate_basisVector U hU hU']
    rfl
  exact congrArg (fun T : Fock H →L[ℂ] Fock H => T a) h

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
theorem oddTransform_ext {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {a b : OddTransform K} (h₁ : a.transform=b.transform) (h₂ : a.root=b.root)
    (h₃ : a.grade=b.grade) : a=b := by
  cases a
  cases b
  subst h₁ h₂ h₃
  rfl

theorem rotate_fieldAt (x : ℝ) (f : C₀(ℝ,ℂ)) :
    (E.rotate U hU hU').oddTransform.fieldAt x f=
      (secondQuantizationEquiv U).conjStarAlgEquiv (E.oddTransform.fieldAt x f) := by
  let e := (secondQuantizationEquiv U).conjStarAlgEquiv
  have hc {S T : Fock H →L[ℂ] Fock H}
      (h : ∀ a,S (secondQuantizationEquiv U a)=secondQuantizationEquiv U (T a)) : S=e T := by
    ext1 b
    obtain ⟨a,rfl⟩ := (secondQuantizationEquiv U).surjective b
    rw [h]
    change _=secondQuantizationEquiv U (T ((secondQuantizationEquiv U).symm
      (secondQuantizationEquiv U a)))
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hT : (E.rotate U hU hU').transform=e E.transform := hc (E.rotate_transform U hU hU')
  have hS : (E.rotate U hU hU').root=e E.root := hc (E.rotate_root U hU hU')
  have hg : parity H=e (parity H) := hc fun a => (parity_secondQuantization U a).symm
  have hi : Function.Injective (e E.oddTransform.root) := by
    change Function.Injective (e E.root)
    rw [← hS]
    exact (E.rotate U hU hU').root_injective
  have he : (E.rotate U hU hU').oddTransform=E.oddTransform.conjugate e hi :=
    oddTransform_ext hT hS hg
  rw [he,OddTransform.fieldAt_conjugate]

theorem tendsto_fieldHom_perturbation [CompleteSpace H] [SeparableSpace H] {h₁ h₂ : D →ₗ[ℝ] H}
    {κ : Type*} (E₁ : Diagonalization D h₁ ι) (E₂ : Diagonalization D h₂ κ)
    (hp : ∀ i,0 ≤ E₁.weight i) (t : H →L[ℝ] H) (ht : IsSelfAdjoint t)
    (hd : ∀ x : D,h₂ x=h₁ x+t x) (r : {α : ℝ // 0<α} → ℝ) (hr : ∀ α,0<r α) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun α : {α : ℝ // 0<α} =>
      ‖(E₁.perturb (r α) α.val).oddTransform.fieldHom f-
        (E₂.perturb (r α) α.val).oddTransform.fieldHom f‖)
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
  refine OddTransform.tendsto_fieldHom_sub _ _ (fun α => α.val*‖t‖) ?_
    (Eventually.of_forall fun α => mul_nonneg α.property.le (norm_nonneg _))
    (Eventually.of_forall fun α => ?_) f
  · simpa only [zero_mul] using (tendsto_comap (f:=fun α : {α : ℝ // 0<α} => α.val)
      (x:=𝓝 0)).mul_const ‖t‖
  refine comparable _ _ (hr α) α.property
    (E₁.le_abs_perturb_weight hp (hr α) α.property) t ht fun x => ?_
  change r α • ((x:H)+α.val • h₂ x)=r α • ((x:H)+α.val • h₁ x)+(r α*α.val) • t x
  rw [hd,smul_add α.val,← add_assoc,smul_add,smul_smul]

theorem eventually_fieldHom_scale_perturbation [CompleteSpace H] [SeparableSpace H]
    {h₁ h₂ : D →ₗ[ℝ] H} {κ : Type*} (E₁ : Diagonalization D h₁ ι) (E₂ : Diagonalization D h₂ κ)
    (hp : ∀ i,0 ≤ E₁.weight i) (t : H →L[ℝ] H) (ht : IsSelfAdjoint t)
    (hd : ∀ x : D,h₂ x=h₁ x+t x) (r : {α : ℝ // 0<α} → ℝ) (hr : ∀ α,0<r α) (f : C₀(ℝ,ℂ))
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ α : {α : ℝ // 0<α} in comap Subtype.val (𝓝 0),∀ s (hs : 0<s),
      ‖((E₁.perturb (r α) α.val).oddTransform.scale s hs).fieldHom f-
        ((E₂.perturb (r α) α.val).oddTransform.scale s hs).fieldHom f‖<δ := by
  refine OddTransform.eventually_fieldHom_scale_sub _ _ (fun α => α.val*‖t‖) ?_
    (Eventually.of_forall fun α => mul_nonneg α.property.le (norm_nonneg _))
    (Eventually.of_forall fun α => ?_) f hδ
  · simpa only [zero_mul] using (tendsto_comap (f:=fun α : {α : ℝ // 0<α} => α.val)
      (x:=𝓝 0)).mul_const ‖t‖
  refine comparable _ _ (hr α) α.property
    (E₁.le_abs_perturb_weight hp (hr α) α.property) t ht fun x => ?_
  change r α • ((x:H)+α.val • h₂ x)=r α • ((x:H)+α.val • h₁ x)+(r α*α.val) • t x
  rw [hd,smul_add α.val,← add_assoc,smul_add,smul_smul]

theorem tendsto_fieldHom_rotate [CompleteSpace H] [SeparableSpace H] (hp : ∀ i,0 ≤ E.weight i)
    (t : H →L[ℝ] H) (ht : IsSelfAdjoint t)
    (hd : ∀ x : D,U (h ⟨U.symm x,hU' x x.property⟩)=h x+t x)
    (r : {α : ℝ // 0<α} → ℝ) (hr : ∀ α,0<r α) (f : C₀(ℝ,ℂ)) :
    Tendsto (fun α : {α : ℝ // 0<α} =>
      ‖(E.perturb (r α) α.val).oddTransform.fieldHom f-
        ((E.perturb (r α) α.val).rotate U hU hU').oddTransform.fieldHom f‖)
      (comap Subtype.val (𝓝 0)) (𝓝 0) := by
  refine OddTransform.tendsto_fieldHom_sub _ _ (fun α => α.val*‖t‖) ?_
    (Eventually.of_forall fun α => mul_nonneg α.property.le (norm_nonneg _))
    (Eventually.of_forall fun α => ?_) f
  · simpa only [zero_mul] using (tendsto_comap (f:=fun α : {α : ℝ // 0<α} => α.val)
      (x:=𝓝 0)).mul_const ‖t‖
  refine comparable _ _ (hr α) α.property
    (E.le_abs_perturb_weight hp (hr α) α.property) t ht fun x => ?_
  change U (r α • (U.symm x+α.val • h ⟨U.symm x,hU' x x.property⟩))=
    r α • ((x:H)+α.val • h x)+(r α*α.val) • t x
  rw [map_smul,map_add,map_smul,U.apply_symm_apply,hd,smul_add α.val,← add_assoc,smul_add,
    smul_smul]

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
