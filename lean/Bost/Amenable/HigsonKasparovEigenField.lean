module

public import Bost.Amenable.HigsonKasparovDiagonal
public import Bost.Amenable.HigsonKasparovFieldOperator

@[expose] public noncomputable section

open Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

namespace OddTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : OddTransform H)

theorem resolvent_eigen (x t : ℝ) (u : H)
    (h : D.shifted x u=(t:ℂ) • D.root u) :
    D.resolvent x (D.root u)=((t:ℂ)-Complex.I)⁻¹ • D.root u ∧
      star (D.resolvent x) (D.root u)=star (((t:ℂ)-Complex.I)⁻¹) • D.root u := by
  have hn : (t:ℂ)-Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hn' : (t:ℂ)+Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  constructor
  · have h₁ := D.resolvent_mul_factor x u
    change D.resolvent x (D.shifted x u-Complex.I • D.root u)=D.root u at h₁
    rw [h,← sub_smul,map_smul] at h₁
    rw [← inv_smul_smul₀ hn (D.resolvent x (D.root u)),h₁]
  · have h₁ : star (D.resolvent x)*(D.shifted x+Complex.I • D.root)=D.root := by
      rw [D.star_resolvent,(D.commute_minus_rootWeight x).eq,mul_assoc,D.factor_minus_plus,
        D.rootWeight_denominator]
    have h₂ := congrArg (fun T : H →L[ℂ] H => T u) h₁
    change star (D.resolvent x) (D.shifted x u+Complex.I • D.root u)=D.root u at h₂
    rw [h,← add_smul,map_smul] at h₂
    have h₃ : star (((t:ℂ)-Complex.I)⁻¹)=((t:ℂ)+Complex.I)⁻¹ := by
      rw [star_inv₀,star_sub,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,sub_neg_eq_add]
    rw [h₃,← inv_smul_smul₀ hn' (star (D.resolvent x) (D.root u)),h₂]

theorem fieldAt_of_resolvent_eigen (x t : ℝ) (v : H)
    (h₁ : D.resolvent x v=((t:ℂ)-Complex.I)⁻¹ • v)
    (h₂ : star (D.resolvent x) v=star (((t:ℂ)-Complex.I)⁻¹) • v) (f : C₀(ℝ,ℂ)) :
    D.fieldAt x f v=f t • v ∧ star (D.fieldAt x f) v=star (f t) • v := by
  let A : NonUnitalStarSubalgebra ℂ C₀(ℝ,ℂ) :=
    { carrier := {g | D.fieldAt x g v=g t • v ∧ star (D.fieldAt x g) v=star (g t) • v}
      zero_mem' := by
        constructor
        · rw [map_zero,_root_.zero_apply,ZeroAtInftyContinuousMap.zero_apply,zero_smul]
        · rw [map_zero,star_zero,_root_.zero_apply,ZeroAtInftyContinuousMap.zero_apply,
            star_zero,zero_smul]
      add_mem' := by
        intro a b ha hb
        constructor
        · rw [map_add,_root_.add_apply,ha.1,hb.1,← add_smul]
          rfl
        · rw [map_add,star_add,_root_.add_apply,ha.2,hb.2,← add_smul,← star_add]
          rfl
      mul_mem' := by
        intro a b ha hb
        constructor
        · change D.fieldAt x (a*b) v=(a t*b t) • v
          rw [map_mul]
          change D.fieldAt x a (D.fieldAt x b v)=_
          rw [hb.1,map_smul,ha.1,smul_smul,mul_comm]
        · change star (D.fieldAt x (a*b)) v=star (a t*b t) • v
          rw [map_mul,star_mul]
          change star (D.fieldAt x b) (star (D.fieldAt x a) v)=_
          rw [ha.2,map_smul,hb.2,smul_smul,← star_mul']
      smul_mem' := by
        intro c a ha
        constructor
        · change D.fieldAt x (c • a) v=(c*a t) • v
          rw [map_smul,_root_.smul_apply,ha.1,smul_smul]
        · change star (D.fieldAt x (c • a)) v=star (c*a t) • v
          rw [map_smul,star_smul,_root_.smul_apply,ha.2,smul_smul,← star_mul']
      star_mem' := by
        intro a ha
        constructor
        · change D.fieldAt x (star a) v=star (a t) • v
          rw [map_star]
          exact ha.2
        · change star (D.fieldAt x (star a)) v=star (star (a t)) • v
          rw [map_star,star_star,star_star]
          exact ha.1 }
  have hclosed : IsClosed (A : Set C₀(ℝ,ℂ)) := by
    have hF : Continuous (D.fieldAt x) := AddMonoidHomClass.continuous_of_bound (D.fieldAt x) 1
      fun a => (NonUnitalStarAlgHom.norm_apply_le (D.fieldAt x) a).trans_eq (one_mul _).symm
    have ht : Continuous fun a : C₀(ℝ,ℂ) => a t :=
      (LipschitzWith.of_dist_le_mul (K:=1) fun a b => by
        rw [NNReal.coe_one,one_mul]
        exact BoundedContinuousFunction.dist_coe_le_dist (f:=a.toBCF) (g:=b.toBCF) t).continuous
    exact (isClosed_eq (hF.clm_apply continuous_const) (ht.smul continuous_const)).inter
      (isClosed_eq (hF.star.clm_apply continuous_const) (ht.star.smul continuous_const))
  have hr : resolventFunction ∈ A := by
    constructor
    · rw [fieldAt_resolventFunction,resolventFunction_apply]
      exact h₁
    · rw [fieldAt_resolventFunction,resolventFunction_apply]
      exact h₂
  have hd : Dense (A : Set C₀(ℝ,ℂ)) :=
    dense_nonunitalStarSubalgebra A
      (fun s u hsu => ⟨resolventFunction,hr,fun he => hsu (resolventFunction_injective he)⟩)
      (fun u => ⟨resolventFunction,hr,resolventFunction_ne_zero u⟩)
  exact hclosed.closure_subset (hd f)

theorem fieldAt_eigen (x t : ℝ) (u : H) (h : D.shifted x u=(t:ℂ) • D.root u) (f : C₀(ℝ,ℂ)) :
    D.fieldAt x f (D.root u)=f t • D.root u :=
  (D.fieldAt_of_resolvent_eigen x t _ (D.resolvent_eigen x t u h).1
    (D.resolvent_eigen x t u h).2 f).1

end OddTransform

namespace FockSpace.Diagonalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι) (x : ℝ)

def shiftedBlock (ν : Multiset ι) : E.block ν →L[ℂ] E.block ν :=
  E.blockOperator ν+(x:ℂ) • E.parityBlock ν

theorem shiftedBlock_symmetric (ν : Multiset ι) :
    (E.shiftedBlock x ν : E.block ν →ₗ[ℂ] E.block ν).IsSymmetric := by
  have hp : IsSelfAdjoint (E.parityBlock ν) := by
    refine (isSelfAdjoint_iff' (A:=E.parityBlock ν)).mpr
      (ContinuousLinearMap.ext fun a => ?_)
    refine ext_inner_right ℂ fun b => ?_
    rw [adjoint_inner_left]
    change ⟪(a:Fock H),parity H (b:Fock H)⟫_ℂ=⟪parity H (a:Fock H),(b:Fock H)⟫_ℂ
    have h := (parity_selfAdjoint (H:=H)).isSymmetric (a:Fock H) (b:Fock H)
    exact h.symm
  have hx : IsSelfAdjoint ((x:ℂ) • E.parityBlock ν) :=
    IsSelfAdjoint.smul (show IsSelfAdjoint (x:ℂ) from Complex.conj_ofReal x) hp
  exact ((E.blockOperator_selfAdjoint ν).add hx).isSymmetric

abbrev EigenIndex := Σ ν : Multiset ι,Fin (Module.finrank ℂ (E.block ν))

def eigenVector (j : E.EigenIndex) : E.block j.1 :=
  (E.shiftedBlock_symmetric x j.1).eigenvectorBasis (n:=Module.finrank ℂ (E.block j.1)) rfl j.2

def eigenValue (j : E.EigenIndex) : ℝ :=
  (E.shiftedBlock_symmetric x j.1).eigenvalues (n:=Module.finrank ℂ (E.block j.1)) rfl j.2

theorem shiftedBlock_eigenVector (j : E.EigenIndex) :
    E.shiftedBlock x j.1 (E.eigenVector x j)=(E.eigenValue x j : ℂ) • E.eigenVector x j :=
  (E.shiftedBlock_symmetric x j.1).apply_eigenvectorBasis rfl j.2

theorem orthonormal_eigenVector :
    Orthonormal ℂ fun j : E.EigenIndex => (E.eigenVector x j : Fock H) := by
  refine ⟨fun j => ?_,fun j k hjk => ?_⟩
  · exact ((E.shiftedBlock_symmetric x j.1).eigenvectorBasis rfl).orthonormal.1 j.2
  · obtain ⟨ν,j⟩ := j
    obtain ⟨μ,k⟩ := k
    by_cases h : ν=μ
    · subst h
      exact ((E.shiftedBlock_symmetric x ν).eigenvectorBasis rfl).orthonormal.2
        fun h' => hjk (congrArg (Sigma.mk ν) h')
    · exact E.orthogonal_blocks h ⟨_,(E.eigenVector x ⟨ν,j⟩).property⟩
        ⟨_,(E.eigenVector x ⟨μ,k⟩).property⟩

theorem block_le_span_eigenVector (ν : Multiset ι) :
    E.block ν ≤ Submodule.span ℂ (range fun j : E.EigenIndex => (E.eigenVector x j : Fock H)) := by
  intro a ha
  let b := (E.shiftedBlock_symmetric x ν).eigenvectorBasis (n:=Module.finrank ℂ (E.block ν)) rfl
  have h₁ := congrArg (E.block ν).subtype (b.sum_repr ⟨a,ha⟩)
  rw [map_sum] at h₁
  change ∑ j,b.repr ⟨a,ha⟩ j • (b j : Fock H)=a at h₁
  rw [← h₁]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨ν,j⟩,rfl⟩)

theorem eigenVector_total :
    (Submodule.span ℂ (range fun j : E.EigenIndex => (E.eigenVector x j : Fock H)))ᗮ=⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
  refine eq_zero_of_inner E.dense_basisVector ?_
  rintro _ ⟨p,rfl⟩
  exact (Submodule.mem_orthogonal _ _).mp ha _
    (E.block_le_span_eigenVector x _ (E.basisVector_mem p))

def eigenBasis : HilbertBasis E.EigenIndex ℂ (Fock H) :=
  HilbertBasis.mkOfOrthogonalEqBot (E.orthonormal_eigenVector x) (E.eigenVector_total x)

theorem eigenBasis_apply (j : E.EigenIndex) : E.eigenBasis x j=(E.eigenVector x j : Fock H) := by
  rw [eigenBasis,HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem fieldHom_eigenBasis (f : C₀(ℝ,ℂ)) (j : E.EigenIndex) :
    E.oddTransform.fieldHom f x (E.eigenBasis x j)=f (E.eigenValue x j) • E.eigenBasis x j := by
  rw [eigenBasis_apply]
  let v := E.eigenVector x j
  let s : ℂ := (E.scale j.1 : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (E.scale_pos j.1).ne'
  let u : Fock H := (s⁻¹ • v : E.block j.1)
  have hr : E.oddTransform.root u=(v:Fock H) := by
    change E.root u=_
    rw [root,blockDiagonal_block]
    change ((s • (s⁻¹ • v) : E.block j.1) : Fock H)=_
    rw [smul_inv_smul₀ hs]
  have ht : E.oddTransform.transform u=(E.blockOperator j.1 v : Fock H) := by
    change E.transform u=_
    rw [transform,blockDiagonal_block]
    change ((s • E.blockOperator j.1 (s⁻¹ • v) : E.block j.1) : Fock H)=_
    rw [map_smul,smul_inv_smul₀ hs]
  have h₁ : E.oddTransform.shifted x u=(E.eigenValue x j : ℂ) • E.oddTransform.root u := by
    change E.oddTransform.transform u+(x:ℂ) • parity H (E.oddTransform.root u)=_
    rw [hr,ht]
    have h₂ := congrArg Subtype.val (E.shiftedBlock_eigenVector x j)
    exact h₂
  have h₃ := E.oddTransform.fieldAt_eigen x (E.eigenValue x j) u h₁ f
  rwa [hr] at h₃

theorem eigenValue_sq (j : E.EigenIndex) : E.eigenValue x j^2=E.energy j.1+x^2 := by
  have h₁ : E.shiftedBlock x j.1*E.shiftedBlock x j.1=((E.energy j.1+x^2 : ℝ) : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun a => ?_
    have ha := congrArg (fun T : E.block j.1 →L[ℂ] E.block j.1 => T a) (E.blockOperator_square j.1)
    change E.blockOperator j.1 (E.blockOperator j.1 a)=(E.energy j.1 : ℂ) • a at ha
    have hp : E.parityBlock j.1 (E.parityBlock j.1 a)=a := by
      refine Subtype.ext ?_
      change parity H (parity H (a:Fock H))=a
      exact congrArg (fun T : Fock H →L[ℂ] Fock H => T a) (parity_square (H:=H))
    have hc := E.parity_blockOperator j.1 a
    change E.shiftedBlock x j.1 (E.shiftedBlock x j.1 a)=((E.energy j.1+x^2 : ℝ) : ℂ) • a
    change E.blockOperator j.1 (E.blockOperator j.1 a+(x:ℂ) • E.parityBlock j.1 a)+
      (x:ℂ) • E.parityBlock j.1 (E.blockOperator j.1 a+(x:ℂ) • E.parityBlock j.1 a)=_
    rw [map_add,map_add,map_smul,map_smul,hp,ha,hc]
    push_cast
    module
  have h₂ := congrArg (fun T : E.block j.1 →L[ℂ] E.block j.1 => T (E.eigenVector x j)) h₁
  change E.shiftedBlock x j.1 (E.shiftedBlock x j.1 (E.eigenVector x j))=
    ((E.energy j.1+x^2 : ℝ) : ℂ) • E.eigenVector x j at h₂
  rw [shiftedBlock_eigenVector,map_smul,shiftedBlock_eigenVector,smul_smul,← pow_two] at h₂
  have h₃ : E.eigenVector x j ≠ 0 := fun h0 => by
    have h := ((E.shiftedBlock_symmetric x j.1).eigenvectorBasis rfl).orthonormal.ne_zero j.2
    exact h h0
  have h₄ := smul_left_injective ℂ h₃ h₂
  exact_mod_cast h₄

theorem exists_eigenValue_vacuum : ∃ j : E.EigenIndex,∀ x,E.eigenValue x j=x := by
  have h₀ : monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H) ∈ E.block 0 := by
    let p : Mode ι := ⟨0,0,Fin.elim0,Fin.elim0⟩
    have h := E.basisVector_mem p
    rw [show count p=(0 : Multiset ι) by simp [count,p]] at h
    have he : E.basisVector p=monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H) := by
      change monomial (fun i => E.basis (p.boson i)) (fun j => E.basis (p.fermion j))=_
      congr 1 <;> funext i <;> exact i.elim0
    rwa [he] at h
  have h₁ : monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H) ≠ 0 := by
    intro h
    have h₂ : ⟪monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H),
        monomial (Fin.elim0 : Fin 0 → H) (Fin.elim0 : Fin 0 → H)⟫_ℂ=1 := by
      rw [inner_monomial]
      simp [bosonForm,fermionForm,Matrix.permanent]
    rw [h,inner_zero_left] at h₂
    exact zero_ne_one h₂
  have h₃ : 0<Module.finrank ℂ (E.block 0) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨_,h₀⟩,fun h => h₁ (congrArg Subtype.val h)⟩
  refine ⟨⟨0,⟨0,h₃⟩⟩,fun x => ?_⟩
  let j : E.EigenIndex := ⟨0,⟨0,h₃⟩⟩
  have hb : E.blockOperator 0=0 := by
    have h := E.blockOperator_square 0
    rw [show E.energy 0=0 by simp [energy],Complex.ofReal_zero] at h
    have h' : E.blockOperator 0*E.blockOperator 0=0 :=
      h.trans (ContinuousLinearMap.ext fun v => zero_smul ℂ v)
    have hs := E.blockOperator_selfAdjoint 0
    refine ContinuousLinearMap.ext fun v => ?_
    refine inner_self_eq_zero (𝕜:=ℂ).mp ?_
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.star_eq_adjoint,
      hs.star_eq]
    change ⟪v,(E.blockOperator 0*E.blockOperator 0) v⟫_ℂ=0
    rw [h',_root_.zero_apply,inner_zero_right]
  have hp : E.parityBlock 0=1 := by
    refine ContinuousLinearMap.coe_injective (LinearMap.ext_on
      (s:=(E.block 0).subtype ⁻¹' (E.basisVector '' {p | count p=0}))
      (Submodule.span_span_coe_preimage ..) ?_)
    rintro ⟨_,hx⟩ ⟨p,hp,rfl⟩
    refine Subtype.ext ?_
    change parity H (E.basisVector p)=E.basisVector p
    have h₄ : p.fermions=0 := by
      have h₅ := congrArg Multiset.card (show count p=0 from hp)
      simp only [count,Multiset.card_add,Multiset.card_sum,Multiset.card_singleton,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
        Multiset.card_zero] at h₅
      omega
    change parity H (monomial (fun i => E.basis (p.boson i)) (fun j => E.basis (p.fermion j)))=_
    have h₆ : (-1:ℂ)^p.fermions=1 := by rw [h₄,pow_zero]
    rw [parity_monomial,h₆,one_smul]
    rfl
  have h₆ := E.shiftedBlock_eigenVector x j
  change (E.blockOperator 0+(x:ℂ) • E.parityBlock 0) (E.eigenVector x j)=_ at h₆
  rw [hb,hp,zero_add] at h₆
  change (x:ℂ) • E.eigenVector x j=(E.eigenValue x j : ℂ) • E.eigenVector x j at h₆
  have h₇ : E.eigenVector x j ≠ 0 := fun h0 =>
    ((E.shiftedBlock_symmetric x j.1).eigenvectorBasis rfl).orthonormal.ne_zero j.2 h0
  exact_mod_cast (smul_left_injective ℂ h₇ h₆).symm

theorem finite_energy_le (hc : ∀ R : ℝ,{i | E.weight i^2 ≤ R}.Finite)
    {m : ℝ} (hm : 0<m) (hm' : ∀ i,m ≤ E.weight i^2) (R : ℝ) : {ν | E.energy ν ≤ R}.Finite := by
  classical
  have hb : {ν : Multiset ι | E.energy ν ≤ R} ⊆
      {ν | (∀ i ∈ ν,E.weight i^2 ≤ R/2) ∧ ν.card ≤ ⌊R/(2*m)⌋₊} := by
    intro ν hν
    change E.energy ν ≤ R at hν
    rw [energy] at hν
    refine ⟨fun i hi => ?_,Nat.le_floor ?_⟩
    · have h := Multiset.single_le_sum (s:=ν.map fun i => E.weight i^2)
        (fun a ha => by
          obtain ⟨j,-,rfl⟩ := Multiset.mem_map.mp ha
          positivity) _ (Multiset.mem_map_of_mem _ hi)
      linarith
    · have h := Multiset.card_nsmul_le_sum (s:=ν.map fun i => E.weight i^2) (a:=m) (fun a ha => by
        obtain ⟨j,-,rfl⟩ := Multiset.mem_map.mp ha
        exact hm' j)
      rw [Multiset.card_map,nsmul_eq_mul] at h
      rw [le_div_iff₀ (by positivity)]
      linarith
  refine Set.Finite.subset ?_ hb
  let S : Finset ι := (hc (R/2)).toFinset
  let N := ⌊R/(2*m)⌋₊
  refine Set.Finite.subset (Finset.finite_toSet
    ((Finset.range (N+1)).biUnion fun n => (S.sym n).image fun s => s.val))
    fun ν hν => ?_
  rw [Finset.mem_coe,Finset.mem_biUnion]
  refine ⟨ν.card,Finset.mem_range.mpr (Nat.lt_succ_of_le hν.2),Finset.mem_image.mpr
    ⟨Sym.mk ν rfl,Finset.mem_sym_iff.mpr fun a ha => ?_,rfl⟩⟩
  exact (hc (R/2)).mem_toFinset.mpr (hν.1 a ha)

theorem tendsto_abs_eigenValue (hc : ∀ R : ℝ,{i | E.weight i^2 ≤ R}.Finite)
    {m : ℝ} (hm : 0<m) (hm' : ∀ i,m ≤ E.weight i^2) :
    Tendsto (fun j => |E.eigenValue x j|) cofinite atTop := by
  refine tendsto_atTop.mpr fun R => ?_
  rw [eventually_cofinite]
  have hf : {j : E.EigenIndex | E.energy j.1 ≤ R^2}.Finite := by
    have h := E.finite_energy_le hc hm hm' (R^2)
    refine Set.Finite.subset (h.biUnion (t:=fun ν => Set.range fun k :
      Fin (Module.finrank ℂ (E.block ν)) => (⟨ν,k⟩ : E.EigenIndex))
      fun ν _ => Set.finite_range _) fun j hj => ?_
    exact mem_biUnion hj ⟨j.2,rfl⟩
  refine hf.subset fun j hj => ?_
  change E.energy j.1 ≤ R^2
  change ¬R ≤ |E.eigenValue x j| at hj
  have h₁ := (sq_lt_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (not_le.mp hj).le)).mpr (not_le.mp hj)
  rw [sq_abs,eigenValue_sq] at h₁
  linarith [sq_nonneg x]

end FockSpace.Diagonalization

end Bost.Amenable.HigsonKasparov
