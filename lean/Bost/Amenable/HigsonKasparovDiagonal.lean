module

public import Bost.Amenable.HigsonKasparovBottDirac
public import Bost.Amenable.HigsonKasparovFieldOperator
public import Bost.Amenable.HigsonKasparovHilbertSum

@[expose] public noncomputable section

open Set Filter Topology Equiv ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

attribute [local irreducible] monomial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace Diagonalization

variable {D : Submodule ℝ H} {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

def energy (ν : Multiset ι) : ℝ := 2*(ν.map fun i => E.weight i^2).sum

def count (p : Mode ι) : Multiset ι := ∑ i,{p.boson i}+∑ j,{p.fermion j}

theorem energy_nonneg (ν : Multiset ι) : 0 ≤ E.energy ν := by
  refine mul_nonneg zero_le_two (Multiset.sum_nonneg fun x hx => ?_)
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  exact sq_nonneg _

theorem energy_count (p : Mode ι) :
    E.energy (count p)=2*(∑ i,E.weight (p.boson i)^2+∑ j,E.weight (p.fermion j)^2) := by
  have h {n : ℕ} (f : Fin n → ι) :
      ((∑ i,({f i} : Multiset ι)).map fun i => E.weight i^2).sum=∑ i,E.weight (f i)^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Multiset.map_add,Multiset.sum_add,
        Multiset.map_singleton,Multiset.sum_singleton,ih]
  rw [energy,count,Multiset.map_add,Multiset.sum_add,h,h]

theorem count_lowMode (p : Mode ι) (j : Fin p.bosons) : count (lowMode p j)=count p := by
  obtain ⟨k,l,f,g⟩ := p
  match k, f, j with
  | n+1, f, j =>
    change ∑ i : Fin n,{f (j.succAbove i)}+∑ i : Fin (l+1),{(Fin.cons (f j) g : Fin (l+1) → ι) i}=
      ∑ i : Fin (n+1),{f i}+∑ i : Fin l,{g i}
    rw [Fin.sum_univ_succ (f:=fun i => ({(Fin.cons (f j) g : Fin (l+1) → ι) i} : Multiset ι)),
      Fin.sum_univ_succAbove (fun i => ({f i} : Multiset ι)) j]
    simp only [Fin.cons_zero,Fin.cons_succ]
    abel

theorem count_raiseMode (p : Mode ι) (j : Fin p.fermions) : count (raiseMode p j)=count p := by
  obtain ⟨k,l,f,g⟩ := p
  match l, g, j with
  | n+1, g, j =>
    change ∑ i : Fin (k+1),{(Fin.cons (g j) f : Fin (k+1) → ι) i}+∑ i : Fin n,{g (j.succAbove i)}=
      ∑ i : Fin k,{f i}+∑ i : Fin (n+1),{g i}
    rw [Fin.sum_univ_succ (f:=fun i => ({(Fin.cons (g j) f : Fin (k+1) → ι) i} : Multiset ι)),
      Fin.sum_univ_succAbove (fun i => ({g i} : Multiset ι)) j]
    simp only [Fin.cons_zero,Fin.cons_succ]
    abel

theorem finite_basisVector (ν : Multiset ι) : (E.basisVector '' {p | count p=ν}).Finite := by
  classical
  let n := Multiset.card ν
  let F (kl : Fin (n+1) × Fin (n+1)) :
      (Fin (kl.1:ℕ) → ν.toFinset) × (Fin (kl.2:ℕ) → ν.toFinset) → Fock H :=
    fun a => E.basisVector ⟨kl.1,kl.2,fun i => (a.1 i : ι),fun i => (a.2 i : ι)⟩
  refine (finite_iUnion fun kl => finite_range (F kl)).subset ?_
  rintro _ ⟨⟨k,l,f,g⟩,hp,rfl⟩
  change ∑ i : Fin k,({f i} : Multiset ι)+∑ i : Fin l,({g i} : Multiset ι)=ν at hp
  have hcard : k+l=n := by
    have h := congrArg Multiset.card hp
    simpa [Multiset.card_sum] using h
  have hf (i : Fin k) : f i ∈ ν.toFinset := by
    rw [Multiset.mem_toFinset,← hp]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
      ⟨i,Finset.mem_univ _,Multiset.mem_singleton_self _⟩))
  have hg (i : Fin l) : g i ∈ ν.toFinset := by
    rw [Multiset.mem_toFinset,← hp]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
      ⟨i,Finset.mem_univ _,Multiset.mem_singleton_self _⟩))
  exact mem_iUnion.mpr ⟨(⟨k,by omega⟩,⟨l,by omega⟩),
    ⟨(fun i => ⟨f i,hf i⟩,fun i => ⟨g i,hg i⟩),rfl⟩⟩

def block (ν : Multiset ι) : Submodule ℂ (Fock H) :=
  Submodule.span ℂ (E.basisVector '' {p | count p=ν})

instance block_finite (ν : Multiset ι) : FiniteDimensional ℂ (E.block ν) :=
  FiniteDimensional.span_of_finite ℂ (E.finite_basisVector ν)

theorem basisVector_mem (p : Mode ι) : E.basisVector p ∈ E.block (count p) :=
  Submodule.subset_span ⟨p,rfl,rfl⟩

theorem count_eq_of_form_ne_zero {n : ℕ} (f g : Fin n → ι) (σ : Perm (Fin n))
    (hσ : ∏ i,⟪E.basis (f (σ i)),E.basis (g i)⟫_ℝ ≠ 0) :
    ∑ i,({f i} : Multiset ι)=∑ i,({g i} : Multiset ι) := by
  classical
  have h (i : Fin n) : f (σ i)=g i := by
    by_contra hn
    exact (Finset.prod_ne_zero_iff.mp hσ i (Finset.mem_univ i)) (E.basis.orthonormal.2 hn)
  rw [← Equiv.sum_comp σ fun i => ({f i} : Multiset ι)]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

theorem inner_basisVector_eq_zero {p q : Mode ι} (h : count p ≠ count q) :
    ⟪E.basisVector p,E.basisVector q⟫_ℂ=0 := by
  classical
  obtain ⟨k,l,f,g⟩ := p
  obtain ⟨k',l',f',g'⟩ := q
  by_cases hs : k'=k ∧ l'=l
  · obtain ⟨rfl,rfl⟩ := hs
    rw [basisVector,basisVector,inner_monomial,Complex.ofReal_eq_zero]
    by_contra hn
    obtain ⟨hb,hf⟩ := mul_ne_zero_iff.mp hn
    apply h
    obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    rw [fermionForm,Matrix.det_apply'] at hf
    obtain ⟨τ,_,hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    exact congrArg₂ (· + ·) (E.count_eq_of_form_ne_zero f f' σ hσ)
      (E.count_eq_of_form_ne_zero g g' τ (right_ne_zero_of_mul hτ))
  · exact inner_monomial_ne _ _ _ _ hs

theorem orthogonal_blocks :
    OrthogonalFamily ℂ (fun ν => E.block ν) fun ν => (E.block ν).subtypeₗᵢ := by
  refine OrthogonalFamily.of_pairwise fun ν μ hn => ?_
  change E.block ν ⟂ E.block μ
  rw [block,block,Submodule.isOrtho_span]
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  refine E.inner_basisVector_eq_zero fun h => hn ?_
  rw [← hp,← hq,h]

theorem dense_basisVector : Dense (Submodule.span ℂ (range E.basisVector) : Set (Fock H)) := by
  have hs : Dense (Submodule.span ℝ (range E.basis) : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr E.basis.dense_span
  refine (dense_span_monomial_of hs).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,l,u,v,hu,hv,rfl⟩
  choose f hf using hu
  choose g hg using hv
  refine Submodule.subset_span ⟨⟨k,l,f,g⟩,?_⟩
  exact congrArg₂ monomial (funext hf) (funext hg)

theorem isHilbertSum : IsHilbertSum ℂ (fun ν => E.block ν) fun ν => (E.block ν).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ E.orthogonal_blocks ?_
  have h : Submodule.span ℂ (range E.basisVector) ≤ ⨆ ν,E.block ν := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    exact Submodule.mem_iSup_of_mem _ (E.basisVector_mem p)
  have ht : (Submodule.span ℂ (range E.basisVector)).topologicalClosure=⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp E.dense_basisVector
  rw [← ht]
  exact Submodule.topologicalClosure_mono h

def coefficients : Fock H ≃ₗᵢ[ℂ] lp (fun ν => E.block ν) 2 := E.isHilbertSum.linearIsometryEquiv

def component (ν : Multiset ι) : Fock H →L[ℂ] E.block ν :=
  (lp.evalCLM ℂ (fun ν => E.block ν) 2 ν).comp
    E.coefficients.toLinearIsometry.toContinuousLinearMap

theorem component_apply (ν : Multiset ι) (a : Fock H) : E.component ν a=E.coefficients a ν := rfl

theorem ext_component {a b : Fock H} (h : ∀ ν,E.component ν a=E.component ν b) : a=b :=
  E.coefficients.injective (lp.ext (funext h))

theorem coefficients_block [DecidableEq ι] (ν : Multiset ι) (x : E.block ν) :
    E.coefficients x=lp.single 2 ν x := by
  have h := E.isHilbertSum.linearIsometryEquiv_symm_apply_single x
  change E.coefficients.symm (lp.single 2 ν x)=(x:Fock H) at h
  rw [← h,LinearIsometryEquiv.apply_symm_apply]

theorem inner_component (ν : Multiset ι) (x : E.block ν) (a : Fock H) :
    ⟪x,E.component ν a⟫_ℂ=⟪(x:Fock H),a⟫_ℂ := by
  classical
  have h := E.coefficients.inner_map_map (x:Fock H) a
  rwa [E.coefficients_block,lp.inner_single_left] at h

theorem hasSum_norm_component (a : Fock H) :
    HasSum (fun ν => ‖E.component ν a‖^2) (‖a‖^2) := by
  have h : HasSum (fun ν => ‖E.coefficients a ν‖^2) (‖a‖^2) := by
    have h := lp.hasSum_norm (p:=2) (by norm_num) (E.coefficients a)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using h
  exact h

include E in
theorem ker_coreMap_le : LinearMap.ker (coreMap D) ≤ LinearMap.ker (actMap D h) := by
  intro c hc
  have h₀ : coreMap D c=coreMap D 0 := by
    rw [map_zero]
    exact hc
  have h₁ := actMap_eq_of_coreMap_eq D h E.symmetric E.dense_domain h₀
  rw [map_zero] at h₁
  exact h₁

def operator : LinearMap.range (coreMap (H:=H) D) →ₗ[ℂ] Fock H :=
  ((LinearMap.ker (coreMap D)).liftQ (actMap D h) E.ker_coreMap_le).comp
    (coreMap D).quotKerEquivRange.symm.toLinearMap

theorem operator_coreMap (c : Mode D →₀ ℂ) :
    E.operator ⟨coreMap D c,c,rfl⟩=actMap D h c := by
  have he : (coreMap D).quotKerEquivRange.symm ⟨coreMap D c,c,rfl⟩=Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext ((coreMap D).quotKerEquivRange_apply_mk c).symm
  change (LinearMap.ker (coreMap D)).liftQ (actMap D h) E.ker_coreMap_le
    ((coreMap D).quotKerEquivRange.symm _)=_
  rw [he,Submodule.liftQ_apply]

theorem basisVector_mem_range (p : Mode ι) : E.basisVector p ∈ LinearMap.range (coreMap D) :=
  ⟨Finsupp.single (E.basisMode p) 1,by
    rw [coreMap,Finsupp.linearCombination_single,one_smul,coreVector_basisMode]⟩

theorem operator_basisVector (p : Mode ι) :
    E.operator ⟨E.basisVector p,E.basisVector_mem_range p⟩=E.action p := by
  have h₁ : coreMap D (Finsupp.single (E.basisMode p) 1)=E.basisVector p := by
    rw [coreMap,Finsupp.linearCombination_single,one_smul,coreVector_basisMode]
  have h₂ : (⟨E.basisVector p,E.basisVector_mem_range p⟩ : LinearMap.range (coreMap D))=
      ⟨coreMap D (Finsupp.single (E.basisMode p) 1),_,rfl⟩ := Subtype.ext h₁.symm
  rw [h₂,E.operator_coreMap,actMap,Finsupp.linearCombination_single,one_smul,E.image_basisMode]

theorem block_le_range (ν : Multiset ι) : E.block ν ≤ LinearMap.range (coreMap D) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p,_,rfl⟩
  exact E.basisVector_mem_range p

theorem action_mem (p : Mode ι) : E.action p ∈ E.block (count p) := by
  refine Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sum_mem _ fun j _ => ?_)
    (Submodule.sum_mem _ fun j _ => ?_))
  · refine Submodule.smul_mem _ _ ?_
    rw [← count_lowMode p j]
    exact E.basisVector_mem _
  · refine Submodule.smul_mem _ _ ?_
    rw [← count_raiseMode p j]
    exact E.basisVector_mem _

def blockLinear (ν : Multiset ι) : E.block ν →ₗ[ℂ] Fock H :=
  E.operator.comp (Submodule.inclusion (E.block_le_range ν))

theorem blockLinear_mem (ν : Multiset ι) (x : E.block ν) : E.blockLinear ν x ∈ E.block ν := by
  have h : E.block ν ≤ ((E.block ν).comap (E.blockLinear ν)).map (E.block ν).subtype := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    have hm : E.basisVector p ∈ E.block ν := hp ▸ E.basisVector_mem p
    refine ⟨⟨E.basisVector p,hm⟩,?_,rfl⟩
    change E.operator ⟨E.basisVector p,_⟩ ∈ E.block ν
    rw [E.operator_basisVector,← hp]
    exact E.action_mem p
  obtain ⟨y,hy,he⟩ := h x.property
  rw [show x=y from Subtype.ext he.symm]
  exact hy

def blockOperator (ν : Multiset ι) : E.block ν →L[ℂ] E.block ν :=
  ((E.blockLinear ν).codRestrict (E.block ν) (E.blockLinear_mem ν)).toContinuousLinearMap

theorem blockOperator_basisVector (p : Mode ι) :
    (E.blockOperator (count p) ⟨E.basisVector p,E.basisVector_mem p⟩ : Fock H)=E.action p :=
  E.operator_basisVector p

theorem blockOperator_eq_of_core (ν : Multiset ι) (x : E.block ν) (c : Mode D →₀ ℂ)
    (hc : coreMap D c=x) : (E.blockOperator ν x : Fock H)=actMap D h c := by
  change E.operator (Submodule.inclusion (E.block_le_range ν) x)=_
  rw [show Submodule.inclusion (E.block_le_range ν) x=⟨coreMap D c,c,rfl⟩ from
    Subtype.ext hc.symm,E.operator_coreMap]

theorem inner_blockOperator (ν : Multiset ι) (x y : E.block ν) :
    ⟪E.blockOperator ν x,y⟫_ℂ=⟪x,E.blockOperator ν y⟫_ℂ := by
  obtain ⟨c,hc⟩ := E.block_le_range ν x.property
  obtain ⟨d,hd⟩ := E.block_le_range ν y.property
  rw [Submodule.coe_inner,Submodule.coe_inner,E.blockOperator_eq_of_core ν x c hc,
    E.blockOperator_eq_of_core ν y d hd,← hc,← hd,inner_actMap D h E.symmetric]

theorem blockOperator_selfAdjoint (ν : Multiset ι) : IsSelfAdjoint (E.blockOperator ν) :=
  isSelfAdjoint_iff_isSymmetric.mpr (E.inner_blockOperator ν)

theorem operator_action (p : Mode ι) (hp : E.action p ∈ LinearMap.range (coreMap D)) :
    E.operator ⟨E.action p,hp⟩=(E.energy (count p) : ℂ) • E.basisVector p := by
  obtain ⟨k,l,f,g⟩ := p
  let p : Mode ι := ⟨k,l,f,g⟩
  let R := LinearMap.range (coreMap (H:=H) D)
  let b (q : Mode ι) : R := ⟨E.basisVector q,E.basisVector_mem_range q⟩
  have hb (q : Mode ι) : E.operator (b q)=E.action q := E.operator_basisVector q
  let x : R := (Real.sqrt 2 : ℂ) • (∑ j : Fin k,(E.weight (f j) : ℂ) • b (lowMode p j)+
    ∑ j : Fin l,((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)) • b (raiseMode p j))
  have hx : (⟨E.action p,hp⟩ : R)=x := by
    apply Subtype.ext
    simp only [x,b,action,Submodule.coe_smul,Submodule.coe_add,AddSubmonoidClass.coe_finsetSum]
    rfl
  have h₁ : E.operator x=(Real.sqrt 2 : ℂ) • (∑ j : Fin k,(E.weight (f j) : ℂ) • E.action (lowMode p j)+
      ∑ j : Fin l,((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)) • E.action (raiseMode p j)) := by
    simp only [x,map_smul,map_add,map_sum,hb]
  have hr : (Real.sqrt 2 : ℂ)*(Real.sqrt 2 : ℂ)=2 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt zero_le_two,Complex.ofReal_ofNat]
  have h₂ : ∑ j : Fin k,(E.weight (f j) : ℂ) • E.action (lowMode p j)=
      (Real.sqrt 2 : ℂ) • ((∑ j : Fin k,∑ i : Fin (k-1),
        ((E.weight (f j) : ℂ)*(E.weight (drop j f i) : ℂ)) •
          E.basisVector (lowMode (lowMode p j) i))+
        ∑ i : Fin k,∑ j : Fin (l+1),((E.weight (f i) : ℂ)*((-1:ℂ)^(j:ℕ)*
          (E.weight ((Fin.cons (f i) g : Fin (l+1) → ι) j) : ℂ))) •
            E.basisVector (raiseMode (lowMode p i) j)) := by
    rw [← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (E.weight (f j) : ℂ) • ((Real.sqrt 2 : ℂ) •
      (∑ i : Fin (k-1),(E.weight (drop j f i) : ℂ) • E.basisVector (lowMode (lowMode p j) i)+
        ∑ i : Fin (l+1),((-1:ℂ)^(i:ℕ)*(E.weight ((Fin.cons (f j) g : Fin (l+1) → ι) i) : ℂ)) •
          E.basisVector (raiseMode (lowMode p j) i)))=_
    rw [smul_comm,smul_add,Finset.smul_sum,Finset.smul_sum]
    simp only [smul_smul]
  have h₃ : ∑ j : Fin l,((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)) • E.action (raiseMode p j)=
      (Real.sqrt 2 : ℂ) • ((∑ j : Fin l,∑ i : Fin (k+1),
        (((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
          (E.weight ((Fin.cons (g j) f : Fin (k+1) → ι) i) : ℂ)) •
            E.basisVector (lowMode (raiseMode p j) i))+
        ∑ j : Fin l,∑ i : Fin (l-1),(((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ))*
            ((-1:ℂ)^(i:ℕ)*(E.weight (drop j g i) : ℂ))) •
          E.basisVector (raiseMode (raiseMode p j) i)) := by
    rw [← Finset.sum_add_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((-1:ℂ)^(j:ℕ)*(E.weight (g j) : ℂ)) • ((Real.sqrt 2 : ℂ) •
      (∑ i : Fin (k+1),(E.weight ((Fin.cons (g j) f : Fin (k+1) → ι) i) : ℂ) •
          E.basisVector (lowMode (raiseMode p j) i)+
        ∑ i : Fin (l-1),((-1:ℂ)^(i:ℕ)*(E.weight (drop j g i) : ℂ)) •
          E.basisVector (raiseMode (raiseMode p j) i)))=_
    rw [smul_comm,smul_add,Finset.smul_sum,Finset.smul_sum]
    simp only [smul_smul]
  change E.operator ⟨E.action p,hp⟩=(E.energy (count p) : ℂ) • E.basisVector p
  rw [hx,h₁,h₂,h₃,← smul_add,smul_smul,hr,E.low_low f g,E.raise_raise f g,zero_add,add_zero,
    add_comm,E.low_raise f g,smul_smul,E.energy_count]
  refine congrArg (fun c : ℂ => c • E.basisVector p) ?_
  change _=((2*(∑ i : Fin k,E.weight (f i)^2+∑ j : Fin l,E.weight (g j)^2) : ℝ) : ℂ)
  push_cast
  ring

theorem blockOperator_square (ν : Multiset ι) :
    E.blockOperator ν*E.blockOperator ν=(E.energy ν : ℂ) • 1 := by
  refine ContinuousLinearMap.coe_injective (LinearMap.ext_on
    (s:=(E.block ν).subtype ⁻¹' (E.basisVector '' {p | count p=ν}))
    (Submodule.span_span_coe_preimage ..) ?_)
  rintro ⟨_,hx⟩ ⟨p,hp,rfl⟩
  change count p=ν at hp
  subst ν
  apply Subtype.ext
  change E.operator (Submodule.inclusion _ (E.blockOperator (count p) ⟨E.basisVector p,hx⟩))=
    (E.energy (count p) : ℂ) • E.basisVector p
  have hm : E.action p ∈ LinearMap.range (coreMap D) := E.block_le_range _ (E.action_mem p)
  rw [show Submodule.inclusion (E.block_le_range _)
      (E.blockOperator (count p) ⟨E.basisVector p,hx⟩)=⟨E.action p,hm⟩ from
    Subtype.ext (E.blockOperator_basisVector p),E.operator_action]

theorem norm_blockOperator_apply (ν : Multiset ι) (x : E.block ν) :
    ‖E.blockOperator ν x‖^2=E.energy ν*‖x‖^2 := by
  have h : ⟪E.blockOperator ν x,E.blockOperator ν x⟫_ℂ=(E.energy ν : ℂ)*⟪x,x⟫_ℂ := by
    rw [E.inner_blockOperator,show E.blockOperator ν (E.blockOperator ν x)=(E.energy ν : ℂ) • x from
      congrArg (fun T : E.block ν →L[ℂ] E.block ν => T x) (E.blockOperator_square ν),inner_smul_right]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_pow]
  exact h

def scale (ν : Multiset ι) : ℝ := (Real.sqrt (1+E.energy ν))⁻¹

theorem scale_nonneg (ν : Multiset ι) : 0 ≤ E.scale ν := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem scale_pos (ν : Multiset ι) : 0<E.scale ν :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith [E.energy_nonneg ν]))

theorem scale_sq (ν : Multiset ι) : E.scale ν^2*(1+E.energy ν)=1 := by
  have h : 0<1+E.energy ν := by linarith [E.energy_nonneg ν]
  rw [scale,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem scale_le_one (ν : Multiset ι) : E.scale ν ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.le_sqrt zero_le_one (by linarith [E.energy_nonneg ν]),one_pow]
  linarith [E.energy_nonneg ν]

def transformBlock (ν : Multiset ι) : E.block ν →L[ℂ] E.block ν :=
  (E.scale ν : ℂ) • E.blockOperator ν

def rootBlock (ν : Multiset ι) : E.block ν →L[ℂ] E.block ν := (E.scale ν : ℂ) • 1

theorem norm_rootBlock_le (ν : Multiset ι) : ‖E.rootBlock ν‖ ≤ E.scale ν := by
  refine opNorm_le_bound _ (E.scale_nonneg ν) fun x => ?_
  change ‖(E.scale ν : ℂ) • x‖ ≤ _
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (E.scale_nonneg ν)]

theorem norm_transformBlock_le (ν : Multiset ι) : ‖E.transformBlock ν‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  change ‖(E.scale ν : ℂ) • E.blockOperator ν x‖ ≤ ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (E.scale_nonneg ν),mul_pow,
    E.norm_blockOperator_apply,← mul_assoc]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  nlinarith [E.scale_sq ν,sq_nonneg (E.scale ν)]

def blockDiagonal (A : ∀ ν,E.block ν →L[ℂ] E.block ν) (hA : ∀ ν,‖A ν‖ ≤ 1) :
    Fock H →L[ℂ] Fock H :=
  E.coefficients.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((HilbertSum.fromBlocks A 1 zero_le_one hA).comp
      E.coefficients.toLinearIsometry.toContinuousLinearMap)

variable (A B : ∀ ν,E.block ν →L[ℂ] E.block ν) (hA : ∀ ν,‖A ν‖ ≤ 1) (hB : ∀ ν,‖B ν‖ ≤ 1)

theorem component_blockDiagonal (ν : Multiset ι) (a : Fock H) :
    E.component ν (E.blockDiagonal A hA a)=A ν (E.component ν a) := by
  change E.coefficients (E.coefficients.symm
    (HilbertSum.fromBlocks A 1 zero_le_one hA (E.coefficients a))) ν=_
  rw [LinearIsometryEquiv.apply_symm_apply,HilbertSum.fromBlocks_apply]
  rfl

theorem blockDiagonal_block (ν : Multiset ι) (x : E.block ν) :
    E.blockDiagonal A hA x=(A ν x : Fock H) := by
  classical
  refine E.coefficients.injective (lp.ext (funext fun μ => ?_))
  change E.component μ (E.blockDiagonal A hA x)=E.coefficients (A ν x) μ
  rw [component_blockDiagonal,component_apply,E.coefficients_block,E.coefficients_block]
  by_cases h : μ=ν
  · subst μ
    rw [lp.single_apply_self,lp.single_apply_self]
  · rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h,map_zero]

theorem blockDiagonal_selfAdjoint (h : ∀ ν,IsSelfAdjoint (A ν)) :
    IsSelfAdjoint (E.blockDiagonal A hA) := by
  refine isSelfAdjoint_iff_isSymmetric.mpr fun a b => ?_
  change ⟪E.blockDiagonal A hA a,b⟫_ℂ=⟪a,E.blockDiagonal A hA b⟫_ℂ
  rw [← E.coefficients.inner_map_map,← E.coefficients.inner_map_map a,lp.inner_eq_tsum,
    lp.inner_eq_tsum]
  refine tsum_congr fun ν => ?_
  change ⟪E.component ν (E.blockDiagonal A hA a),E.component ν b⟫_ℂ=
    ⟪E.component ν a,E.component ν (E.blockDiagonal A hA b)⟫_ℂ
  rw [component_blockDiagonal,component_blockDiagonal]
  exact (h ν).isSymmetric _ _

def transform : Fock H →L[ℂ] Fock H := E.blockDiagonal E.transformBlock E.norm_transformBlock_le

def root : Fock H →L[ℂ] Fock H :=
  E.blockDiagonal E.rootBlock fun ν => (E.norm_rootBlock_le ν).trans (E.scale_le_one ν)

theorem component_transform (ν : Multiset ι) (a : Fock H) :
    E.component ν (E.transform a)=(E.scale ν : ℂ) • E.blockOperator ν (E.component ν a) :=
  E.component_blockDiagonal _ _ ν a

theorem component_root (ν : Multiset ι) (a : Fock H) :
    E.component ν (E.root a)=(E.scale ν : ℂ) • E.component ν a :=
  E.component_blockDiagonal _ _ ν a

theorem parity_basisVector (p : Mode ι) :
    parity H (E.basisVector p)=(-1:ℂ)^p.fermions • E.basisVector p := parity_monomial _ _

theorem parity_mem (ν : Multiset ι) (x : E.block ν) : parity H x ∈ E.block ν := by
  have h : E.block ν ≤ (E.block ν).comap (parity H).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,hp,rfl⟩
    change parity H (E.basisVector p) ∈ E.block ν
    rw [parity_basisVector,← hp]
    exact Submodule.smul_mem _ _ (E.basisVector_mem p)
  exact h x.property

def parityBlock (ν : Multiset ι) : E.block ν →L[ℂ] E.block ν :=
  ((parity H).comp (E.block ν).subtypeL).codRestrict (E.block ν) (E.parity_mem ν)

theorem norm_parityBlock_le (ν : Multiset ι) : ‖E.parityBlock ν‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact le_of_eq ((parityIsometry H).norm_map (x:Fock H))

theorem component_parity (ν : Multiset ι) (a : Fock H) :
    E.component ν (parity H a)=E.parityBlock ν (E.component ν a) := by
  have h : parity H=E.blockDiagonal E.parityBlock E.norm_parityBlock_le := by
    refine ContinuousLinearMap.ext_on E.dense_basisVector ?_
    rintro _ ⟨p,rfl⟩
    exact (E.blockDiagonal_block E.parityBlock E.norm_parityBlock_le (count p)
      ⟨E.basisVector p,E.basisVector_mem p⟩).symm
  rw [h,component_blockDiagonal]

theorem parity_blockOperator (ν : Multiset ι) (x : E.block ν) :
    E.parityBlock ν (E.blockOperator ν x)=-E.blockOperator ν (E.parityBlock ν x) := by
  have h : E.parityBlock ν*E.blockOperator ν=-(E.blockOperator ν*E.parityBlock ν) := by
    refine ContinuousLinearMap.coe_injective (LinearMap.ext_on
      (s:=(E.block ν).subtype ⁻¹' (E.basisVector '' {p | count p=ν}))
      (Submodule.span_span_coe_preimage ..) ?_)
    rintro ⟨_,hx⟩ ⟨p,hp,rfl⟩
    change count p=ν at hp
    subst ν
    apply Subtype.ext
    have h₁ : E.parityBlock (count p) ⟨E.basisVector p,hx⟩=
        (-1:ℂ)^p.fermions • ⟨E.basisVector p,hx⟩ := Subtype.ext (E.parity_basisVector p)
    change parity H (E.blockOperator (count p) ⟨E.basisVector p,hx⟩)=
      -(E.blockOperator (count p) (E.parityBlock (count p) ⟨E.basisVector p,hx⟩) : Fock H)
    rw [h₁,map_smul,Submodule.coe_smul,E.blockOperator_basisVector p]
    have hl (j : Fin p.bosons) : parity H (E.basisVector (lowMode p j))=
        -((-1:ℂ)^p.fermions • E.basisVector (lowMode p j)) := by
      rw [parity_basisVector]
      change (-1:ℂ)^(p.fermions+1) • _=_
      rw [pow_succ,mul_neg_one,neg_smul]
    have hr (j : Fin p.fermions) : parity H (E.basisVector (raiseMode p j))=
        -((-1:ℂ)^p.fermions • E.basisVector (raiseMode p j)) := by
      have hj : p.fermions-1+1=p.fermions := by
        have := j.isLt
        omega
      have hs : (-1:ℂ)^(p.fermions-1)=-(-1:ℂ)^p.fermions := by
        conv_rhs => rw [← hj,pow_succ,mul_neg_one,neg_neg]
      rw [parity_basisVector]
      change (-1:ℂ)^(p.fermions-1) • _=_
      rw [hs,neg_smul]
    simp only [action,map_smul,map_add,map_sum,hl,hr,smul_neg,Finset.sum_neg_distrib,← neg_add,
      smul_add,Finset.smul_sum,smul_comm ((-1:ℂ)^p.fermions)]
  exact congrArg (fun T : E.block ν →L[ℂ] E.block ν => T x) h

theorem root_injective : Function.Injective E.root := by
  refine (injective_iff_map_eq_zero E.root).mpr fun a ha => E.ext_component fun ν => ?_
  have h := congrArg (E.component ν) ha
  rw [component_root,map_zero] at h
  rw [map_zero]
  exact (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr (E.scale_pos ν).ne')

def oddTransform : OddTransform (Fock H) where
  transform := E.transform
  root := E.root
  grade := parity H
  transform_selfAdjoint := E.blockDiagonal_selfAdjoint _ _ fun ν =>
    IsSelfAdjoint.smul (show IsSelfAdjoint (E.scale ν : ℂ) from Complex.conj_ofReal _)
      (E.blockOperator_selfAdjoint ν)
  root_selfAdjoint := E.blockDiagonal_selfAdjoint _ _ fun ν =>
    IsSelfAdjoint.smul (show IsSelfAdjoint (E.scale ν : ℂ) from Complex.conj_ofReal _)
      (IsSelfAdjoint.one (E.block ν →L[ℂ] E.block ν))
  grade_selfAdjoint := parity_selfAdjoint
  commute := by
    refine ContinuousLinearMap.ext fun a => E.ext_component fun ν => ?_
    change E.component ν (E.transform (E.root a))=E.component ν (E.root (E.transform a))
    rw [component_transform,component_root,component_root,component_transform,map_smul]
  square_identity := by
    refine ContinuousLinearMap.ext fun a => E.ext_component fun ν => ?_
    change E.component ν (E.transform (E.transform a)+E.root (E.root a))=E.component ν a
    rw [map_add,component_transform,component_transform,component_root,component_root,map_smul,
      show E.blockOperator ν (E.blockOperator ν (E.component ν a))=
        (E.energy ν : ℂ) • E.component ν a from
        congrArg (fun T : E.block ν →L[ℂ] E.block ν => T (E.component ν a))
          (E.blockOperator_square ν),
      smul_smul,smul_smul,smul_smul,← add_smul]
    have h : (E.scale ν : ℂ)*(E.scale ν : ℂ)*(E.energy ν : ℂ)+
        (E.scale ν : ℂ)*(E.scale ν : ℂ)=1 := by
      have h := congrArg (fun r : ℝ => (r:ℂ)) (E.scale_sq ν)
      push_cast at h
      linear_combination h
    rw [h,one_smul]
  root_injective := E.root_injective
  grade_square := parity_square
  grade_root := by
    refine ContinuousLinearMap.ext fun a => E.ext_component fun ν => ?_
    change E.component ν (parity H (E.root a))=E.component ν (E.root (parity H a))
    rw [component_parity,component_root,component_root,component_parity,map_smul]
  grade_transform := by
    refine ContinuousLinearMap.ext fun a => E.ext_component fun ν => ?_
    change E.component ν (parity H (E.transform a))=E.component ν (-(E.transform (parity H a)))
    rw [component_parity,component_transform,map_neg,component_transform,component_parity,map_smul,
      parity_blockOperator,smul_neg]

theorem component_action (c : Mode D →₀ ℂ) (ν : Multiset ι) :
    E.component ν (actMap D h c)=E.blockOperator ν (E.component ν (coreMap D c)) := by
  refine ext_inner_left ℂ fun x => ?_
  obtain ⟨d,hd⟩ := E.block_le_range ν x.property
  rw [E.inner_component,← E.inner_blockOperator,E.inner_component,
    E.blockOperator_eq_of_core ν x d hd,← hd,inner_actMap D h E.symmetric]

theorem hasSum_norm_action (c : Mode D →₀ ℂ) :
    HasSum (fun ν => E.energy ν*‖E.component ν (coreMap D c)‖^2) (‖actMap D h c‖^2) := by
  refine (E.hasSum_norm_component (actMap D h c)).congr_fun fun ν => ?_
  rw [component_action,norm_blockOperator_apply]

theorem exists_graph (c : Mode D →₀ ℂ) :
    ∃ u,E.root u=coreMap D c ∧ E.transform u=actMap D h c := by
  let w (ν : Multiset ι) : E.block ν :=
    ((E.scale ν)⁻¹ : ℂ) • E.component ν (coreMap D c)
  have hw (ν : Multiset ι) : ‖w ν‖^2=‖E.component ν (coreMap D c)‖^2+
      E.energy ν*‖E.component ν (coreMap D c)‖^2 := by
    have h : (E.scale ν)⁻¹^2=1+E.energy ν := by
      rw [inv_pow]
      exact inv_eq_of_mul_eq_one_right (E.scale_sq ν)
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (E.scale_nonneg ν),mul_pow,h]
    ring
  have hm : Memℓp w 2 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,hw]
    exact ((E.hasSum_norm_component _).summable).add (E.hasSum_norm_action c).summable
  let u := E.coefficients.symm ⟨w,hm⟩
  have hu (ν : Multiset ι) : E.component ν u=w ν := by
    rw [component_apply]
    change E.coefficients (E.coefficients.symm ⟨w,hm⟩) ν=_
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hs (ν : Multiset ι) : (E.scale ν : ℂ)*((E.scale ν)⁻¹ : ℂ)=1 :=
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (E.scale_pos ν).ne')
  refine ⟨u,E.ext_component fun ν => ?_,E.ext_component fun ν => ?_⟩
  · rw [component_root,hu,smul_smul,hs,one_smul]
  · rw [component_transform,hu,component_action,map_smul,smul_smul,hs,one_smul]

theorem dense_coreDomain : Dense {u : Fock H | E.root u ∈ LinearMap.range (coreMap D)} := by
  have h : Submodule.span ℂ (range E.basisVector) ≤
      (LinearMap.range (coreMap D)).comap E.root.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    have he := E.blockDiagonal_block E.rootBlock
      (fun ν => (E.norm_rootBlock_le ν).trans (E.scale_le_one ν)) (count p)
      ⟨E.basisVector p,E.basisVector_mem p⟩
    change E.root (E.basisVector p) ∈ LinearMap.range (coreMap D)
    rw [show E.root (E.basisVector p)=(E.scale (count p) : ℂ) • E.basisVector p from he]
    exact Submodule.smul_mem _ _ (E.basisVector_mem_range p)
  exact E.dense_basisVector.mono h

theorem compact_root (hw : ∀ i,E.weight i ≠ 0) (hc : ∀ R : ℝ,{i | E.weight i^2 ≤ R}.Finite) :
    IsCompactOperator E.root := by
  classical
  have hfin (R : ℝ) : {ν : Multiset ι | E.energy ν ≤ R}.Finite := by
    let S := (hc 1).toFinset
    obtain ⟨δ,hδ,hδ1,hmin⟩ : ∃ δ : ℝ,0<δ ∧ δ ≤ 1 ∧ ∀ i,δ ≤ E.weight i^2 := by
      have hS : ∀ T : Finset ι,∃ δ : ℝ,0<δ ∧ δ ≤ 1 ∧ ∀ i ∈ T,δ ≤ E.weight i^2 := by
        intro T
        induction T using Finset.induction with
        | empty => exact ⟨1,one_pos,le_rfl,fun i hi => absurd hi (Finset.notMem_empty i)⟩
        | insert j T _ ih =>
          obtain ⟨δ,hδ,hδ1,hm⟩ := ih
          have hj : 0<E.weight j^2 := by
            have := hw j
            positivity
          refine ⟨min δ (E.weight j^2),lt_min hδ hj,(min_le_left _ _).trans hδ1,fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact min_le_right _ _
          · exact (min_le_left _ _).trans (hm i hi)
      obtain ⟨δ,hδ,hδ1,hm⟩ := hS S
      refine ⟨δ,hδ,hδ1,fun i => ?_⟩
      by_cases hi : E.weight i^2 ≤ 1
      · exact hm i ((hc 1).mem_toFinset.mpr hi)
      · exact hδ1.trans (le_of_lt (not_le.mp hi))
    let T := (hc (R/2)).toFinset
    obtain ⟨n,hn⟩ := exists_nat_ge (R/(2*δ))
    refine (((n • T.val).powerset.toFinset).finite_toSet).subset fun ν hν => ?_
    change E.energy ν ≤ R at hν
    have hle (i : ι) (hi : i ∈ ν) : E.weight i^2 ≤ (ν.map fun i => E.weight i^2).sum := by
      refine Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem _ hi)
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
      exact sq_nonneg _
    have hsum : (ν.map fun i => E.weight i^2).sum ≤ R/2 := by
      unfold energy at hν
      linarith
    have hcard : (Multiset.card ν : ℝ)*δ ≤ R/2 := by
      refine le_trans ?_ hsum
      have h := Multiset.card_nsmul_le_sum (s:=ν.map fun i => E.weight i^2) (a:=δ) fun x hx => by
        obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hx
        exact hmin j
      simpa only [Multiset.card_map,nsmul_eq_mul] using h
    have hcn : Multiset.card ν ≤ n := by
      have h : (Multiset.card ν : ℝ) ≤ R/(2*δ) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact_mod_cast h.trans hn
    rw [Finset.mem_coe,Multiset.mem_toFinset,Multiset.mem_powerset,Multiset.le_iff_count]
    intro i
    by_cases hi : i ∈ ν
    · have hiT : i ∈ T := (hc (R/2)).mem_toFinset.mpr ((hle i hi).trans hsum)
      rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem T.nodup hiT,mul_one]
      exact (Multiset.count_le_card i ν).trans hcn
    · rw [Multiset.count_eq_zero_of_notMem hi]
      exact zero_le
  have htop : Tendsto E.energy cofinite atTop := by
    refine tendsto_atTop.mpr fun R => Filter.eventually_cofinite.mpr ?_
    exact (hfin R).subset fun ν hν => (not_le.mp hν).le
  have hs : Tendsto E.scale cofinite (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 htop))
  have h := HilbertSum.fromBlocks_compact E.rootBlock 1 zero_le_one
    (fun ν => (E.norm_rootBlock_le ν).trans (E.scale_le_one ν))
    (squeeze_zero (fun _ => norm_nonneg _) E.norm_rootBlock_le hs)
  exact (h.comp_clm E.coefficients.toLinearIsometry.toContinuousLinearMap).clm_comp
    E.coefficients.symm.toLinearIsometry.toContinuousLinearMap

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
