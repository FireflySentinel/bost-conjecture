module

public import Bost.Amenable.HigsonKasparovSchrodingerDirac
public import Bost.Amenable.HermiteBasis
public import Bost.Amenable.HS
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace

variable {m : ℕ}

abbrev Index (m : ℕ) := (Fin m → ℕ) × Finset (Fin m)

def targetVector (p : Index m) : HS m m := WithLp.toLp 2 (Pi.single p.2 (hermDLp p.1))

theorem targetVector_apply (p : Index m) (K : Finset (Fin m)) :
    targetVector p K=if K=p.2 then hermDLp p.1 else 0 := by
  change Pi.single (M:=fun _ => Bost.Amenable.L2 m) p.2 (hermDLp p.1) K=_
  by_cases h : K=p.2
  · subst h
    rw [Pi.single_eq_same,ite_eq_left rfl]
  · rw [Pi.single_eq_of_ne h,ite_eq_right h]

theorem inner_targetVector (p : Index m) (x : HS m m) :
    ⟪targetVector p,x⟫_ℂ=⟪hermDLp p.1,x p.2⟫_ℂ := by
  rw [PiLp.inner_apply,Finset.sum_eq_single p.2]
  · rw [targetVector_apply,ite_eq_left rfl]
  · intro K _ hK
    rw [targetVector_apply,ite_eq_right hK,inner_zero_left]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem orthonormal_targetVector : Orthonormal ℂ (targetVector (m:=m)) := by
  have hb : Orthonormal ℂ (hermDLp (d:=m)) := by
    rw [← coe_hermBasis]
    exact (hermBasis m).orthonormal
  refine orthonormal_iff_ite.mpr fun p q => ?_
  rw [inner_targetVector,targetVector_apply]
  by_cases h : p.2=q.2
  · rw [ite_eq_left h,orthonormal_iff_ite.mp hb]
    by_cases h' : p.1=q.1
    · rw [ite_eq_left h',ite_eq_left (Prod.ext h' h)]
    · rw [ite_eq_right h',ite_eq_right fun e => h' (congrArg Prod.fst e)]
  · rw [ite_eq_right h,inner_zero_right,ite_eq_right fun e => h (congrArg Prod.snd e)]

def targetBasis (m : ℕ) : HilbertBasis (Index m) ℂ (HS m m) :=
  HilbertBasis.mkOfOrthogonalEqBot (v:=targetVector) orthonormal_targetVector (by
    refine (Submodule.eq_bot_iff _).mpr fun x hx => ?_
    refine PiLp.ext fun K => ?_
    have h : (hermBasis m).repr (x K)=0 := by
      ext n
      rw [HilbertBasis.repr_apply_apply,coe_hermBasis]
      change ⟪hermDLp n,x K⟫_ℂ=0
      have h₁ : ⟪targetVector (n,K),x⟫_ℂ=0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self (n,K))) hx
      rwa [inner_targetVector] at h₁
    exact (map_eq_zero_iff (hermBasis m).repr (hermBasis m).repr.injective).mp h)

def modes (n : Fin m → ℕ) : Fin (∑ i,n i) → Fin m := fun j => (finSigmaFinEquiv.symm j).1

theorem occupation_modes (n : Fin m → ℕ) : occupation (modes n)=n := by
  funext a
  unfold occupation modes
  rw [Equiv.sum_comp finSigmaFinEquiv.symm fun σ : (i : Fin m) × Fin (n i) =>
    if σ.1=a then 1 else 0,Fintype.sum_sigma,Finset.sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem occupation_eq_card {k : ℕ} (f : Fin k → Fin m) (a : Fin m) :
    occupation f a=Fintype.card {j // f j=a} := by
  rw [Fintype.card_subtype,Finset.card_filter]
  rfl

theorem exists_sort {k : ℕ} (f : Fin k → Fin m) :
    ∃ τ : Fin k ≃ Fin (∑ i,occupation f i),∀ j,modes (occupation f) (τ j)=f j := by
  let e (a : Fin m) : {j // f j=a} ≃ Fin (occupation f a) :=
    Fintype.equivFinOfCardEq (occupation_eq_card f a).symm
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans finSigmaFinEquiv),fun j => ?_⟩
  change (finSigmaFinEquiv.symm (finSigmaFinEquiv (Equiv.sigmaCongrRight e
    ((Equiv.sigmaFiberEquiv f).symm j)))).1=f j
  rw [Equiv.symm_apply_apply]
  rfl

def weightFactorial (n : Fin m → ℕ) : ℝ := Real.sqrt (∏ a,(n a).factorial : ℕ)

theorem weightFactorial_ne_zero (n : Fin m → ℕ) : weightFactorial n ≠ 0 := by
  refine Real.sqrt_ne_zero'.mpr ?_
  exact_mod_cast Finset.prod_pos fun a _ => (n a).factorial_pos

def fockVector (p : Index m) : Fock (RealVec m) :=
  (((weightFactorial p.1)⁻¹ : ℝ) : ℂ) •
    monomial (unit ∘ modes p.1) (unit ∘ p.2.orderEmbOfFin rfl)

theorem inner_unit_unit (a b : Fin m) : ⟪unit a,unit b⟫_ℝ=if a=b then 1 else 0 := by
  rw [inner_unit]
  change (Pi.single (M:=fun _ => ℝ) b 1) a=_
  rw [Pi.single_apply]

theorem pairing_unit {k : ℕ} (f g : Fin k → Fin m) (i j : Fin k) :
    pairing (unit ∘ f) (unit ∘ g) i j=if f i=g j then 1 else 0 :=
  inner_unit_unit _ _

theorem fermionForm_unit {k : ℕ} {K L : Finset (Fin m)} (hK : K.card=k) (hL : L.card=k) :
    fermionForm (unit ∘ K.orderEmbOfFin hK) (unit ∘ L.orderEmbOfFin hL)=
      if K=L then 1 else 0 := by
  by_cases h : K=L
  · subst h
    have he : pairing (unit ∘ K.orderEmbOfFin hK) (unit ∘ K.orderEmbOfFin hL)=1 := by
      apply Matrix.ext
      intro i j
      rw [pairing_unit,Matrix.one_apply]
      exact ite_cond_congr (propext (K.orderEmbOfFin hK).injective.eq_iff)
    rw [ite_eq_left rfl,fermionForm,he,Matrix.det_one]
  · rw [ite_eq_right h,fermionForm]
    have hs : ¬K ⊆ L := fun hs => h (Finset.eq_of_subset_of_card_le hs (by rw [hK,hL]))
    obtain ⟨a,ha,haL⟩ := Finset.not_subset.mp hs
    obtain ⟨i,hi⟩ : ∃ i,K.orderEmbOfFin hK i=a := by
      have : a ∈ Set.range (K.orderEmbOfFin hK) := by
        rw [Finset.range_orderEmbOfFin]
        exact ha
      exact this
    refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
    rw [pairing_unit,ite_eq_right]
    intro e
    exact haL (by
      rw [← hi,e]
      exact Finset.orderEmbOfFin_mem _ _ _)

theorem bosonForm_unit_self {k : ℕ} (f : Fin k → Fin m) :
    bosonForm (unit ∘ f) (unit ∘ f)=((∏ a,(occupation f a).factorial : ℕ) : ℝ) := by
  classical
  have h (σ : Equiv.Perm (Fin k)) : ∏ i,pairing (unit ∘ f) (unit ∘ f) (σ i) i=
      if f ∘ σ=f then 1 else 0 := by
    simp only [pairing_unit]
    by_cases hσ : f ∘ σ=f
    · rw [ite_eq_left hσ]
      exact Finset.prod_eq_one fun i _ => ite_eq_left (congrFun hσ i)
    · rw [ite_eq_right hσ]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hσ
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [bosonForm,Matrix.permanent]
  simp only [h]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  rw [← Fintype.card_subtype,DomMulAct.stabilizer_card f]
  exact Finset.prod_congr rfl fun a _ => by rw [occupation_eq_card]

theorem bosonForm_unit_ne {k : ℕ} {f g : Fin k → Fin m} (h : occupation f ≠ occupation g) :
    bosonForm (unit ∘ f) (unit ∘ g)=0 := by
  rw [bosonForm,Matrix.permanent]
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra hn
  refine h ?_
  have hf (i : Fin k) : f (σ i)=g i := by
    have := Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)
    rw [pairing_unit] at this
    exact of_not_not fun hne => this (ite_eq_right hne)
  funext a
  unfold occupation
  rw [← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun i _ => by rw [hf]

theorem orthonormal_fockVector : Orthonormal ℂ (fockVector (m:=m)) := by
  classical
  refine orthonormal_iff_ite.mpr fun p q => ?_
  obtain ⟨n,K⟩ := p
  obtain ⟨n',L⟩ := q
  rw [fockVector,fockVector,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
  by_cases hs : (∑ i,n' i)=∑ i,n i ∧ L.card=K.card
  swap
  · rw [inner_monomial_ne _ _ _ _ hs,mul_zero,mul_zero,ite_eq_right]
    intro e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact hs ⟨rfl,rfl⟩
  by_cases hn : n=n'
  swap
  · have hz : ⟪monomial (unit ∘ modes n) (unit ∘ K.orderEmbOfFin rfl),
        monomial (unit ∘ modes n') (unit ∘ L.orderEmbOfFin rfl)⟫_ℂ=0 := by
      have key : ∀ (N : ℕ) (h : (∑ i,n' i)=N) (f : Fin N → Fin m),occupation f=n →
          ∀ g g' : Fin K.card → Fin m,
          ⟪monomial (unit ∘ f) (unit ∘ g),
            monomial (unit ∘ (modes n' ∘ Fin.cast h.symm)) (unit ∘ g')⟫_ℂ=0 := by
        intro N h f hf g g'
        subst h
        rw [inner_monomial,bosonForm_unit_ne,zero_mul,Complex.ofReal_zero]
        rw [hf]
        exact fun e => hn (e.trans (occupation_modes n'))
      have h := key _ hs.1 (modes n) (occupation_modes n) (K.orderEmbOfFin rfl)
        (L.orderEmbOfFin hs.2)
      have he : ∀ (M : ℕ) (hM : L.card=M),
          monomial (unit ∘ modes n') (unit ∘ L.orderEmbOfFin rfl)=
            monomial (unit ∘ modes n') (unit ∘ L.orderEmbOfFin hM) := by
        intro M hM
        subst hM
        rfl
      have hb : ∀ (N : ℕ) (hN : (∑ i,n' i)=N) (w : Fin K.card → Fin m),
          monomial (unit ∘ modes n') (unit ∘ w)=
            monomial (unit ∘ (modes n' ∘ Fin.cast hN.symm)) (unit ∘ w) := by
        intro N hN w
        subst hN
        rfl
      rw [he _ hs.2,hb _ hs.1]
      exact h
    rw [hz,mul_zero,mul_zero,ite_eq_right fun e => hn (congrArg Prod.fst e)]
  subst hn
  have key : ∀ (M : ℕ) (hL : L.card=M) (hK : K.card=M),
      ⟪monomial (unit ∘ modes n) (unit ∘ K.orderEmbOfFin hK),
        monomial (unit ∘ modes n) (unit ∘ L.orderEmbOfFin hL)⟫_ℂ=
      (((weightFactorial n)^2 : ℝ) : ℂ)*if K=L then 1 else 0 := by
    intro M hL hK
    rw [inner_monomial,bosonForm_unit_self,occupation_modes,fermionForm_unit,
      weightFactorial,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_mul]
    split_ifs <;> simp
  have hL : ∀ (M : ℕ) (hM : L.card=M),
      monomial (unit ∘ modes n) (unit ∘ L.orderEmbOfFin rfl)=
        monomial (unit ∘ modes n) (unit ∘ L.orderEmbOfFin hM) := by
    intro M hM
    subst hM
    rfl
  rw [hL _ hs.2,key _ hs.2 rfl]
  have hw : (weightFactorial n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (weightFactorial_ne_zero n)
  by_cases h : K=L
  · dsimp only
    rw [ite_eq_left h,ite_eq_left (show (n,K)=(n,L) by rw [h]),Complex.ofReal_inv,Complex.ofReal_pow]
    field_simp
  · dsimp only
    rw [ite_eq_right h,ite_eq_right fun e => h (congrArg Prod.snd e),mul_zero,mul_zero,mul_zero]

theorem exists_sorted_monomial {k l : ℕ} (f : Fin k → Fin m) (g : Fin l → Fin m)
    (hg : Function.Injective g) :
    ∃ σ : Equiv.Perm (Fin l),
      monomial (unit ∘ f) (unit ∘ g)=(((Equiv.Perm.sign σ : ℤ) : ℂ)*
          (weightFactorial (occupation f) : ℂ)) •
            fockVector (occupation f,Finset.univ.image g) ∧
      fermionVector (unit ∘ g)=((Equiv.Perm.sign σ : ℤ) : ℂ) • eK (Finset.univ.image g) := by
  classical
  have hc : (Finset.univ.image g).card=l := by
    rw [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_fin]
  let G := (Finset.univ.image g).orderEmbOfFin hc
  have hm (j : Fin l) : g j ∈ Set.range G := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem g (Finset.mem_univ j)
  choose σ₀ hσ₀ using hm
  have hi : Function.Injective σ₀ := fun a b h => hg (by rw [← hσ₀ a,← hσ₀ b,h])
  let σ := Equiv.ofBijective σ₀ (Finite.injective_iff_bijective.mp hi)
  have hgσ : unit ∘ g=(unit ∘ G) ∘ σ := by
    funext j
    exact congrArg unit (hσ₀ j).symm
  refine ⟨σ,?_,?_⟩
  swap
  · rw [hgσ]
    have h := (fermionAlternating m l).map_perm (unit ∘ G) σ
    change fermionVector ((unit ∘ G) ∘ σ)=Equiv.Perm.sign σ • fermionVector (unit ∘ G) at h
    rw [h,Units.smul_def,← Int.cast_smul_eq_zsmul ℂ,fermionVector_strictMono G G.strictMono,
      Finset.image_orderEmbOfFin_univ]
  obtain ⟨τ,hτ⟩ := exists_sort f
  have hk : k=∑ i,occupation f i := by simpa only [Fintype.card_fin] using Fintype.card_congr τ
  have hf : unit ∘ f=(unit ∘ (modes (occupation f) ∘ Fin.cast hk)) ∘
      (τ.trans (finCongr hk.symm)) := by
    funext j
    exact congrArg unit (by
      change f j=modes (occupation f) (Fin.cast hk (Fin.cast hk.symm (τ j)))
      rw [Fin.cast_cast,Fin.cast_eq_self,hτ])
  have hcast : ∀ (N : ℕ) (hN : N=∑ i,occupation f i) (v : Fin l → RealVec m),
      monomial (unit ∘ (modes (occupation f) ∘ Fin.cast hN)) v=
        monomial (unit ∘ modes (occupation f)) v := by
    intro N hN v
    subst hN
    rfl
  have hG : ∀ (M : ℕ) (hM : (Finset.univ.image g).card=M) (hM' : M=(Finset.univ.image g).card),
      HEq (unit ∘ (Finset.univ.image g).orderEmbOfFin hM)
        (unit ∘ (Finset.univ.image g).orderEmbOfFin rfl) := by
    intro M hM _
    subst hM
    rfl
  have hfv : monomial (unit ∘ modes (occupation f)) (unit ∘ G)=
      (weightFactorial (occupation f) : ℂ) • fockVector (occupation f,Finset.univ.image g) := by
    have h : ∀ (M : ℕ) (hM : (Finset.univ.image g).card=M),
        monomial (unit ∘ modes (occupation f)) (unit ∘ (Finset.univ.image g).orderEmbOfFin hM)=
        monomial (unit ∘ modes (occupation f))
          (unit ∘ (Finset.univ.image g).orderEmbOfFin rfl) := by
      intro M hM
      subst hM
      rfl
    rw [fockVector,smul_smul,← Complex.ofReal_mul,
      mul_inv_cancel₀ (weightFactorial_ne_zero _),Complex.ofReal_one,one_smul]
    exact h l hc
  rw [hf,monomial_perm,hcast,hgσ,monomial_fermion_perm,hfv,smul_smul]

theorem dense_span_fockVector :
    Dense (Submodule.span ℂ (range (fockVector (m:=m))) : Set (Fock (RealVec m))) := by
  have hu : Dense (Submodule.span ℝ (range (unit (m:=m))) : Set (RealVec m)) := by
    have h : Submodule.span ℝ (range (unit (m:=m)))=⊤ := by
      refine eq_top_iff.mpr fun w _ => ?_
      rw [← sum_unit w]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
    rw [h]
    exact dense_univ
  refine (dense_span_monomial_of hu).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,l,u,v,hu,hv,rfl⟩
  choose f hf using hu
  choose g hg using hv
  obtain rfl : u=unit ∘ f := funext fun i => (hf i).symm
  obtain rfl : v=unit ∘ g := funext fun i => (hg i).symm
  by_cases hi : Function.Injective g
  · obtain ⟨σ,h,_⟩ := exists_sorted_monomial f g hi
    rw [SetLike.mem_coe,h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hi
    have h : monomial (unit ∘ f) (unit ∘ g)=0 :=
      (fermionMap (unit ∘ f) l).map_eq_zero_of_eq _ (congrArg unit hab) hne
    rw [SetLike.mem_coe,h]
    exact Submodule.zero_mem _

def fockBasis (m : ℕ) : HilbertBasis (Index m) ℂ (Fock (RealVec m)) :=
  HilbertBasis.mk orthonormal_fockVector
    (Submodule.dense_iff_topologicalClosure_eq_top.mp dense_span_fockVector).ge

def schrodinger (m : ℕ) : Fock (RealVec m) ≃ₗᵢ[ℂ] HS m m :=
  (fockBasis m).repr.trans (targetBasis m).repr.symm

theorem schrodinger_fockVector (p : Index m) : schrodinger m (fockVector p)=targetVector p := by
  classical
  have h₁ : (fockBasis m).repr (fockVector p)=lp.single 2 p 1 := by
    have h := (fockBasis m).repr_self p
    rwa [show fockBasis m p=fockVector p from congrFun (HilbertBasis.coe_mk _ _) p] at h
  change (targetBasis m).repr.symm ((fockBasis m).repr (fockVector p))=_
  rw [h₁,HilbertBasis.repr_symm_single]
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

theorem schrodinger_basis_ae {k l : ℕ} (f : Fin k → Fin m) (g : Fin l → Fin m)
    (K : Finset (Fin m)) :
    ⇑((schrodinger m (monomial (unit ∘ f) (unit ∘ g))) K)=ᵐ[volume]
      fun x => (bosonFn (unit ∘ f) x : ℂ)*(fermionVector (unit ∘ g)) K := by
  by_cases hi : Function.Injective g
  swap
  · obtain ⟨a,b,hab,hne⟩ := Function.not_injective_iff.mp hi
    have h₁ : monomial (unit ∘ f) (unit ∘ g)=0 :=
      (fermionMap (unit ∘ f) l).map_eq_zero_of_eq _ (congrArg unit hab) hne
    have h₂ : fermionVector (unit ∘ g)=0 :=
      (fermionAlternating m l).map_eq_zero_of_eq _ (congrArg unit hab) hne
    rw [h₁,map_zero,h₂]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (RealVec m))] with x hx
    change ((0 : Bost.Amenable.L2 m) : RealVec m → ℂ) x=(bosonFn (unit ∘ f) x : ℂ)*0
    rw [mul_zero]
    exact hx
  obtain ⟨σ,h₁,h₂⟩ := exists_sorted_monomial f g hi
  let c : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  have h₃ : (schrodinger m (monomial (unit ∘ f) (unit ∘ g))) K=
      (c*(weightFactorial (occupation f) : ℂ)) •
        targetVector (occupation f,Finset.univ.image g) K := by
    rw [h₁,map_smul,schrodinger_fockVector]
    rfl
  have h₄ : (fermionVector (unit ∘ g)) K=c*if K=Finset.univ.image g then 1 else 0 := by
    rw [h₂]
    change c*(eK (Finset.univ.image g)) K=_
    rw [eK,PiLp.single_apply]
  rw [h₃,h₄,targetVector_apply,bosonFn_unit]
  split_ifs with h
  · filter_upwards [Lp.coeFn_smul (c*(weightFactorial (occupation f) : ℂ))
      (hermDLp (occupation f)),(memLp_hermD (occupation f)).coeFn_toLp] with x hx hy
    change (hermDLp (occupation f) : RealVec m → ℂ) x=(hermD (occupation f) x : ℂ) at hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul,mul_one]
    change _=(((weightFactorial (occupation f))*hermD (occupation f) x : ℝ) : ℂ)*c
    rw [Complex.ofReal_mul]
    ring
  · rw [smul_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (RealVec m))] with x hx
    rw [mul_zero,mul_zero]
    exact hx

theorem sum_smul_unit {k : ℕ} (u : Fin k → RealVec m) :
    u=fun j => ∑ a,u j a • unit a := funext fun j => (sum_unit (u j)).symm

theorem expand_multilinear {M : Type*} [AddCommGroup M] [Module ℝ M] {k : ℕ}
    (F : MultilinearMap ℝ (fun _ : Fin k => RealVec m) M) (u : Fin k → RealVec m) :
    F u=∑ f : Fin k → Fin m,(∏ j,u j (f j)) • F (unit ∘ f) := by
  conv_lhs => rw [sum_smul_unit u]
  rw [F.map_sum]
  exact Finset.sum_congr rfl fun f _ => F.map_smul_univ _ _

theorem schrodinger_monomial {k l : ℕ} (u : Fin k → RealVec m) (v : Fin l → RealVec m)
    (K : Finset (Fin m)) :
    ⇑((schrodinger m (monomial u v)) K)=ᵐ[volume]
      fun x => (bosonFn u x : ℂ)*(fermionVector v) K := by
  have hM : monomial u v=∑ f : Fin k → Fin m,∑ g : Fin l → Fin m,
      (((∏ j,u j (f j))*∏ j,v j (g j) : ℝ) : ℂ) • monomial (unit ∘ f) (unit ∘ g) := by
    have h₁ : monomial u v=∑ f : Fin k → Fin m,(∏ j,u j (f j)) • monomial (unit ∘ f) v :=
      expand_multilinear (bosonMap k v) u
    rw [h₁]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h₂ : monomial (unit ∘ f) v=
        ∑ g : Fin l → Fin m,(∏ j,v j (g j)) • monomial (unit ∘ f) (unit ∘ g) :=
      expand_multilinear (fermionMap (unit ∘ f) l).toMultilinearMap v
    rw [h₂,Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [smul_smul,← Complex.coe_smul]
  have hb (x : RealVec m) : bosonFn u x=∑ f : Fin k → Fin m,(∏ j,u j (f j))*bosonFn (unit ∘ f) x := by
    have h := congrFun (expand_multilinear (bosonMultilinear m k) u) x
    rw [Finset.sum_apply] at h
    exact h
  have hf : (fermionVector v) K=
      ∑ g : Fin l → Fin m,((∏ j,v j (g j) : ℝ) : ℂ)*(fermionVector (unit ∘ g)) K := by
    have h : fermionVector v=∑ g : Fin l → Fin m,(∏ j,v j (g j)) • fermionVector (unit ∘ g) :=
      expand_multilinear (fermionAlternating m l).toMultilinearMap v
    conv_lhs => rw [h]
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Complex.coe_smul]
    rfl
  have hs : (schrodinger m (monomial u v)) K=∑ f : Fin k → Fin m,∑ g : Fin l → Fin m,
      (((∏ j,u j (f j))*∏ j,v j (g j) : ℝ) : ℂ) •
        (schrodinger m (monomial (unit ∘ f) (unit ∘ g))) K := by
    rw [hM]
    simp only [map_sum,map_smul,WithLp.ofLp_sum,Finset.sum_apply]
    rfl
  have hae (f : Fin k → Fin m) : ⇑(∑ g : Fin l → Fin m,
      (((∏ j,u j (f j))*∏ j,v j (g j) : ℝ) : ℂ) •
        (schrodinger m (monomial (unit ∘ f) (unit ∘ g))) K : Bost.Amenable.L2 m)=ᵐ[volume]
      fun x => ∑ g : Fin l → Fin m,(((∏ j,u j (f j))*∏ j,v j (g j) : ℝ) : ℂ)*
        ((bosonFn (unit ∘ f) x : ℂ)*(fermionVector (unit ∘ g)) K) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine (eventuallyEq_sum fun g (_ : g ∈ Finset.univ) => ?_).trans
      (Eventually.of_forall fun x => Finset.sum_apply x _ _)
    filter_upwards [Lp.coeFn_smul (((∏ j,u j (f j))*∏ j,v j (g j) : ℝ) : ℂ)
      ((schrodinger m (monomial (unit ∘ f) (unit ∘ g))) K),
      schrodinger_basis_ae f g K] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  rw [hs]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h := eventuallyEq_sum (s:=Finset.univ) fun f (_ : f ∈ Finset.univ) => hae f
  refine h.trans (Eventually.of_forall fun x => ?_)
  rw [Finset.sum_apply]
  dsimp only
  rw [hb,hf,Complex.ofReal_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  push_cast
  ring

theorem schrodinger_dirac (h : RealVec m →ₗ[ℝ] RealVec m) (hs : ∀ a b,⟪h a,b⟫_ℝ=⟪a,h b⟫_ℝ)
    (p : Mode (⊤ : Submodule ℝ (RealVec m))) (K : Finset (Fin m)) :
    ⇑((schrodinger m (image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p)) K)=ᵐ[volume]
      fun x => (diracDiff h 1 (fun y => (bosonFn (fun j => (p.boson j : RealVec m)) y : ℂ) •
        fermionVector fun j => (p.fermion j : RealVec m)) x) K := by
  obtain ⟨k,l,u₀,v₀⟩ := p
  set u : Fin k → RealVec m := fun j => (u₀ j : RealVec m)
  set v : Fin l → RealVec m := fun j => (v₀ j : RealVec m)
  let a (j : Fin k) : Fock (RealVec m) := monomial (drop j u) (Fin.cons (h (u j)) v)
  let b (j : Fin l) : Fock (RealVec m) := monomial (Fin.cons (h (v j)) u) (drop j v)
  have hi : image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) ⟨k,l,u₀,v₀⟩=
      (Real.sqrt 2 : ℂ) • (∑ j,a j+∑ j : Fin l,(-1:ℂ)^(j:ℕ) • b j) := rfl
  have hs' : (schrodinger m (image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype)
      ⟨k,l,u₀,v₀⟩)) K=(Real.sqrt 2 : ℂ) • (∑ j,(schrodinger m (a j)) K+
        ∑ j : Fin l,(-1:ℂ)^(j:ℕ) • (schrodinger m (b j)) K) := by
    rw [hi]
    simp only [map_smul,map_add,map_sum,PiLp.smul_apply,PiLp.add_apply,WithLp.ofLp_sum,
      Finset.sum_apply]
  rw [hs']
  have ha : ⇑(∑ j,(schrodinger m (a j)) K : Bost.Amenable.L2 m)=ᵐ[volume]
      ∑ j,fun x => (bosonFn (drop j u) x : ℂ)*(fermionVector (Fin.cons (h (u j)) v)) K :=
    (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum fun j _ => schrodinger_monomial _ _ K).trans
      (Eventually.of_forall fun _ => rfl))
  have hb : ⇑(∑ j : Fin l,(-1:ℂ)^(j:ℕ) • (schrodinger m (b j)) K : Bost.Amenable.L2 m)=ᵐ[volume]
      ∑ j : Fin l,fun x => (-1:ℂ)^(j:ℕ)*((bosonFn (Fin.cons (h (v j)) u) x : ℂ)*
        (fermionVector (drop j v)) K) := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    refine (eventuallyEq_sum fun j (_ : j ∈ Finset.univ) => ?_).trans (Eventually.of_forall fun _ => rfl)
    filter_upwards [Lp.coeFn_smul ((-1:ℂ)^(j:ℕ)) ((schrodinger m (b j)) K),
      schrodinger_monomial (Fin.cons (h (v j)) u) (drop j v) K] with x hx hy
    rw [hx,Pi.smul_apply,hy,smul_eq_mul]
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2 : ℂ) (∑ j,(schrodinger m (a j)) K+
      ∑ j : Fin l,(-1:ℂ)^(j:ℕ) • (schrodinger m (b j)) K),
    Lp.coeFn_add (∑ j,(schrodinger m (a j)) K) (∑ j : Fin l,(-1:ℂ)^(j:ℕ) • (schrodinger m (b j)) K),
    ha,hb] with x h₁ h₂ h₃ h₄
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₄,diracDiff_monomial h hs,Finset.sum_apply,
    Finset.sum_apply]
  simp only [PiLp.smul_apply,PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,smul_eq_mul]

end Bost.Amenable.HigsonKasparov.Schrodinger
