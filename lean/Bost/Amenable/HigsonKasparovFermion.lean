module

public import Bost.Amenable.HigsonKasparovGaussianTensor
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public noncomputable section

open Set Filter Topology UniformSpace ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Matrix lp

namespace Bost.Amenable.HigsonKasparov

theorem factorial_mul_det_transpose_mul {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (A B : Matrix κ (Fin n) ℝ) :
    (n.factorial : ℝ)*(Aᵀ*B).det =
      ∑ f : Fin n → κ, (A.submatrix f id).det*(B.submatrix f id).det := by
  have h₁ : (Aᵀ*B).det=∑ f : Fin n → κ, (A.submatrix f id).det*∏ i, B (f i) i := by
    have hA (f : Fin n → κ) : (A.submatrix f id).det=
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ)*∏ i, A (f i) (σ i) := by
      rw [← Matrix.det_transpose,Matrix.det_apply']
      rfl
    simp_rw [hA,Finset.sum_mul]
    rw [Matrix.det_apply',Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have he : ∏ i, (Aᵀ*B) (σ i) i=∑ f : Fin n → κ, ∏ i, A (f i) (σ i)*B (f i) i := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply]
      rw [Finset.prod_univ_sum,Fintype.piFinset_univ]
    rw [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [Finset.prod_mul_distrib,mul_assoc]
  have h₂ (τ : Equiv.Perm (Fin n)) : (Aᵀ*B).det=
      ∑ f : Fin n → κ, (A.submatrix f id).det*((Equiv.Perm.sign τ : ℝ)*∏ i, B (f (τ i)) i) := by
    rw [h₁,← (Equiv.arrowCongr τ.symm (Equiv.refl κ)).sum_comp]
    refine Finset.sum_congr rfl fun f _ => ?_
    change (A.submatrix (f ∘ τ) id).det*∏ i, B (f (τ i)) i=_
    rw [show (A.submatrix (f ∘ τ) id)=(A.submatrix f id).submatrix τ id from rfl,
      Matrix.det_permute]
    ring
  have h₃ : ∑ _τ : Equiv.Perm (Fin n), (Aᵀ*B).det=(n.factorial : ℝ)*(Aᵀ*B).det := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← h₃]
  rw [Finset.sum_congr rfl fun τ _ => h₂ τ,Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum,Matrix.det_apply' (B.submatrix f id)]
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

abbrev Wedge (H : Type*) := Σ n : ℕ, Fin n → H

def wedgeGram (x y : Wedge H) : ℝ :=
  if h : x.1=y.1 then (Matrix.of fun i j : Fin x.1 => ⟪x.2 i,y.2 (Fin.cast h j)⟫_ℝ).det else 0

theorem wedgeGram_same {n : ℕ} (v w : Fin n → H) :
    wedgeGram ⟨n,v⟩ ⟨n,w⟩=(Matrix.of fun i j => ⟪v i,w j⟫_ℝ).det := dite_eq_left rfl

theorem wedgeGram_ne {x y : Wedge H} (h : x.1≠y.1) : wedgeGram x y=0 := dite_eq_right h

theorem wedgeGram_comm (x y : Wedge H) : wedgeGram x y=wedgeGram y x := by
  obtain ⟨n,v⟩ := x
  obtain ⟨m,w⟩ := y
  by_cases h : n=m
  · subst m
    rw [wedgeGram_same,wedgeGram_same,← Matrix.det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j => real_inner_comm _ _)
  · rw [wedgeGram_ne h,wedgeGram_ne (Ne.symm h)]

def wedgeKernel : Matrix (Wedge H) (Wedge H) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => (wedgeGram x y : ℂ) • (1 : ℂ →L[ℂ] ℂ)

theorem wedgeKernel_isHermitian : (wedgeKernel (H:=H)).IsHermitian := by
  apply Matrix.ext
  intro x y
  change star ((wedgeGram y x : ℂ) • (1 : ℂ →L[ℂ] ℂ))=(wedgeGram x y : ℂ) • (1 : ℂ →L[ℂ] ℂ)
  rw [star_smul,star_one,wedgeGram_comm]
  have h : star (wedgeGram x y : ℂ)=(wedgeGram x y : ℂ) := Complex.conj_ofReal _
  rw [h]

theorem exists_wedgeFeature (s : Finset (Wedge H)) :
    ∃ (d : ℕ) (u : Wedge H → lp (fun n : ℕ => EuclideanSpace ℂ (Fin n → Fin d)) 2),
      ∀ x ∈ s, ∀ y ∈ s, ⟪u x,u y⟫_ℂ=(wedgeGram x y : ℂ) := by
  classical
  let S : Set H := ⋃ x ∈ s, range x.2
  have hS : S.Finite := s.finite_toSet.biUnion fun x _ => finite_range x.2
  let V := Submodule.span ℝ S
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  let d := Module.finrank ℝ V
  let e := stdOrthonormalBasis ℝ V
  have hmem (x : Wedge H) (hx : x ∈ s) (i : Fin x.1) : x.2 i ∈ V :=
    Submodule.subset_span (mem_biUnion (x:=x) hx (mem_range_self i))
  let M (x : Wedge H) : Matrix (Fin d) (Fin x.1) ℝ := Matrix.of fun k i => ⟪(e k : H),x.2 i⟫_ℝ
  let w (x : Wedge H) : EuclideanSpace ℂ (Fin x.1 → Fin d) :=
    WithLp.toLp 2 fun f => ((((M x).submatrix f id).det/Real.sqrt x.1.factorial : ℝ) : ℂ)
  refine ⟨d,fun x => lp.single 2 x.1 (w x),fun x hx y hy => ?_⟩
  rw [lp.inner_single_left]
  obtain ⟨n,v⟩ := x
  obtain ⟨m,z⟩ := y
  by_cases h : n=m
  swap
  · rw [wedgeGram_ne h,lp.single_apply_ne _ _ _ h,inner_zero_right,Complex.ofReal_zero]
  subst m
  rw [lp.single_apply_self,wedgeGram_same]
  have hg : (Matrix.of fun i j => ⟪v i,z j⟫_ℝ)=(M ⟨n,v⟩)ᵀ*M ⟨n,z⟩ := by
    refine Matrix.ext fun i j => ?_
    have h := e.sum_inner_mul_inner ⟨v i,hmem _ hx i⟩ ⟨z j,hmem _ hy j⟩
    change ⟪v i,z j⟫_ℝ=∑ k, ⟪(e k : H),v i⟫_ℝ*⟪(e k : H),z j⟫_ℝ
    change ∑ k, ⟪v i,(e k : H)⟫_ℝ*⟪(e k : H),z j⟫_ℝ=⟪v i,z j⟫_ℝ at h
    rw [← h]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  have hfac : (0:ℝ)<n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hr : (Matrix.of fun i j => ⟪v i,z j⟫_ℝ).det=∑ f : Fin n → Fin d,
      (((M ⟨n,z⟩).submatrix f id).det/Real.sqrt n.factorial)*
        (((M ⟨n,v⟩).submatrix f id).det/Real.sqrt n.factorial) := by
    have hcb := factorial_mul_det_transpose_mul (M ⟨n,v⟩) (M ⟨n,z⟩)
    rw [hg]
    refine mul_left_cancel₀ hfac.ne' (hcb.trans ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [div_mul_div_comm,Real.mul_self_sqrt hfac.le,mul_div_cancel₀ _ hfac.ne',mul_comm]
  rw [hr,PiLp.inner_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.ofReal_mul,RCLike.inner_apply]
  exact congrArg _ (Complex.conj_ofReal _)

theorem wedgeKernel_posSemidef : (wedgeKernel (H:=H)).PosSemidef := by
  classical
  apply RKHS.posSemidef_iff_re_sum_kernel'.mpr
  refine ⟨wedgeKernel_isHermitian,fun v => ?_⟩
  obtain ⟨d,u,hu⟩ := exists_wedgeFeature v.support
  have hxy (x y : Wedge H) (hx : x ∈ v.support) (hy : y ∈ v.support) :
      ⟪wedgeKernel y x (v x),v y⟫_ℂ=⟪v x • u x,v y • u y⟫_ℂ := by
    rw [inner_smul_left,inner_smul_right,hu x hx y hy]
    change ⟪(wedgeGram y x : ℂ) • v x,v y⟫_ℂ=_
    rw [inner_smul_left,RCLike.inner_apply,Complex.conj_ofReal,wedgeGram_comm]
    ring
  let z := ∑ x ∈ v.support, v x • u x
  have he : v.sum (fun x a => v.sum (fun y b => ⟪wedgeKernel y x a,b⟫_ℂ))=⟪z,z⟫_ℂ := by
    unfold z Finsupp.sum
    rw [sum_inner]
    simp_rw [inner_sum]
    exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hxy x y hx hy
  rw [he,inner_self_eq_norm_sq]
  positivity

abbrev FermionHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] :=
  letI : Fact ((wedgeKernel (H:=H)).PosSemidef) := ⟨wedgeKernel_posSemidef⟩
  RKHS.OfKernel (wedgeKernel (H:=H))

def wedgeVector (x : Wedge H) : FermionHilbert H :=
  letI : Fact ((wedgeKernel (H:=H)).PosSemidef) := ⟨wedgeKernel_posSemidef⟩
  RKHS.kerFun (FermionHilbert H) x 1

theorem wedgeVector_inner (x y : Wedge H) :
    ⟪wedgeVector x,wedgeVector y⟫_ℂ=(wedgeGram x y : ℂ) := by
  let : Fact ((wedgeKernel (H:=H)).PosSemidef) := ⟨wedgeKernel_posSemidef⟩
  change ⟪RKHS.kerFun (FermionHilbert H) x 1,RKHS.kerFun (FermionHilbert H) y 1⟫_ℂ=_
  rw [← RKHS.kernel_inner,RKHS.OfKernel.kernel_ofKernel]
  change ⟪(wedgeGram y x : ℂ) • (1:ℂ),(1:ℂ)⟫_ℂ=_
  rw [smul_eq_mul,mul_one,RCLike.inner_apply,one_mul,wedgeGram_comm]
  exact Complex.conj_ofReal _

theorem wedgeVector_span_dense :
    Dense (Submodule.span ℂ (range (wedgeVector (H:=H))) : Set (FermionHilbert H)) := by
  let : Fact ((wedgeKernel (H:=H)).PosSemidef) := ⟨wedgeKernel_posSemidef⟩
  have h : Dense (Submodule.span ℂ {RKHS.kerFun (FermionHilbert H) x v | (x) (v)} :
      Set (FermionHilbert H)) := by
    rw [dense_iff_closure_eq,← Submodule.topologicalClosure_coe,RKHS.kerFun_dense,Submodule.top_coe]
  apply h.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,v,rfl⟩
  have he : RKHS.kerFun (FermionHilbert H) x v=v • wedgeVector x := by
    change _=v • RKHS.kerFun (FermionHilbert H) x 1
    rw [← map_smul,smul_eq_mul,mul_one]
  rw [he]
  exact Submodule.smul_mem _ v (Submodule.subset_span ⟨x,rfl⟩)

theorem eq_of_inner_wedgeVector {u v : FermionHilbert H}
    (h : ∀ x : Wedge H, ⟪u,wedgeVector x⟫_ℂ=⟪v,wedgeVector x⟫_ℂ) : u=v := by
  refine wedgeVector_span_dense.eq_of_inner_left (𝕜:=ℂ) fun z hz => ?_
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨x,rfl⟩ := hy; exact h x
  | zero => rw [inner_zero_right,inner_zero_right]
  | add a b _ _ ha hb => rw [inner_add_right,inner_add_right,ha,hb]
  | smul c a _ ha => rw [inner_smul_right,inner_smul_right,ha]

theorem wedgeGram_update {n : ℕ} (v w : Fin n → H) (i : Fin n) (a : H) :
    wedgeGram ⟨n,Function.update v i a⟩ ⟨n,w⟩=
      ((Matrix.of fun k j => ⟪v k,w j⟫_ℝ).updateRow i fun j => ⟪a,w j⟫_ℝ).det := by
  rw [wedgeGram_same]
  refine congrArg Matrix.det (Matrix.ext fun k j => ?_)
  rw [Matrix.updateRow_apply,Matrix.of_apply]
  by_cases h : k=i
  · subst k
    rw [Function.update_self,ite_eq_left rfl]
  · rw [Function.update_of_ne h,ite_eq_right h,Matrix.of_apply]

def wedgeMultilinear (n : ℕ) : MultilinearMap ℝ (fun _ : Fin n => H) (FermionHilbert H) :=
  MultilinearMap.mk' (fun v => wedgeVector ⟨n,v⟩)
    (fun v i a b => by
      refine eq_of_inner_wedgeVector fun ⟨m,w⟩ => ?_
      rw [inner_add_left,wedgeVector_inner,wedgeVector_inner,wedgeVector_inner]
      by_cases h : n=m
      swap
      · rw [wedgeGram_ne (x:=⟨n,_⟩) h,wedgeGram_ne (x:=⟨n,_⟩) h,wedgeGram_ne (x:=⟨n,_⟩) h,
          Complex.ofReal_zero,add_zero]
      subst m
      rw [← Complex.ofReal_add,wedgeGram_update,wedgeGram_update,wedgeGram_update,
        ← Matrix.det_updateRow_add]
      refine congrArg (fun r : Fin n → ℝ => (((Matrix.of fun k j => ⟪v k,w j⟫_ℝ).updateRow i r).det : ℂ))
        (funext fun j => ?_)
      exact inner_add_left _ _ _)
    (fun v i c a => by
      refine eq_of_inner_wedgeVector fun ⟨m,w⟩ => ?_
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ) c (wedgeVector (H:=H) ⟨n,Function.update v i a⟩),
        inner_smul_left,wedgeVector_inner,wedgeVector_inner]
      by_cases h : n=m
      swap
      · rw [wedgeGram_ne (x:=⟨n,_⟩) h,wedgeGram_ne (x:=⟨n,_⟩) h,Complex.ofReal_zero,mul_zero]
      subst m
      have hc : (starRingEnd ℂ) ((c : ℝ) : ℂ)=(c : ℂ) := Complex.conj_ofReal c
      change _=(starRingEnd ℂ) ((c : ℝ) : ℂ)*_
      rw [hc,← Complex.ofReal_mul,wedgeGram_update,wedgeGram_update,← Matrix.det_updateRow_smul]
      refine congrArg (fun r : Fin n → ℝ => (((Matrix.of fun k j => ⟪v k,w j⟫_ℝ).updateRow i r).det : ℂ))
        (funext fun j => ?_)
      exact real_inner_smul_left _ _ _)

theorem wedgeMultilinear_apply (n : ℕ) (v : Fin n → H) : wedgeMultilinear n v=wedgeVector ⟨n,v⟩ := rfl

theorem wedgeVector_perm {n : ℕ} (v : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    wedgeVector ⟨n,v ∘ σ⟩=(Equiv.Perm.sign σ : ℂ) • wedgeVector ⟨n,v⟩ := by
  refine eq_of_inner_wedgeVector fun ⟨m,w⟩ => ?_
  rw [inner_smul_left,wedgeVector_inner,wedgeVector_inner]
  by_cases h : n=m
  swap
  · rw [wedgeGram_ne (x:=⟨n,_⟩) h,wedgeGram_ne (x:=⟨n,_⟩) h,Complex.ofReal_zero,mul_zero]
  subst m
  have hc : (starRingEnd ℂ) ((Equiv.Perm.sign σ : ℤ) : ℂ)=((Equiv.Perm.sign σ : ℤ) : ℂ) := map_intCast _ _
  rw [hc,wedgeGram_same,wedgeGram_same,
    show (Matrix.of fun i j => ⟪(v ∘ σ) i,w j⟫_ℝ)=(Matrix.of fun i j => ⟪v i,w j⟫_ℝ).submatrix σ id
      from rfl,
    Matrix.det_permute,Complex.ofReal_mul,Complex.ofReal_intCast]

theorem wedgeVector_reindex {n m : ℕ} (v : Fin n → H) (e : Fin m ≃ Fin n) :
    wedgeVector ⟨n,v⟩ ∈ Submodule.span ℂ {wedgeVector (H:=H) ⟨m,v ∘ e⟩} := by
  have h : m=n := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst m
  refine Submodule.mem_span_singleton.mpr ⟨(Equiv.Perm.sign e : ℂ),?_⟩
  rw [wedgeVector_perm,smul_smul,← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,
    Int.cast_one,one_smul]

def fermionIsometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (i : E →ₗᵢ[ℝ] H) :
    FermionHilbert E →ₗᵢ[ℂ] FermionHilbert H :=
  gramIsometry wedgeVector_span_dense (v:=fun x : Wedge E => wedgeVector ⟨x.1,i ∘ x.2⟩)
    fun x y => by
      rw [wedgeVector_inner,wedgeVector_inner]
      obtain ⟨n,a⟩ := x
      obtain ⟨m,b⟩ := y
      by_cases h : n=m
      swap
      · rw [wedgeGram_ne (x:=⟨n,_⟩) h,wedgeGram_ne (x:=⟨n,_⟩) h]
      subst m
      rw [wedgeGram_same,wedgeGram_same]
      exact congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => (M.det : ℂ))
        (Matrix.ext fun k j => i.inner_map_map _ _)

theorem fermionIsometry_wedge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : E →ₗᵢ[ℝ] H) (x : Wedge E) :
    fermionIsometry i (wedgeVector x)=wedgeVector ⟨x.1,i ∘ x.2⟩ := gramIsometry_apply _ _ x

section Tensor

variable {W Z : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]

def completedTmul (a : W) (b : Z) : Completion (W ⊗[ℂ] Z) := ((a ⊗ₜ[ℂ] b : W ⊗[ℂ] Z) : Completion _)

theorem completedTmul_inner (a a' : W) (b b' : Z) :
    ⟪completedTmul a b,completedTmul a' b'⟫_ℂ=⟪a,a'⟫_ℂ*⟪b,b'⟫_ℂ := by
  rw [completedTmul,completedTmul,Completion.inner_coe,TensorProduct.inner_tmul]

theorem norm_completedTmul (a : W) (b : Z) : ‖completedTmul a b‖=‖a‖*‖b‖ := by
  rw [completedTmul,Completion.norm_coe,TensorProduct.norm_tmul]

theorem dense_span_completedTmul {I J : Type*} {u : I → W} {v : J → Z}
    (hu : Dense (Submodule.span ℂ (range u) : Set W))
    (hv : Dense (Submodule.span ℂ (range v) : Set Z)) :
    Dense (Submodule.span ℂ (range fun p : I × J => completedTmul (u p.1) (v p.2)) :
      Set (Completion (W ⊗[ℂ] Z))) := by
  let S := (Submodule.span ℂ (range fun p : I × J => completedTmul (u p.1) (v p.2))).topologicalClosure
  have hS : IsClosed (S : Set (Completion (W ⊗[ℂ] Z))) := Submodule.isClosed_topologicalClosure _
  let j : W ⊗[ℂ] Z →L[ℂ] Completion (W ⊗[ℂ] Z) := Completion.toComplL
  have h₀ (i : I) (k : J) : j (u i ⊗ₜ[ℂ] v k) ∈ S :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(i,k),rfl⟩)
  have h₁ (i : I) (b : Z) : j (u i ⊗ₜ[ℂ] b) ∈ S := by
    let F := j.toLinearMap.comp ((TensorProduct.mk ℂ W Z) (u i))
    have hF : Continuous F := j.continuous.comp ((TensorProduct.continuous_tmul (𝕜:=ℂ)).comp
      ((continuous_const : Continuous fun _ : Z => u i).prodMk continuous_id))
    refine (hS.preimage hF).closure_subset (closure_mono ?_ (hv b))
    change (Submodule.span ℂ (range v)) ≤ S.comap F
    exact Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact h₀ i k)
  have h₂ (a : W) (b : Z) : j (a ⊗ₜ[ℂ] b) ∈ S := by
    let F := j.toLinearMap.comp ((TensorProduct.mk ℂ W Z).flip b)
    have hF : Continuous F := j.continuous.comp ((TensorProduct.continuous_tmul (𝕜:=ℂ)).comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : W => b)))
    refine (hS.preimage hF).closure_subset (closure_mono ?_ (hu a))
    change (Submodule.span ℂ (range u)) ≤ S.comap F
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h₁ i b)
  have h₃ (t : W ⊗[ℂ] Z) : j t ∈ S := by
    induction t using TensorProduct.inductionOn with
    | tmul a b => exact h₂ a b
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  intro z
  change z ∈ (S : Set (Completion (W ⊗[ℂ] Z)))
  exact hS.closure_subset (closure_mono (by rintro _ ⟨t,rfl⟩; exact h₃ t)
    (Completion.denseRange_coe z))

def completedTmulCLM (a : W) : Z →L[ℂ] Completion (W ⊗[ℂ] Z) :=
  Completion.toComplL.comp (LinearMap.mkContinuous ((TensorProduct.mk ℂ W Z) a) ‖a‖ fun b =>
    (TensorProduct.norm_tmul a b).le)

theorem completedTmulCLM_apply (a : W) (b : Z) : completedTmulCLM a b=completedTmul a b := rfl

variable {X I : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  {u : I → X} {v : I → Completion (W ⊗[ℂ] Z)}

def completedUnitary (hu : Dense (Submodule.span ℂ (range u) : Set X))
    (hv : Dense (Submodule.span ℂ (range v) : Set (Completion (W ⊗[ℂ] Z))))
    (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ) : X ≃ₗᵢ[ℂ] Completion (W ⊗[ℂ] Z) :=
  let L : X →ₗᵢ[ℂ] Completion (W ⊗[ℂ] Z) := gramIsometry hu h
  have hL : Function.Surjective L := fun z => by
    have hcl : IsClosed (L.toLinearMap.range : Set (Completion (W ⊗[ℂ] Z))) :=
      L.isometry.isUniformInducing.isComplete_range.isClosed
    refine hcl.closure_subset (closure_mono (Submodule.span_le.mpr ?_) (hv z))
    rintro _ ⟨i,rfl⟩
    exact ⟨u i,gramIsometry_apply hu h i⟩
  LinearIsometryEquiv.ofSurjective L hL

theorem completedUnitary_apply (hu : Dense (Submodule.span ℂ (range u) : Set X))
    (hv : Dense (Submodule.span ℂ (range v) : Set (Completion (W ⊗[ℂ] Z))))
    (h : ∀ i j, ⟪v i,v j⟫_ℂ=⟪u i,u j⟫_ℂ) (i : I) : completedUnitary hu hv h (u i)=v i :=
  gramIsometry_apply hu h i

end Tensor

section Split

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def leftLinear : E →ₗᵢ[ℝ] WithLp 2 (E × V) where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
  norm_map' x := WithLp.norm_toLp_fst 2 E V x

def rightLinear : V →ₗᵢ[ℝ] WithLp 2 (E × V) where
  toFun x := WithLp.toLp 2 (0,x)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
  norm_map' x := WithLp.norm_toLp_snd 2 E V x

theorem inner_leftLinear (x y : E) : ⟪leftLinear (V:=V) x,leftLinear (V:=V) y⟫_ℝ=⟪x,y⟫_ℝ :=
  (leftLinear (E:=E) (V:=V)).inner_map_map x y

theorem inner_rightLinear (x y : V) : ⟪rightLinear (E:=E) x,rightLinear (E:=E) y⟫_ℝ=⟪x,y⟫_ℝ :=
  (rightLinear (E:=E) (V:=V)).inner_map_map x y

theorem inner_leftLinear_rightLinear (x : E) (y : V) : ⟪leftLinear (V:=V) x,rightLinear y⟫_ℝ=0 := by
  change ⟪x,(0:E)⟫_ℝ+⟪(0:V),y⟫_ℝ=0
  rw [inner_zero_right,inner_zero_left,add_zero]

theorem inner_rightLinear_leftLinear (x : E) (y : V) : ⟪rightLinear y,leftLinear (V:=V) x⟫_ℝ=0 := by
  rw [real_inner_comm,inner_leftLinear_rightLinear]

def splitWedge (a : Wedge E) (b : Wedge V) : Wedge (WithLp 2 (E × V)) :=
  ⟨a.1+b.1,Fin.append (leftLinear ∘ a.2) (rightLinear ∘ b.2)⟩

theorem wedgeGram_splitWedge (a a' : Wedge E) (b b' : Wedge V) :
    wedgeGram (splitWedge a b) (splitWedge a' b')=wedgeGram a a'*wedgeGram b b' := by
  obtain ⟨n,a⟩ := a
  obtain ⟨n',a'⟩ := a'
  obtain ⟨m,b⟩ := b
  obtain ⟨m',b'⟩ := b'
  by_cases htot : n+m=n'+m'
  swap
  · have h : ¬(n=n' ∧ m=m') := fun h => htot (by rw [h.1,h.2])
    rw [wedgeGram_ne (x:=splitWedge ⟨n,a⟩ ⟨m,b⟩) (y:=splitWedge ⟨n',a'⟩ ⟨m',b'⟩) htot]
    rcases not_and_or.mp h with h | h
    · rw [wedgeGram_ne (x:=⟨n,a⟩) h,zero_mul]
    · rw [wedgeGram_ne (x:=⟨m,b⟩) h,mul_zero]
  by_cases hn : n=n'
  · subst n'
    have hm : m=m' := Nat.add_left_cancel htot
    subst m'
    change wedgeGram ⟨n+m,_⟩ ⟨n+m,_⟩=_
    rw [wedgeGram_same,wedgeGram_same,wedgeGram_same,← Matrix.det_submatrix_equiv_self finSumFinEquiv,
      ← Matrix.det_fromBlocks_zero₂₁ _ 0]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [Matrix.submatrix_apply,Matrix.of_apply,finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right,Fin.append_left,Fin.append_right,Function.comp_apply,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,inner_leftLinear,inner_rightLinear,inner_leftLinear_rightLinear,
        inner_rightLinear_leftLinear,Matrix.zero_apply]
  · rw [wedgeGram_ne (x:=⟨n,a⟩) hn,zero_mul]
    let M : Matrix (Fin (n+m)) (Fin (n+m)) ℝ := Matrix.of fun i j =>
      ⟪(splitWedge ⟨n,a⟩ ⟨m,b⟩).2 i,(splitWedge ⟨n',a'⟩ ⟨m',b'⟩).2 (Fin.cast htot j)⟫_ℝ
    change (dite (n+m=n'+m') (fun h => (Matrix.of fun i j : Fin (n+m) =>
      ⟪(splitWedge ⟨n,a⟩ ⟨m,b⟩).2 i,(splitWedge ⟨n',a'⟩ ⟨m',b'⟩).2 (Fin.cast h j)⟫_ℝ).det)
      fun _ => 0)=0
    rw [dite_eq_left htot]
    change M.det=0
    have hsum (i j : Fin (n+m)) (h : ¬(i.val<n ↔ j.val<n')) : M i j=0 := by
      change ⟪Fin.append (leftLinear ∘ a) (rightLinear ∘ b) i,
        Fin.append (leftLinear ∘ a') (rightLinear ∘ b') (Fin.cast htot j)⟫_ℝ=0
      obtain ⟨j',hj'⟩ : ∃ j' : Fin (n'+m'), j'=Fin.cast htot j := ⟨_,rfl⟩
      have hv : j'.val=j.val := by rw [hj']; rfl
      rw [← hj']
      rw [← hv] at h
      clear hj' hv
      induction i using Fin.addCases with
      | left i =>
        induction j' using Fin.addCases with
        | left j' =>
          exact (h ⟨fun _ => j'.isLt,fun _ => i.isLt⟩).elim
        | right j' =>
          rw [Fin.append_left,Fin.append_right]
          exact inner_leftLinear_rightLinear _ _
      | right i =>
        induction j' using Fin.addCases with
        | left j' =>
          rw [Fin.append_right,Fin.append_left]
          exact inner_rightLinear_leftLinear _ _
        | right j' =>
          exact (h (by simp only [Fin.val_natAdd]; omega)).elim
    rw [Matrix.det_apply']
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    by_contra hne
    have hσ (i : Fin (n+m)) : ((σ i).val<n ↔ i.val<n') := by
      by_contra h
      exact hne (Finset.prod_eq_zero (Finset.mem_univ i) (hsum _ _ h))
    refine hn ?_
    have hcard := Finset.card_equiv σ (s:=Finset.univ.filter fun i : Fin (n+m) => i.val<n')
      (t:=Finset.univ.filter fun i : Fin (n+m) => i.val<n) fun i => by
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,hσ]
    rw [Fin.card_filter_val_lt,Fin.card_filter_val_lt] at hcard
    omega

theorem wedgeVector_mem_span_splitWedge (x : Wedge (WithLp 2 (E × V))) :
    wedgeVector x ∈ Submodule.span ℂ (range fun p : Wedge E × Wedge V =>
      wedgeVector (splitWedge p.1 p.2)) := by
  classical
  obtain ⟨n,v⟩ := x
  have hv : v=(fun i => leftLinear (v i).fst)+fun i => rightLinear (v i).snd := by
    funext i
    change v i=WithLp.toLp 2 ((v i).fst,0)+WithLp.toLp 2 (0,(v i).snd)
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add]
    rfl
  rw [← wedgeMultilinear_apply,hv,MultilinearMap.map_add_univ]
  refine Submodule.sum_mem _ fun s _ => ?_
  let e : Fin (s.card+sᶜ.card) ≃ Fin n :=
    finSumFinEquiv.symm.trans (finSumEquivOfFinset rfl rfl)
  let a : Wedge E := ⟨s.card,fun i => (v (s.orderEmbOfFin rfl i)).fst⟩
  let b : Wedge V := ⟨sᶜ.card,fun i => (v (sᶜ.orderEmbOfFin rfl i)).snd⟩
  have he : (s.piecewise (fun i => leftLinear (v i).fst) fun i => rightLinear (v i).snd) ∘ e=
      (splitWedge a b).2 := by
    funext k
    change _=Fin.append (leftLinear ∘ a.2) (rightLinear ∘ b.2) k
    induction k using Fin.addCases with
    | left k =>
      have h : e (k.castAdd _)=s.orderEmbOfFin rfl k := by
        change finSumEquivOfFinset rfl rfl (finSumFinEquiv.symm (k.castAdd _))=_
        rw [finSumFinEquiv_symm_apply_castAdd,finSumEquivOfFinset_inl]
      rw [Fin.append_left,Function.comp_apply,h,
        Finset.piecewise_eq_of_mem _ _ _ (s.orderEmbOfFin_mem rfl k)]
      rfl
    | right k =>
      have h : e (k.natAdd _)=sᶜ.orderEmbOfFin rfl k := by
        change finSumEquivOfFinset rfl rfl (finSumFinEquiv.symm (k.natAdd _))=_
        rw [finSumFinEquiv_symm_apply_natAdd,finSumEquivOfFinset_inr]
      rw [Fin.append_right,Function.comp_apply,h,
        Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.mp (sᶜ.orderEmbOfFin_mem rfl k))]
      rfl
  have h := wedgeVector_reindex
    (s.piecewise (fun i => leftLinear (v i).fst) fun i => rightLinear (v i).snd) e
  rw [he] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ rfl
  exact Submodule.subset_span ⟨(a,b),rfl⟩

theorem splitWedge_span_dense :
    Dense (Submodule.span ℂ (range fun p : Wedge E × Wedge V => wedgeVector (splitWedge p.1 p.2)) :
      Set (FermionHilbert (WithLp 2 (E × V)))) := by
  refine wedgeVector_span_dense.mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨x,rfl⟩
  exact wedgeVector_mem_span_splitWedge x

end Split

variable (c : ℝ) (hc : 0<c)

abbrev FormHilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] (c : ℝ) (hc : 0<c) :=
  Completion (GaussianHilbert (H:=H) c hc ⊗[ℂ] FermionHilbert H)

def formVector (x : H) (w : Wedge H) : FormHilbert H c hc :=
  completedTmul (gaussianKernelVector c hc x) (wedgeVector w)

theorem formVector_inner (x y : H) (a b : Wedge H) :
    ⟪formVector c hc x a,formVector c hc y b⟫_ℂ=
      ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc y⟫_ℂ*(wedgeGram a b : ℂ) := by
  rw [formVector,formVector,completedTmul_inner,wedgeVector_inner]

theorem formVector_span_dense :
    Dense (Submodule.span ℂ (range fun p : H × Wedge H => formVector c hc p.1 p.2) :
      Set (FormHilbert H c hc)) :=
  dense_span_completedTmul (gaussianKernelVector_span_dense c hc) wedgeVector_span_dense

def formVacuum : FormHilbert H c hc := formVector c hc 0 ⟨0,Fin.elim0⟩

theorem norm_wedgeVector_empty : ‖wedgeVector (H:=H) ⟨0,Fin.elim0⟩‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← inner_self_eq_norm_sq (𝕜:=ℂ),wedgeVector_inner,wedgeGram_same,Matrix.det_fin_zero]
  rfl

theorem norm_formVacuum : ‖formVacuum (H:=H) c hc‖=1 := by
  rw [formVacuum,formVector,norm_completedTmul,gaussianKernelVector_norm,norm_wedgeVector_empty,one_mul]

section Decomposition

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def splitFormVector (p : WithLp 2 (E × V) × (Wedge E × Wedge V)) :
    FormHilbert (WithLp 2 (E × V)) c hc :=
  completedTmul (gaussianKernelVector c hc p.1) (wedgeVector (splitWedge p.2.1 p.2.2))

theorem splitFormVector_span_dense :
    Dense (Submodule.span ℂ (range (splitFormVector (E:=E) (V:=V) c hc)) :
      Set (FormHilbert (WithLp 2 (E × V)) c hc)) :=
  dense_span_completedTmul (u:=gaussianKernelVector (H:=WithLp 2 (E × V)) c hc)
    (v:=fun p : Wedge E × Wedge V => wedgeVector (splitWedge p.1 p.2))
    (gaussianKernelVector_span_dense c hc) splitWedge_span_dense

def splitImage (p : WithLp 2 (E × V) × (Wedge E × Wedge V)) :
    Completion (FormHilbert E c hc ⊗[ℂ] FormHilbert V c hc) :=
  completedTmul (formVector c hc p.1.fst p.2.1) (formVector c hc p.1.snd p.2.2)

theorem splitFormVector_inner (p q : WithLp 2 (E × V) × (Wedge E × Wedge V)) :
    ⟪splitFormVector c hc p,splitFormVector c hc q⟫_ℂ=
      ⟪gaussianKernelVector c hc p.1,gaussianKernelVector c hc q.1⟫_ℂ*
        (wedgeGram (splitWedge p.2.1 p.2.2) (splitWedge q.2.1 q.2.2) : ℂ) :=
  (completedTmul_inner (gaussianKernelVector c hc p.1) (gaussianKernelVector c hc q.1)
    (wedgeVector (splitWedge p.2.1 p.2.2)) (wedgeVector (splitWedge q.2.1 q.2.2))).trans
    (congrArg (fun z : ℂ => ⟪gaussianKernelVector c hc p.1,gaussianKernelVector c hc q.1⟫_ℂ*z)
      (wedgeVector_inner (splitWedge p.2.1 p.2.2) (splitWedge q.2.1 q.2.2)))

theorem gaussianKernelVector_inner_split (x y : WithLp 2 (E × V)) :
    ⟪gaussianKernelVector c hc x,gaussianKernelVector c hc y⟫_ℂ=
      ⟪gaussianKernelVector c hc x.fst,gaussianKernelVector c hc y.fst⟫_ℂ*
        ⟪gaussianKernelVector c hc x.snd,gaussianKernelVector c hc y.snd⟫_ℂ := by
  rw [← gaussianTensorVector_gram c hc x y,gaussianTensorVector,gaussianTensorVector,
    Completion.inner_coe,TensorProduct.inner_tmul]

theorem splitImage_gram (p q : WithLp 2 (E × V) × (Wedge E × Wedge V)) :
    ⟪splitImage c hc p,splitImage c hc q⟫_ℂ=⟪splitFormVector c hc p,splitFormVector c hc q⟫_ℂ :=
  calc ⟪splitImage c hc p,splitImage c hc q⟫_ℂ
      = ⟪formVector c hc p.1.fst p.2.1,formVector c hc q.1.fst q.2.1⟫_ℂ*
          ⟪formVector c hc p.1.snd p.2.2,formVector c hc q.1.snd q.2.2⟫_ℂ :=
        completedTmul_inner _ _ _ _
    _ = (⟪gaussianKernelVector c hc p.1.fst,gaussianKernelVector c hc q.1.fst⟫_ℂ*
            (wedgeGram p.2.1 q.2.1 : ℂ))*
          (⟪gaussianKernelVector c hc p.1.snd,gaussianKernelVector c hc q.1.snd⟫_ℂ*
            (wedgeGram p.2.2 q.2.2 : ℂ)) :=
        congrArg₂ (· * ·) (formVector_inner c hc _ _ _ _) (formVector_inner c hc _ _ _ _)
    _ = ⟪gaussianKernelVector c hc p.1,gaussianKernelVector c hc q.1⟫_ℂ*
          (wedgeGram (splitWedge p.2.1 p.2.2) (splitWedge q.2.1 q.2.2) : ℂ) := by
        rw [wedgeGram_splitWedge,gaussianKernelVector_inner_split,Complex.ofReal_mul]
        ring
    _ = ⟪splitFormVector c hc p,splitFormVector c hc q⟫_ℂ := (splitFormVector_inner c hc p q).symm

theorem splitImage_span_dense :
    Dense (Submodule.span ℂ (range (splitImage (E:=E) (V:=V) c hc)) :
      Set (Completion (FormHilbert E c hc ⊗[ℂ] FormHilbert V c hc))) := by
  have hd := dense_span_completedTmul
    (u:=fun p : E × Wedge E => formVector c hc p.1 p.2)
    (v:=fun p : V × Wedge V => formVector c hc p.1 p.2)
    (formVector_span_dense (H:=E) c hc) (formVector_span_dense (H:=V) c hc)
  refine hd.mono (Submodule.span_mono ?_)
  rintro _ ⟨⟨⟨x,a⟩,⟨y,b⟩⟩,rfl⟩
  exact ⟨(WithLp.toLp 2 (x,y),(a,b)),rfl⟩

def splitUnitary : FormHilbert (WithLp 2 (E × V)) c hc ≃ₗᵢ[ℂ]
    Completion (FormHilbert E c hc ⊗[ℂ] FormHilbert V c hc) :=
  completedUnitary (u:=splitFormVector (E:=E) (V:=V) c hc) (v:=splitImage (E:=E) (V:=V) c hc)
    (splitFormVector_span_dense c hc) (splitImage_span_dense c hc) (splitImage_gram c hc)

theorem splitUnitary_vector (x : WithLp 2 (E × V)) (a : Wedge E) (b : Wedge V) :
    splitUnitary c hc (formVector c hc x (splitWedge a b))=
      completedTmul (formVector c hc x.fst a) (formVector c hc x.snd b) :=
  completedUnitary_apply (u:=splitFormVector (E:=E) (V:=V) c hc) (v:=splitImage (E:=E) (V:=V) c hc)
    _ _ _ (x,(a,b))

end Decomposition

def formIsometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (i : E →ₗᵢ[ℝ] H) :
    FormHilbert E c hc →ₗᵢ[ℂ] FormHilbert H c hc :=
  gramIsometry (formVector_span_dense c hc)
    (v:=fun p : E × Wedge E => formVector c hc (i p.1) ⟨p.2.1,i ∘ p.2.2⟩) fun p q => by
    rw [formVector_inner,formVector_inner,gaussianKernelVector_inner,gaussianKernelVector_inner,
      ← map_sub,i.norm_map,← wedgeVector_inner,← wedgeVector_inner,← fermionIsometry_wedge,
      ← fermionIsometry_wedge,LinearIsometry.inner_map_map]

theorem formIsometry_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (i : E →ₗᵢ[ℝ] H) (x : E) (a : Wedge E) :
    formIsometry c hc i (formVector c hc x a)=formVector c hc (i x) ⟨a.1,i ∘ a.2⟩ :=
  gramIsometry_apply _ _ (x,a)

theorem splitWedge_empty_left {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (m : ℕ) (b : Fin m → V) :
    splitWedge (E:=E) ⟨0,Fin.elim0⟩ ⟨m,b⟩=⟨m,rightLinear (E:=E) ∘ b⟩ := by
  refine Sigma.ext (Nat.zero_add m) ?_
  refine (Fin.heq_fun_iff (Nat.zero_add m)).mpr fun i => ?_
  change Fin.append (leftLinear (V:=V) ∘ (Fin.elim0 : Fin 0 → E)) (rightLinear (E:=E) ∘ b) i=_
  rw [show (leftLinear (V:=V) ∘ (Fin.elim0 : Fin 0 → E))=Fin.elim0 from funext fun j => j.elim0,
    Fin.elim0_append]
  rfl

theorem splitUnitary_rightLinear {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : FormHilbert V c hc) :
    splitUnitary c hc (formIsometry c hc (rightLinear (E:=E) (V:=V)) u)=
      completedTmul (formVacuum (H:=E) c hc) u := by
  refine congrFun (Continuous.ext_on (formVector_span_dense (H:=V) c hc)
    (f:=fun v => splitUnitary c hc (formIsometry c hc (rightLinear (E:=E) (V:=V)) v))
    (g:=fun v => completedTmulCLM (formVacuum (H:=E) c hc) v)
    ((splitUnitary c hc).continuous.comp (formIsometry c hc (rightLinear (E:=E) (V:=V))).continuous)
    (completedTmulCLM (formVacuum (H:=E) c hc)).continuous fun v hv => ?_) u
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨y,m,b⟩,rfl⟩ := hw
    change splitUnitary c hc (formIsometry c hc (rightLinear (E:=E)) (formVector c hc y ⟨m,b⟩))=
      completedTmul (formVacuum c hc) (formVector c hc y ⟨m,b⟩)
    rw [formIsometry_vector,← splitWedge_empty_left (E:=E)]
    exact splitUnitary_vector c hc (rightLinear (E:=E) y) ⟨0,Fin.elim0⟩ ⟨m,b⟩
  | zero => simp only [map_zero]
  | add v w _ _ hv hw => simp only [map_add,hv,hw]
  | smul r v _ hv => simp only [map_smul,hv]

end Bost.Amenable.HigsonKasparov
