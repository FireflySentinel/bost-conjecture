module

public import Bost.Amenable.HigsonKasparovBottDirac
public import Bost.Amenable.HigsonKasparovTensorCompletion
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public noncomputable section

open Set Filter Equiv UniformSpace
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov

namespace FockSpace

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def inl : E →ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
  norm_map' x := WithLp.norm_toLp_fst 2 E F x

def inr : F →ₗᵢ[ℝ] WithLp 2 (E × F) where
  toFun y := WithLp.toLp 2 (0,y)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero]
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
  norm_map' y := WithLp.norm_toLp_snd 2 E F y

variable {E F}

theorem inner_inl_inr (x : E) (y : F) : ⟪inl E F x,inr E F y⟫_ℝ=0 := by
  rw [WithLp.prod_inner_apply]
  change ⟪x,0⟫_ℝ+⟪0,y⟫_ℝ=0
  rw [inner_zero_right,inner_zero_left,add_zero]

theorem inner_inr_inl (y : F) (x : E) : ⟪inr E F y,inl E F x⟫_ℝ=0 := by
  rw [real_inner_comm,inner_inl_inr]

def pairMode (p : Mode E) (q : Mode F) : Mode (WithLp 2 (E × F)) :=
  ⟨p.bosons+q.bosons,p.fermions+q.fermions,Fin.append (inl E F ∘ p.boson) (inr E F ∘ q.boson),
    Fin.append (inl E F ∘ p.fermion) (inr E F ∘ q.fermion)⟩

theorem permanent_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (e : α ≃ β) (M : Matrix β β ℝ) : (M.submatrix e e).permanent=M.permanent := by
  rw [Matrix.permanent,Matrix.permanent,← Equiv.sum_comp e.permCongr]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Matrix.submatrix_apply,Equiv.permCongr_apply,Equiv.symm_apply_apply]

theorem permanent_fromBlocks_zero {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (A : Matrix α α ℝ) (D : Matrix β β ℝ) :
    (Matrix.fromBlocks A 0 0 D).permanent=A.permanent*D.permanent := by
  classical
  rw [Matrix.permanent,Matrix.permanent,Matrix.permanent,Finset.sum_mul_sum,← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun a => Equiv.sumCongr a.1 a.2) ?_ (fun _ _ => Finset.mem_univ _)
    (fun σ _ hσ => ?_) fun a _ => ?_
  · rintro ⟨a,b⟩ _ ⟨c,d⟩ _ h
    have h₁ : a=c := Equiv.ext fun i => by
      have h' := congrArg (fun σ : Perm (α ⊕ β) => σ (Sum.inl i)) h
      exact Sum.inl.inj h'
    have h₂ : b=d := Equiv.ext fun i => by
      have h' := congrArg (fun σ : Perm (α ⊕ β) => σ (Sum.inr i)) h
      exact Sum.inr.inj h'
    rw [h₁,h₂]
  · by_contra hp
    have hm : MapsTo σ (range Sum.inl) (range Sum.inl) := by
      rintro _ ⟨i,rfl⟩
      rcases h : σ (Sum.inl i) with j | j
      · exact ⟨j,rfl⟩
      · exact (hp (Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) (by rw [h]; rfl))).elim
    obtain ⟨⟨a,b⟩,hab⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hm
    exact hσ ⟨(a,b),Finset.mem_univ _,hab⟩
  · rw [Fintype.prod_sum_type]
    rfl

theorem pairing_append {a b c d : ℕ} (u : Fin a → E) (v : Fin b → F) (w : Fin c → E)
    (z : Fin d → F) (i : Fin a ⊕ Fin b) (j : Fin c ⊕ Fin d) :
    ⟪Fin.append (inl E F ∘ u) (inr E F ∘ v) (finSumFinEquiv i),
      Fin.append (inl E F ∘ w) (inr E F ∘ z) (finSumFinEquiv j)⟫_ℝ=
      Sum.elim (fun i => Sum.elim (fun j => ⟪u i,w j⟫_ℝ) (fun _ => 0) j)
        (fun i => Sum.elim (fun _ => 0) (fun j => ⟪v i,z j⟫_ℝ) j) i := by
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.append_left,
      Fin.append_right,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
  exacts [LinearIsometry.inner_map_map _ _ _,inner_inl_inr _ _,inner_inr_inl _ _,
    LinearIsometry.inner_map_map _ _ _]

theorem pairing_append_eq {a b : ℕ} (u w : Fin a → E) (v z : Fin b → F) :
    pairing (Fin.append (inl E F ∘ u) (inr E F ∘ v)) (Fin.append (inl E F ∘ w) (inr E F ∘ z))=
      (Matrix.fromBlocks (pairing u w) 0 0 (pairing v z)).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine (pairing_append u v w z i j).trans ?_
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem bosonForm_append {a b : ℕ} (u w : Fin a → E) (v z : Fin b → F) :
    bosonForm (Fin.append (inl E F ∘ u) (inr E F ∘ v))
      (Fin.append (inl E F ∘ w) (inr E F ∘ z))=bosonForm u w*bosonForm v z := by
  rw [bosonForm,pairing_append_eq,permanent_submatrix_equiv,permanent_fromBlocks_zero]
  rfl

theorem fermionForm_append {a b : ℕ} (u w : Fin a → E) (v z : Fin b → F) :
    fermionForm (Fin.append (inl E F ∘ u) (inr E F ∘ v))
      (Fin.append (inl E F ∘ w) (inr E F ∘ z))=fermionForm u w*fermionForm v z := by
  rw [fermionForm,pairing_append_eq,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₁₂]
  rfl

theorem prod_pairing_eq_zero {a b c d n : ℕ} (u : Fin a → E) (v : Fin b → F) (w : Fin c → E)
    (z : Fin d → F) (h₁ : a+b=n) (h₂ : c+d=n) (hac : a ≠ c) (σ : Perm (Fin n)) :
    ∏ i,⟪Fin.append (inl E F ∘ u) (inr E F ∘ v) (Fin.cast h₁.symm (σ i)),
      Fin.append (inl E F ∘ w) (inr E F ∘ z) (Fin.cast h₂.symm i)⟫_ℝ=0 := by
  classical
  by_contra hp
  let e₁ : Fin n ≃ Fin a ⊕ Fin b := (finCongr h₁.symm).trans finSumFinEquiv.symm
  let e₂ : Fin n ≃ Fin c ⊕ Fin d := (finCongr h₂.symm).trans finSumFinEquiv.symm
  let τ : Fin c ⊕ Fin d ≃ Fin a ⊕ Fin b := e₂.symm.trans (σ.trans e₁)
  have h (j : Fin c ⊕ Fin d) : (τ j).isLeft=j.isLeft := by
    have h₀ := Finset.prod_ne_zero_iff.mp hp (e₂.symm j) (Finset.mem_univ _)
    have h₃ : Fin.cast h₁.symm (σ (e₂.symm j))=finSumFinEquiv (τ j) := by
      change _=finSumFinEquiv (finSumFinEquiv.symm _)
      rw [Equiv.apply_symm_apply]
      rfl
    have h₄ : Fin.cast h₂.symm (e₂.symm j)=finSumFinEquiv j := rfl
    rw [h₃,h₄,pairing_append] at h₀
    rcases hτ : τ j with i | i <;> rcases j with j | j <;> rw [hτ] at h₀
    · rfl
    · exact (h₀ rfl).elim
    · exact (h₀ rfl).elim
    · rfl
  refine hac ?_
  have hl (j : Fin c) : (τ (Sum.inl j)).isLeft=true := (h (Sum.inl j)).trans rfl
  have hr (i : Fin a) : (τ.symm (Sum.inl i)).isLeft=true := by
    rw [← h,Equiv.apply_symm_apply]
    rfl
  have he : Fin c ≃ Fin a :=
    { toFun := fun j => (τ (Sum.inl j)).getLeft (hl j)
      invFun := fun i => (τ.symm (Sum.inl i)).getLeft (hr i)
      left_inv := fun j => by
        apply Sum.inl.inj
        rw [Sum.inl_getLeft,Sum.inl_getLeft,Equiv.symm_apply_apply]
      right_inv := fun i => by
        apply Sum.inl.inj
        rw [Sum.inl_getLeft,Sum.inl_getLeft,Equiv.apply_symm_apply] }
  simpa only [Fintype.card_fin] using (Fintype.card_congr he).symm

theorem form_pairMode (p p' : Mode E) (q q' : Mode F) :
    form (pairMode p q) (pairMode p' q')=form p p'*form q q' := by
  obtain ⟨k,l,u,v⟩ := p
  obtain ⟨k',l',u',v'⟩ := p'
  obtain ⟨s,t,w,z⟩ := q
  obtain ⟨s',t',w',z'⟩ := q'
  by_cases ht : k'+s'=k+s ∧ l'+t'=l+t
  swap
  · rw [form_eq_zero (p:=pairMode ⟨k,l,u,v⟩ ⟨s,t,w,z⟩) (q:=pairMode ⟨k',l',u',v'⟩ ⟨s',t',w',z'⟩) ht]
    by_cases h₁ : k'=k ∧ l'=l
    · have h₂ : ¬(s'=s ∧ t'=t) := fun h₂ => ht ⟨by rw [h₁.1,h₂.1],by rw [h₁.2,h₂.2]⟩
      rw [form_eq_zero (p:=⟨s,t,w,z⟩) (q:=⟨s',t',w',z'⟩) h₂,mul_zero]
    · rw [form_eq_zero (p:=⟨k,l,u,v⟩) (q:=⟨k',l',u',v'⟩) h₁,zero_mul]
  rw [form,dite_eq_left (show (pairMode ⟨k',l',u',v'⟩ ⟨s',t',w',z'⟩).bosons=
    (pairMode ⟨k,l,u,v⟩ ⟨s,t,w,z⟩).bosons ∧ (pairMode ⟨k',l',u',v'⟩ ⟨s',t',w',z'⟩).fermions=
    (pairMode ⟨k,l,u,v⟩ ⟨s,t,w,z⟩).fermions from ht)]
  by_cases hb : k'=k
  swap
  · have hz : form (⟨k,l,u,v⟩ : Mode E) ⟨k',l',u',v'⟩=0 := form_eq_zero fun h => hb h.1
    rw [hz,zero_mul]
    refine mul_eq_zero_of_left ?_ _
    rw [bosonForm,Matrix.permanent]
    refine Finset.sum_eq_zero fun σ _ => ?_
    exact prod_pairing_eq_zero u w u' w' rfl ht.1 (Ne.symm hb) σ
  by_cases hf : l'=l
  swap
  · have hz : form (⟨k,l,u,v⟩ : Mode E) ⟨k',l',u',v'⟩=0 := form_eq_zero fun h => hf h.2
    rw [hz,zero_mul]
    refine mul_eq_zero_of_right _ ?_
    rw [fermionForm,Matrix.det_apply']
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    exact prod_pairing_eq_zero v z v' z' rfl ht.2 (Ne.symm hf) σ
  subst hb hf
  obtain rfl : s'=s := Nat.add_left_cancel ht.1
  obtain rfl : t'=t := Nat.add_left_cancel ht.2
  rw [form_mk,form_mk]
  change bosonForm (Fin.append (inl E F ∘ u) (inr E F ∘ w))
      (Fin.append (inl E F ∘ u') (inr E F ∘ w'))*
    fermionForm (Fin.append (inl E F ∘ v) (inr E F ∘ z))
      (Fin.append (inl E F ∘ v') (inr E F ∘ z'))=_
  rw [bosonForm_append,fermionForm_append]
  ring

theorem exists_sorted {k : ℕ} (u : Fin k → WithLp 2 (E × F))
    (h : ∀ i,u i ∈ range (inl E F) ∨ u i ∈ range (inr E F)) :
    ∃ (a b : ℕ) (x : Fin a → E) (y : Fin b → F) (σ : Fin k ≃ Fin (a+b)),
      u=Fin.append (inl E F ∘ x) (inr E F ∘ y) ∘ σ := by
  classical
  let P (i : Fin k) := u i ∈ range (inl E F)
  let e₁ := Fintype.equivFin {i // P i}
  let e₂ := Fintype.equivFin {i // ¬P i}
  choose x hx using fun j => (e₁.symm j).property
  choose y hy using fun j => (h (e₂.symm j).val).resolve_left (e₂.symm j).property
  refine ⟨_,_,x,y,(Equiv.sumCompl P).symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv),
    funext fun i => ?_⟩
  by_cases hi : P i
  · change u i=Fin.append (inl E F ∘ x) (inr E F ∘ y)
      (finSumFinEquiv ((e₁.sumCongr e₂) ((Equiv.sumCompl P).symm i)))
    rw [Equiv.sumCompl_symm_apply_of_pos hi]
    change u i=Fin.append (inl E F ∘ x) (inr E F ∘ y) (Fin.castAdd _ (e₁ ⟨i,hi⟩))
    rw [Fin.append_left,Function.comp_apply,hx,e₁.symm_apply_apply]
  · change u i=Fin.append (inl E F ∘ x) (inr E F ∘ y)
      (finSumFinEquiv ((e₁.sumCongr e₂) ((Equiv.sumCompl P).symm i)))
    rw [Equiv.sumCompl_symm_apply_of_neg hi]
    change u i=Fin.append (inl E F ∘ x) (inr E F ∘ y) (Fin.natAdd _ (e₂ ⟨i,hi⟩))
    rw [Fin.append_right,Function.comp_apply,hy,e₂.symm_apply_apply]

theorem dense_span_pairVector :
    Dense (Submodule.span ℂ (range fun a : Mode E × Mode F => vector (pairMode a.1 a.2)) :
      Set (Fock (WithLp 2 (E × F)))) := by
  have hs : Dense (Submodule.span ℝ (range (inl E F) ∪ range (inr E F)) :
      Set (WithLp 2 (E × F))) := by
    have h : Submodule.span ℝ (range (inl E F) ∪ range (inr E F))=⊤ := by
      refine eq_top_iff.mpr fun w _ => ?_
      have hw : w=inl E F w.fst+inr E F w.snd := by
        change w=WithLp.toLp 2 (w.fst,0)+WithLp.toLp 2 (0,w.snd)
        rw [← WithLp.toLp_add,Prod.mk_add_mk,add_zero,zero_add]
        rfl
      rw [hw]
      exact Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨_,rfl⟩))
        (Submodule.subset_span (Or.inr ⟨_,rfl⟩))
    rw [h]
    exact dense_univ
  refine (dense_span_monomial_of hs).mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,l,u,v,hu,hv,rfl⟩
  obtain ⟨a,b,x,y,σ,hσ⟩ := exists_sorted u hu
  obtain ⟨c,d,x',y',τ,hτ⟩ := exists_sorted v hv
  have hk : k=a+b := by simpa only [Fintype.card_fin] using Fintype.card_congr σ
  have hl : l=c+d := by simpa only [Fintype.card_fin] using Fintype.card_congr τ
  subst hk hl
  rw [hσ,hτ,monomial_perm,monomial_fermion_perm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨a,c,x,x'⟩,⟨b,d,y,y'⟩),rfl⟩)

variable (E F) in
abbrev TensorFock := TensorHilbert.TensorCompletion (Fock E) (Fock F)

def splitIsometry : Fock (WithLp 2 (E × F)) →ₗᵢ[ℂ] TensorFock E F :=
  gramIsometry (u:=fun a : Mode E × Mode F => vector (pairMode a.1 a.2))
    (v:=fun a => TensorHilbert.pure (vector a.1) (vector a.2)) dense_span_pairVector fun a b => by
      rw [TensorHilbert.inner_pure,inner_vector,inner_vector,inner_vector,form_pairMode,Complex.ofReal_mul]

theorem splitIsometry_pairMode (p : Mode E) (q : Mode F) :
    splitIsometry (vector (pairMode p q))=TensorHilbert.pure (vector p) (vector q) :=
  gramIsometry_apply (u:=fun a : Mode E × Mode F => vector (pairMode a.1 a.2))
    (v:=fun a => TensorHilbert.pure (vector a.1) (vector a.2)) dense_span_pairVector _ (p,q)

theorem surjective_splitIsometry : Function.Surjective (splitIsometry (E:=E) (F:=F)) := by
  intro z
  have hc : IsClosed (range (splitIsometry (E:=E) (F:=F))) :=
    splitIsometry.isometry.isClosedEmbedding.isClosed_range
  have hd := TensorHilbert.dense_span_pure (s:=range (vector (H:=E))) (t:=range (vector (H:=F)))
    dense_span_vector dense_span_vector
  have hs : (Submodule.span ℂ (range fun a : range (vector (H:=E)) × range (vector (H:=F)) =>
      TensorHilbert.pure a.1.val a.2.val) : Set (TensorFock E F)) ⊆
        range (splitIsometry (E:=E) (F:=F)) := by
    have h : Submodule.span ℂ (range fun a : range (vector (H:=E)) × range (vector (H:=F)) =>
        TensorHilbert.pure a.1.val a.2.val) ≤
          LinearMap.range (splitIsometry (E:=E) (F:=F)).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨⟨_,p,rfl⟩,⟨_,q,rfl⟩⟩,rfl⟩
      exact ⟨_,splitIsometry_pairMode p q⟩
    exact h
  exact hc.closure_subset_iff.mpr hs (hd z)

def split : Fock (WithLp 2 (E × F)) ≃ₗᵢ[ℂ] TensorFock E F :=
  LinearIsometryEquiv.ofSurjective splitIsometry surjective_splitIsometry

theorem split_pairMode (p : Mode E) (q : Mode F) :
    split (vector (pairMode p q))=TensorHilbert.pure (vector p) (vector q) :=
  splitIsometry_pairMode p q

end FockSpace

end Bost.Amenable.HigsonKasparov
