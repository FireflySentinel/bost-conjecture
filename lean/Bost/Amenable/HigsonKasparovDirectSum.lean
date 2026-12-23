module

public import Bost.Amenable.HigsonKasparovDiagonal
public import Bost.Amenable.HigsonKasparovFockSplitNaturality

@[expose] public noncomputable section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

namespace TensorHilbert

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂]

theorem pure_sum_left {α : Type*} (s : Finset α) (f : α → H₁) (b : H₂) :
    pure (∑ i ∈ s,f i) b=∑ i ∈ s,pure (f i) b := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,pure_zero_left]
  | insert a s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,pure_add_left,ih]

theorem pure_sum_right {α : Type*} (s : Finset α) (a : H₁) (f : α → H₂) :
    pure a (∑ i ∈ s,f i)=∑ i ∈ s,pure a (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty,Finset.sum_empty,pure_zero_right]
  | insert b s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,pure_add_right,ih]

end TensorHilbert

namespace FockSpace

theorem drop_apply {X : Type*} {n : ℕ} (j : Fin n) (w : Fin n → X) (i : Fin (n-1)) :
    drop j w i=w ⟨if i.val<j.val then i.val else i.val+1,by
      have := i.isLt
      have := j.isLt
      split_ifs <;> omega⟩ := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
    change w (j.succAbove i)=_
    refine congrArg w (Fin.ext ?_)
    change (j.succAbove i).val=if i.val<j.val then i.val else i.val+1
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt j i h]
      rfl
    · rw [Fin.succAbove_of_le_castSucc j i (not_lt.mp h)]
      rfl

theorem drop_append_left {X : Type*} {n m : ℕ} (f : Fin n → X) (g : Fin m → X) (j : Fin n)
    (h : n+m-1=n-1+m) :
    drop (Fin.castAdd m j) (Fin.append f g)=Fin.append (drop j f) g ∘ Fin.cast h := by
  funext i
  obtain ⟨k,rfl⟩ : ∃ k,i=Fin.cast h.symm k := ⟨Fin.cast h i,rfl⟩
  rw [Function.comp_apply,show Fin.cast h (Fin.cast h.symm k)=k from rfl,drop_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · rw [Fin.append_left,drop_apply]
    refine (congrArg (Fin.append f g) (show _=Fin.castAdd m
      (⟨if a.val<j.val then a.val else a.val+1,by
        have := a.isLt
        have := j.isLt
        split_ifs <;> omega⟩ : Fin n) from Fin.ext rfl)).trans (Fin.append_left _ _ _)
  · refine (congrArg (Fin.append f g) (show _=Fin.natAdd n b from Fin.ext ?_)).trans ?_
    · change (if n-1+b.val<j.val then n-1+b.val else n-1+b.val+1)=n+b.val
      have := j.isLt
      split_ifs <;> omega
    · rw [Fin.append_right,Fin.append_right]

theorem drop_append_right {X : Type*} {n m : ℕ} (f : Fin n → X) (g : Fin m → X) (j : Fin m)
    (h : n+m-1=n+(m-1)) :
    drop (Fin.natAdd n j) (Fin.append f g)=Fin.append f (drop j g) ∘ Fin.cast h := by
  funext i
  obtain ⟨k,rfl⟩ : ∃ k,i=Fin.cast h.symm k := ⟨Fin.cast h i,rfl⟩
  rw [Function.comp_apply,show Fin.cast h (Fin.cast h.symm k)=k from rfl,drop_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) k
  · refine (congrArg (Fin.append f g) (show _=Fin.castAdd m a from Fin.ext ?_)).trans ?_
    · change (if a.val<n+j.val then a.val else a.val+1)=a.val
      have := a.isLt
      split_ifs <;> omega
    · rw [Fin.append_left,Fin.append_left]
  · rw [Fin.append_right,drop_apply]
    refine (congrArg (Fin.append f g) (show _=Fin.natAdd n
      (⟨if b.val<j.val then b.val else b.val+1,by
        have := b.isLt
        have := j.isLt
        split_ifs <;> omega⟩ : Fin m) from Fin.ext ?_)).trans (Fin.append_right _ _ _)
    change (if n+b.val<n+j.val then n+b.val else n+b.val+1)=
      n+(if b.val<j.val then b.val else b.val+1)
    split_ifs <;> omega

theorem monomial_fermion_cons_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k n m : ℕ} (u : Fin k → H) (v : Fin n → H) (x : H) (w : Fin m → H) :
    monomial u (Fin.cons x (Fin.append v w))=
      (-1:ℂ)^n • monomial u (Fin.append v (Fin.cons x w)) := by
  have h : n+m+1=n+(m+1) := Nat.add_assoc n m 1
  let z : Fin (n+m+1) → H := Fin.append v (Fin.cons x w) ∘ Fin.cast h
  let j : Fin (n+m+1) := ⟨n,by omega⟩
  have h₁ : z j=x := by
    change Fin.append v (Fin.cons x w) (Fin.cast h j)=x
    rw [show Fin.cast h j=Fin.natAdd n (0 : Fin (m+1)) from Fin.ext rfl,Fin.append_right,
      Fin.cons_zero]
  have h₂ : z ∘ j.succAbove=Fin.append v w := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Function.comp_apply,Fin.append_left,
        Fin.succAbove_of_castSucc_lt j (Fin.castAdd m a) (show a.val<n from a.isLt)]
      change Fin.append v (Fin.cons x w) (Fin.cast h (Fin.castAdd m a).castSucc)=v a
      rw [show Fin.cast h (Fin.castAdd m a).castSucc=Fin.castAdd (m+1) a from Fin.ext rfl,
        Fin.append_left]
    · rw [Function.comp_apply,Fin.append_right,
        Fin.succAbove_of_le_castSucc j (Fin.natAdd n b) (show n ≤ n+b.val from Nat.le_add_right _ _)]
      change Fin.append v (Fin.cons x w) (Fin.cast h (Fin.natAdd n b).succ)=w b
      rw [show Fin.cast h (Fin.natAdd n b).succ=Fin.natAdd n b.succ from Fin.ext rfl,
        Fin.append_right,Fin.cons_succ]
  have h₃ := monomial_insert_fermion u z j
  rw [h₁,h₂] at h₃
  rw [h₃]
  exact congrArg ((-1:ℂ)^n • ·) (monomial_cast₂ rfl h u (Fin.append v (Fin.cons x w)))

theorem monomial_boson_cons_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l n m : ℕ} (v : Fin n → H) (x : H) (w : Fin m → H) (u : Fin l → H) :
    monomial (Fin.cons x (Fin.append v w)) u=monomial (Fin.append v (Fin.cons x w)) u := by
  have h : n+m+1=n+(m+1) := Nat.add_assoc n m 1
  let z : Fin (n+m+1) → H := Fin.append v (Fin.cons x w) ∘ Fin.cast h
  let j : Fin (n+m+1) := ⟨n,by omega⟩
  have h₁ : z j=x := by
    change Fin.append v (Fin.cons x w) (Fin.cast h j)=x
    rw [show Fin.cast h j=Fin.natAdd n (0 : Fin (m+1)) from Fin.ext rfl,Fin.append_right,
      Fin.cons_zero]
  have h₂ : z ∘ j.succAbove=Fin.append v w := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [Function.comp_apply,Fin.append_left,
        Fin.succAbove_of_castSucc_lt j (Fin.castAdd m a) (show a.val<n from a.isLt)]
      change Fin.append v (Fin.cons x w) (Fin.cast h (Fin.castAdd m a).castSucc)=v a
      rw [show Fin.cast h (Fin.castAdd m a).castSucc=Fin.castAdd (m+1) a from Fin.ext rfl,
        Fin.append_left]
    · rw [Function.comp_apply,Fin.append_right,
        Fin.succAbove_of_le_castSucc j (Fin.natAdd n b) (show n ≤ n+b.val from Nat.le_add_right _ _)]
      change Fin.append v (Fin.cons x w) (Fin.cast h (Fin.natAdd n b).succ)=w b
      rw [show Fin.cast h (Fin.natAdd n b).succ=Fin.natAdd n b.succ from Fin.ext rfl,
        Fin.append_right,Fin.cons_succ]
  have h₃ := monomial_insert_boson z j u
  rw [h₁,h₂] at h₃
  rw [h₃]
  exact monomial_cast₂ h rfl (Fin.append v (Fin.cons x w)) u

def joinMode {X Y : Type*} (p : Mode X) (q : Mode Y) : Mode (X ⊕ Y) :=
  ⟨p.bosons+q.bosons,p.fermions+q.fermions,
    Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson),
    Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)⟩

namespace Diagonalization

section Join

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Submodule ℝ H}
  {h : D →ₗ[ℝ] H} {ι κ : Type*} (E : Diagonalization D h (ι ⊕ κ)) (p : Mode ι) (q : Mode κ)

theorem basisVector_low_left (j : Fin p.bosons) :
    E.basisVector (lowMode (joinMode p q) (Fin.castAdd q.bosons j))=
      E.basisVector (joinMode (lowMode p j) q) := by
  have hb : p.bosons+q.bosons-1=p.bosons-1+q.bosons := by
    have := j.isLt
    omega
  have hf : p.fermions+q.fermions+1=p.fermions+1+q.fermions := by omega
  let U : Fin (p.bosons-1+q.bosons) → H :=
    E.basis ∘ Fin.append (drop j (Sum.inl ∘ p.boson)) (Sum.inr ∘ q.boson)
  let V : Fin (p.fermions+q.fermions+1) → H :=
    E.basis ∘ Fin.cons (Sum.inl (p.boson j))
      (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion))
  have h₁ : E.basisVector (lowMode (joinMode p q) (Fin.castAdd q.bosons j))=
      monomial (U ∘ Fin.cast hb) V := by
    change monomial (E.basis ∘ drop (Fin.castAdd q.bosons j)
        (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)))
      (E.basis ∘ Fin.cons (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)
        (Fin.castAdd q.bosons j))
        (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)))=_
    rw [drop_append_left _ _ j hb,Fin.append_left]
    rfl
  have h₂ : E.basisVector (joinMode (lowMode p j) q)=monomial U (V ∘ Fin.cast hf.symm) := by
    change monomial (E.basis ∘ Fin.append (Sum.inl ∘ drop j p.boson) (Sum.inr ∘ q.boson))
      (E.basis ∘ Fin.append (Sum.inl ∘ Fin.cons (p.boson j) p.fermion) (Sum.inr ∘ q.fermion))=_
    rw [comp_drop,Fin.comp_cons,Fin.append_cons]
    rfl
  rw [h₁,h₂]
  exact monomial_cast₂ hb hf U (V ∘ Fin.cast hf.symm)

theorem basisVector_low_right (j : Fin q.bosons) :
    E.basisVector (lowMode (joinMode p q) (Fin.natAdd p.bosons j))=
      (-1:ℂ)^p.fermions • E.basisVector (joinMode p (lowMode q j)) := by
  have hb : p.bosons+q.bosons-1=p.bosons+(q.bosons-1) := by
    have := j.isLt
    omega
  let U : Fin (p.bosons+(q.bosons-1)) → H :=
    E.basis ∘ Fin.append (Sum.inl ∘ p.boson) (drop j (Sum.inr ∘ q.boson))
  let a : Fin p.fermions → H := E.basis ∘ Sum.inl ∘ p.fermion
  let b : Fin q.fermions → H := E.basis ∘ Sum.inr ∘ q.fermion
  let x : H := E.basis (Sum.inr (q.boson j))
  have h₁ : E.basisVector (lowMode (joinMode p q) (Fin.natAdd p.bosons j))=
      monomial (U ∘ Fin.cast hb) (Fin.cons x (Fin.append a b)) := by
    change monomial (E.basis ∘ drop (Fin.natAdd p.bosons j)
        (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)))
      (E.basis ∘ Fin.cons (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)
        (Fin.natAdd p.bosons j))
        (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)))=_
    rw [drop_append_right _ _ j hb,Fin.append_right,Fin.comp_cons,comp_fin_append]
    rfl
  have h₂ : E.basisVector (joinMode p (lowMode q j))=monomial U (Fin.append a (Fin.cons x b)) := by
    change monomial (E.basis ∘ Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ drop j q.boson))
      (E.basis ∘ Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ Fin.cons (q.boson j) q.fermion))=_
    rw [comp_drop,Fin.comp_cons,comp_fin_append E.basis (Sum.inl ∘ p.fermion),Fin.comp_cons]
  rw [h₁,h₂,monomial_fermion_cons_append]
  exact congrArg ((-1:ℂ)^p.fermions • ·)
    (monomial_cast₂ hb rfl U (Fin.append a (Fin.cons x b)))

theorem basisVector_raise_left (j : Fin p.fermions) :
    E.basisVector (raiseMode (joinMode p q) (Fin.castAdd q.fermions j))=
      E.basisVector (joinMode (raiseMode p j) q) := by
  have hf : p.fermions+q.fermions-1=p.fermions-1+q.fermions := by
    have := j.isLt
    omega
  have hb : p.bosons+q.bosons+1=p.bosons+1+q.bosons := by omega
  let U : Fin (p.fermions-1+q.fermions) → H :=
    E.basis ∘ Fin.append (drop j (Sum.inl ∘ p.fermion)) (Sum.inr ∘ q.fermion)
  let V : Fin (p.bosons+q.bosons+1) → H :=
    E.basis ∘ Fin.cons (Sum.inl (p.fermion j))
      (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson))
  have h₁ : E.basisVector (raiseMode (joinMode p q) (Fin.castAdd q.fermions j))=
      monomial V (U ∘ Fin.cast hf) := by
    change monomial (E.basis ∘ Fin.cons (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)
        (Fin.castAdd q.fermions j)) (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)))
      (E.basis ∘ drop (Fin.castAdd q.fermions j)
        (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)))=_
    rw [drop_append_left _ _ j hf,Fin.append_left]
    rfl
  have h₂ : E.basisVector (joinMode (raiseMode p j) q)=monomial (V ∘ Fin.cast hb.symm) U := by
    change monomial (E.basis ∘ Fin.append (Sum.inl ∘ Fin.cons (p.fermion j) p.boson)
        (Sum.inr ∘ q.boson))
      (E.basis ∘ Fin.append (Sum.inl ∘ drop j p.fermion) (Sum.inr ∘ q.fermion))=_
    rw [comp_drop,Fin.comp_cons,Fin.append_cons]
    rfl
  rw [h₁,h₂]
  exact monomial_cast₂ hb hf (V ∘ Fin.cast hb.symm) U

theorem basisVector_raise_right (j : Fin q.fermions) :
    E.basisVector (raiseMode (joinMode p q) (Fin.natAdd p.fermions j))=
      E.basisVector (joinMode p (raiseMode q j)) := by
  have hf : p.fermions+q.fermions-1=p.fermions+(q.fermions-1) := by
    have := j.isLt
    omega
  let U : Fin (p.fermions+(q.fermions-1)) → H :=
    E.basis ∘ Fin.append (Sum.inl ∘ p.fermion) (drop j (Sum.inr ∘ q.fermion))
  let a : Fin p.bosons → H := E.basis ∘ Sum.inl ∘ p.boson
  let b : Fin q.bosons → H := E.basis ∘ Sum.inr ∘ q.boson
  let x : H := E.basis (Sum.inr (q.fermion j))
  have h₁ : E.basisVector (raiseMode (joinMode p q) (Fin.natAdd p.fermions j))=
      monomial (Fin.cons x (Fin.append a b)) (U ∘ Fin.cast hf) := by
    change monomial (E.basis ∘ Fin.cons (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)
        (Fin.natAdd p.fermions j)) (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson)))
      (E.basis ∘ drop (Fin.natAdd p.fermions j)
        (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion)))=_
    rw [drop_append_right _ _ j hf,Fin.append_right,Fin.comp_cons,comp_fin_append]
    rfl
  have h₂ : E.basisVector (joinMode p (raiseMode q j))=monomial (Fin.append a (Fin.cons x b)) U := by
    change monomial (E.basis ∘ Fin.append (Sum.inl ∘ p.boson)
        (Sum.inr ∘ Fin.cons (q.fermion j) q.boson))
      (E.basis ∘ Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ drop j q.fermion))=_
    rw [comp_drop,Fin.comp_cons,comp_fin_append E.basis (Sum.inl ∘ p.boson),Fin.comp_cons]
  rw [h₁,h₂,monomial_boson_cons_append]
  exact monomial_cast₂ rfl hf (Fin.append a (Fin.cons x b)) U

end Join

section Parity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {D : Submodule ℝ H}
  {h : D →ₗ[ℝ] H} {ι : Type*} (E : Diagonalization D h ι)

theorem parity_action (p : Mode ι) :
    parity H (E.action p)=-((-1:ℂ)^p.fermions • E.action p) := by
  let v : E.block (count p) := ⟨E.basisVector p,E.basisVector_mem p⟩
  have h₁ := congrArg Subtype.val (E.parity_blockOperator (count p) v)
  change parity H (E.blockOperator (count p) v : Fock H)=
    -(E.blockOperator (count p) (E.parityBlock (count p) v) : Fock H) at h₁
  have h₂ : E.parityBlock (count p) v=(-1:ℂ)^p.fermions • v :=
    Subtype.ext (E.parity_basisVector p)
  rw [h₂,map_smul,Submodule.coe_smul,E.blockOperator_basisVector p] at h₁
  exact h₁

end Parity

section Sum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {D₁ : Submodule ℝ E} {D₂ : Submodule ℝ F} {h₁ : D₁ →ₗ[ℝ] E}
  {h₂ : D₂ →ₗ[ℝ] F} {ι κ : Type*}

variable (D₁ D₂) in
def sumDomain : Submodule ℝ (WithLp 2 (E × F)) :=
  (D₁.prod D₂).comap (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap

variable (h₁ h₂) in
def sumMap : sumDomain D₁ D₂ →ₗ[ℝ] WithLp 2 (E × F) where
  toFun x := WithLp.toLp 2 (h₁ ⟨x.val.fst,x.property.1⟩,h₂ ⟨x.val.snd,x.property.2⟩)
  map_add' x y := by
    rw [← WithLp.toLp_add,Prod.mk_add_mk,← map_add,← map_add]
    rfl
  map_smul' c x := by
    rw [RingHom.id_apply,← WithLp.toLp_smul,Prod.smul_mk,← map_smul,← map_smul]
    rfl

def sumFamily (b₁ : ι → E) (b₂ : κ → F) : ι ⊕ κ → WithLp 2 (E × F) :=
  Sum.elim (fun i => inl E F (b₁ i)) fun j => inr E F (b₂ j)

theorem comp_sumFamily_inl (b₁ : ι → E) (b₂ : κ → F) : sumFamily b₁ b₂ ∘ Sum.inl=inl E F ∘ b₁ := rfl

theorem comp_sumFamily_inr (b₁ : ι → E) (b₂ : κ → F) : sumFamily b₁ b₂ ∘ Sum.inr=inr E F ∘ b₂ := rfl

theorem orthonormal_sumFamily {b₁ : ι → E} {b₂ : κ → F} (hb₁ : Orthonormal ℝ b₁)
    (hb₂ : Orthonormal ℝ b₂) : Orthonormal ℝ (sumFamily b₁ b₂) := by
  refine ⟨fun i => ?_,fun i j hij => ?_⟩
  · rcases i with i | i
    · exact ((inl E F).norm_map _).trans (hb₁.1 i)
    · exact ((inr E F).norm_map _).trans (hb₂.1 i)
  · rcases i with i | i <;> rcases j with j | j
    · exact ((inl E F).inner_map_map _ _).trans (hb₁.2 fun h => hij (congrArg Sum.inl h))
    · exact inner_inl_inr _ _
    · exact inner_inr_inl _ _
    · exact ((inr E F).inner_map_map _ _).trans (hb₂.2 fun h => hij (congrArg Sum.inr h))

theorem sumFamily_total [CompleteSpace E] [CompleteSpace F] (b₁ : HilbertBasis ι ℝ E)
    (b₂ : HilbertBasis κ ℝ F) : (Submodule.span ℝ (range (sumFamily b₁ b₂)))ᗮ=⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun z hz => ?_
  have h (i : ι ⊕ κ) : ⟪sumFamily b₁ b₂ i,z⟫_ℝ=0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ (Submodule.subset_span ⟨i,rfl⟩)
  have h₁ : z.fst=0 := by
    refine b₁.repr.injective (lp.ext (funext fun i => ?_))
    rw [map_zero,b₁.repr_apply_apply]
    have hi := h (Sum.inl i)
    rw [WithLp.prod_inner_apply] at hi
    change ⟪b₁ i,z.fst⟫_ℝ+⟪(0:F),z.snd⟫_ℝ=0 at hi
    rwa [inner_zero_left,add_zero] at hi
  have h₂ : z.snd=0 := by
    refine b₂.repr.injective (lp.ext (funext fun j => ?_))
    rw [map_zero,b₂.repr_apply_apply]
    have hj := h (Sum.inr j)
    rw [WithLp.prod_inner_apply] at hj
    change ⟪(0:E),z.fst⟫_ℝ+⟪b₂ j,z.snd⟫_ℝ=0 at hj
    rwa [inner_zero_left,zero_add] at hj
  refine WithLp.ofLp_injective 2 (Prod.ext h₁ h₂)

variable [CompleteSpace E] [CompleteSpace F] (E₁ : Diagonalization D₁ h₁ ι)
  (E₂ : Diagonalization D₂ h₂ κ)

def directSum : Diagonalization (sumDomain D₁ D₂) (sumMap h₁ h₂) (ι ⊕ κ) where
  basis := HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_sumFamily E₁.basis.orthonormal E₂.basis.orthonormal)
    (sumFamily_total E₁.basis E₂.basis)
  weight := Sum.elim E₁.weight E₂.weight
  mem i := by
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
    rcases i with i | i
    · exact ⟨E₁.mem i,D₂.zero_mem⟩
    · exact ⟨D₁.zero_mem,E₂.mem i⟩
  eigen i := by
    have key (i : ι ⊕ κ) (v : WithLp 2 (E × F)) (hv : v ∈ sumDomain D₁ D₂)
        (he : v=sumFamily E₁.basis E₂.basis i) :
        sumMap h₁ h₂ ⟨v,hv⟩=Sum.elim E₁.weight E₂.weight i • v := by
      subst he
      rcases i with i | i
      · change WithLp.toLp 2 (h₁ ⟨E₁.basis i,_⟩,h₂ 0)=
          E₁.weight i • WithLp.toLp 2 (E₁.basis i,(0:F))
        rw [E₁.eigen,map_zero,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
      · change WithLp.toLp 2 (h₁ 0,h₂ ⟨E₂.basis i,_⟩)=
          E₂.weight i • WithLp.toLp 2 ((0:E),E₂.basis i)
        rw [E₂.eigen,map_zero,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
    exact key i _ _ (by rw [HilbertBasis.coe_mkOfOrthogonalEqBot])
  symmetric x y := by
    rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
    exact congrArg₂ (· + ·) (E₁.symmetric ⟨_,x.property.1⟩ ⟨_,y.property.1⟩)
      (E₂.symmetric ⟨_,x.property.2⟩ ⟨_,y.property.2⟩)

theorem directSum_basis : ⇑(E₁.directSum E₂).basis=sumFamily E₁.basis E₂.basis :=
  HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_sumFamily E₁.basis.orthonormal E₂.basis.orthonormal)
    (sumFamily_total E₁.basis E₂.basis)

theorem directSum_weight : (E₁.directSum E₂).weight=Sum.elim E₁.weight E₂.weight := rfl

theorem directSum_basisVector (p : Mode ι) (q : Mode κ) :
    (E₁.directSum E₂).basisVector (joinMode p q)=
      vector (pairMode ⟨p.bosons,p.fermions,E₁.basis ∘ p.boson,E₁.basis ∘ p.fermion⟩
        ⟨q.bosons,q.fermions,E₂.basis ∘ q.boson,E₂.basis ∘ q.fermion⟩) := by
  have h {a b : ℕ} (f : Fin a → ι) (g : Fin b → κ) :
      (E₁.directSum E₂).basis ∘ Fin.append (Sum.inl ∘ f) (Sum.inr ∘ g)=
        Fin.append (inl E F ∘ E₁.basis ∘ f) (inr E F ∘ E₂.basis ∘ g) := by
    rw [comp_fin_append,directSum_basis]
    rfl
  change monomial ((E₁.directSum E₂).basis ∘ Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson))
    ((E₁.directSum E₂).basis ∘ Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion))=_
  rw [h,h]
  rfl

theorem split_basisVector (p : Mode ι) (q : Mode κ) :
    split ((E₁.directSum E₂).basisVector (joinMode p q))=
      TensorHilbert.pure (E₁.basisVector p) (E₂.basisVector q) := by
  rw [directSum_basisVector,split_pairMode]
  rfl

theorem energy_join (p : Mode ι) (q : Mode κ) :
    (E₁.directSum E₂).energy (count (joinMode p q))=
      E₁.energy (count p)+E₂.energy (count q) := by
  rw [energy_count,energy_count,energy_count]
  have h {a b : ℕ} (f : Fin a → ι) (g : Fin b → κ) :
      ∑ i : Fin (a+b),(E₁.directSum E₂).weight
          (Fin.append (Sum.inl ∘ f) (Sum.inr ∘ g) i)^2=
        ∑ i,E₁.weight (f i)^2+∑ i,E₂.weight (g i)^2 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,Function.comp_apply,directSum_weight,
      Sum.elim_inl,Sum.elim_inr]
  change 2*(∑ i : Fin (p.bosons+q.bosons),(E₁.directSum E₂).weight
        (Fin.append (Sum.inl ∘ p.boson) (Sum.inr ∘ q.boson) i)^2+
      ∑ i : Fin (p.fermions+q.fermions),(E₁.directSum E₂).weight
        (Fin.append (Sum.inl ∘ p.fermion) (Sum.inr ∘ q.fermion) i)^2)=_
  rw [h,h]
  ring

theorem split_action (p : Mode ι) (q : Mode κ) :
    split ((E₁.directSum E₂).action (joinMode p q))=
      TensorHilbert.pure (E₁.action p) (E₂.basisVector q)+
        (-1:ℂ)^p.fermions • TensorHilbert.pure (E₁.basisVector p) (E₂.action q) := by
  let G := E₁.directSum E₂
  have h₁ (j : Fin p.bosons) :
      split ((G.weight ((joinMode p q).boson (Fin.castAdd q.bosons j)) : ℂ) •
        G.basisVector (lowMode (joinMode p q) (Fin.castAdd q.bosons j)))=
      TensorHilbert.pure ((E₁.weight (p.boson j) : ℂ) • E₁.basisVector (lowMode p j))
        (E₂.basisVector q) := by
    have hw : (joinMode p q).boson (Fin.castAdd q.bosons j)=Sum.inl (p.boson j) :=
      Fin.append_left _ _ j
    rw [hw,G.basisVector_low_left,map_smul,E₁.split_basisVector E₂,TensorHilbert.pure_smul_left]
    rfl
  have h₂ (j : Fin q.bosons) :
      split ((G.weight ((joinMode p q).boson (Fin.natAdd p.bosons j)) : ℂ) •
        G.basisVector (lowMode (joinMode p q) (Fin.natAdd p.bosons j)))=
      (-1:ℂ)^p.fermions • TensorHilbert.pure (E₁.basisVector p)
        ((E₂.weight (q.boson j) : ℂ) • E₂.basisVector (lowMode q j)) := by
    have hw : (joinMode p q).boson (Fin.natAdd p.bosons j)=Sum.inr (q.boson j) :=
      Fin.append_right _ _ j
    rw [hw,G.basisVector_low_right,map_smul,map_smul,E₁.split_basisVector E₂,TensorHilbert.pure_smul_right,
      smul_comm]
    rfl
  have h₃ (j : Fin p.fermions) :
      split (((-1:ℂ)^((Fin.castAdd q.fermions j : Fin (p.fermions+q.fermions)) : ℕ)*
          (G.weight ((joinMode p q).fermion (Fin.castAdd q.fermions j)) : ℂ)) •
        G.basisVector (raiseMode (joinMode p q) (Fin.castAdd q.fermions j)))=
      TensorHilbert.pure (((-1:ℂ)^(j:ℕ)*(E₁.weight (p.fermion j) : ℂ)) •
        E₁.basisVector (raiseMode p j)) (E₂.basisVector q) := by
    have hw : (joinMode p q).fermion (Fin.castAdd q.fermions j)=Sum.inl (p.fermion j) :=
      Fin.append_left _ _ j
    rw [hw,G.basisVector_raise_left,map_smul,E₁.split_basisVector E₂,TensorHilbert.pure_smul_left]
    rfl
  have h₄ (j : Fin q.fermions) :
      split (((-1:ℂ)^((Fin.natAdd p.fermions j : Fin (p.fermions+q.fermions)) : ℕ)*
          (G.weight ((joinMode p q).fermion (Fin.natAdd p.fermions j)) : ℂ)) •
        G.basisVector (raiseMode (joinMode p q) (Fin.natAdd p.fermions j)))=
      (-1:ℂ)^p.fermions • TensorHilbert.pure (E₁.basisVector p)
        (((-1:ℂ)^(j:ℕ)*(E₂.weight (q.fermion j) : ℂ)) • E₂.basisVector (raiseMode q j)) := by
    have hw : (joinMode p q).fermion (Fin.natAdd p.fermions j)=Sum.inr (q.fermion j) :=
      Fin.append_right _ _ j
    rw [hw,G.basisVector_raise_right,map_smul,E₁.split_basisVector E₂,TensorHilbert.pure_smul_right,
      smul_smul,Fin.val_natAdd,pow_add,mul_assoc]
    rfl
  have hA : G.action (joinMode p q)=(Real.sqrt 2 : ℂ) •
      (∑ j : Fin (p.bosons+q.bosons),(G.weight ((joinMode p q).boson j) : ℂ) •
          G.basisVector (lowMode (joinMode p q) j)+
        ∑ j : Fin (p.fermions+q.fermions),
          ((-1:ℂ)^(j:ℕ)*(G.weight ((joinMode p q).fermion j) : ℂ)) •
            G.basisVector (raiseMode (joinMode p q) j)) := rfl
  change split (G.action (joinMode p q))=_
  rw [hA,Fin.sum_univ_add,Fin.sum_univ_add,map_smul,map_add,map_add,map_add,map_sum,map_sum,
    map_sum,map_sum,Finset.sum_congr rfl fun j _ => h₁ j,Finset.sum_congr rfl fun j _ => h₂ j,
    Finset.sum_congr rfl fun j _ => h₃ j,Finset.sum_congr rfl fun j _ => h₄ j,
    ← Finset.smul_sum,← Finset.smul_sum,← TensorHilbert.pure_sum_left,← TensorHilbert.pure_sum_right,← TensorHilbert.pure_sum_left,
    ← TensorHilbert.pure_sum_right,add_add_add_comm,← TensorHilbert.pure_add_left,← smul_add,← TensorHilbert.pure_add_right,smul_add,
    smul_comm (Real.sqrt 2 : ℂ),← TensorHilbert.pure_smul_left,← TensorHilbert.pure_smul_right]
  rfl

theorem dense_span_join : Dense (Submodule.span ℂ (range fun a : Mode ι × Mode κ =>
    (E₁.directSum E₂).basisVector (joinMode a.1 a.2)) : Set (Fock (WithLp 2 (E × F)))) := by
  have hd := TensorHilbert.dense_span_pure (s:=range E₁.basisVector) (t:=range E₂.basisVector)
    E₁.dense_basisVector E₂.dense_basisVector
  have h := (split (E:=E) (F:=F)).symm.surjective.denseRange.dense_image
    (split (E:=E) (F:=F)).symm.continuous hd
  refine h.mono ?_
  rintro _ ⟨z,hz,rfl⟩
  have hle : Submodule.span ℂ (range fun a : range E₁.basisVector × range E₂.basisVector =>
      TensorHilbert.pure a.1.val a.2.val) ≤
      Submodule.comap (split (E:=E) (F:=F)).symm.toLinearEquiv.toLinearMap
        (Submodule.span ℂ (range fun a : Mode ι × Mode κ =>
          (E₁.directSum E₂).basisVector (joinMode a.1 a.2))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨⟨_,p,rfl⟩,⟨_,q,rfl⟩⟩,rfl⟩
    refine Submodule.subset_span ⟨(p,q),?_⟩
    change (E₁.directSum E₂).basisVector (joinMode p q)=
      split.symm (TensorHilbert.pure (E₁.basisVector p) (E₂.basisVector q))
    rw [← E₁.split_basisVector E₂,split.symm_apply_apply]
  exact hle hz

theorem split_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (S : Fock (WithLp 2 (E × F)) →L[ℂ] G) (T : TensorFock E F →L[ℂ] G)
    (hST : ∀ p q,S ((E₁.directSum E₂).basisVector (joinMode p q))=
      T (TensorHilbert.pure (E₁.basisVector p) (E₂.basisVector q)))
    (ξ : Fock (WithLp 2 (E × F))) : S ξ=T (split ξ) := by
  have h : S=T.comp (split (E:=E) (F:=F)).toLinearIsometry.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext_on (E₁.dense_span_join E₂) ?_
    rintro _ ⟨⟨p,q⟩,rfl⟩
    refine (hST p q).trans ?_
    rw [← E₁.split_basisVector E₂]
    rfl
  exact congrArg (fun R : Fock (WithLp 2 (E × F)) →L[ℂ] G => R ξ) h

end Sum

end Diagonalization

end FockSpace

end Bost.Amenable.HigsonKasparov
