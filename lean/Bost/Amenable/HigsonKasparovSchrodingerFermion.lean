module

public import Bost.Amenable.HigsonKasparovSchrodingerHermite
public import Bost.Amenable.HigsonKasparovBottDirac

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace (drop)

variable {m : ℕ}

def cplx (w : RealVec m) : Vec m := complexPosition 0 w

theorem cplx_add (a b : RealVec m) : cplx (a+b)=cplx a+cplx b := by
  ext j
  apply Complex.ext <;> simp [cplx,complexPosition]

theorem cplx_smul (c : ℝ) (a : RealVec m) : cplx (c • a)=(c:ℂ) • cplx a := by
  ext j
  apply Complex.ext <;> simp [cplx,complexPosition]

theorem cplx_unit (a : Fin m) : cplx (unit a)=EuclideanSpace.single a (1:ℂ) := by
  ext j
  apply Complex.ext <;> by_cases h : j=a <;> simp [cplx,complexPosition,unit,h]

theorem inner_cplx (a b : RealVec m) : ⟪cplx a,cplx b⟫_ℂ=((⟪a,b⟫_ℝ : ℝ) : ℂ) := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply,RCLike.inner_apply]
  apply Complex.ext <;> simp [cplx,complexPosition]

def createFermion (m : ℕ) : RealVec m →ₗ[ℝ] Module.End ℂ (Bost.Amenable.Fock m) where
  toFun w := crv (cplx w)
  map_add' a b := by rw [cplx_add,map_add]
  map_smul' c a := by
    rw [cplx_smul,map_smul,RingHom.id_apply,Complex.coe_smul]

def fermionVector : ∀ {l : ℕ},(Fin l → RealVec m) → Bost.Amenable.Fock m
  | 0,_ => eK ∅
  | _+1,v => crv (cplx (v 0)) (fermionVector (Fin.tail v))

theorem fermionVector_cons {l : ℕ} (a : RealVec m) (v : Fin l → RealVec m) :
    fermionVector (Fin.cons a v)=crv (cplx a) (fermionVector v) := rfl

theorem crv_fermionVector_mem : ∀ {l : ℕ} (v : Fin l → RealVec m) (j : Fin l),
    crv (cplx (v j)) (fermionVector v)=0
  | 0,_,j => j.elim0
  | l+1,v,j => by
    cases j using Fin.cases with
    | zero =>
      rw [fermionVector,← Module.End.mul_apply,crv_sq,LinearMap.zero_apply]
    | succ j =>
      have h := crv_fermionVector_mem (Fin.tail v) j
      change crv (cplx (Fin.tail v j)) (crv (cplx (v 0)) (fermionVector (Fin.tail v)))=0
      rw [crv_anticomm,h,map_zero,neg_zero]

theorem fermionVector_succ {l : ℕ} (v : Fin (l+1) → RealVec m) :
    fermionVector v=crv (cplx (v 0)) (fermionVector (Fin.tail v)) := rfl

theorem fermionVector_update_add : ∀ {l : ℕ} (v : Fin l → RealVec m) (i : Fin l)
    (a b : RealVec m),fermionVector (Function.update v i (a+b))=
      fermionVector (Function.update v i a)+fermionVector (Function.update v i b)
  | 0,_,i,_,_ => i.elim0
  | l+1,v,i,a,b => by
    cases i using Fin.cases with
    | zero =>
      rw [fermionVector_succ,fermionVector_succ (Function.update v 0 a),
        fermionVector_succ (Function.update v 0 b),Function.update_self,Function.update_self,
        Function.update_self,Fin.tail_update_zero,Fin.tail_update_zero,Fin.tail_update_zero,cplx_add,
        map_add,LinearMap.add_apply]
    | succ i =>
      rw [fermionVector_succ,fermionVector_succ (Function.update v i.succ a),
        fermionVector_succ (Function.update v i.succ b),
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,Fin.tail_update_succ,
        Fin.tail_update_succ,fermionVector_update_add (Fin.tail v) i a b,map_add]

theorem fermionVector_update_smul : ∀ {l : ℕ} (v : Fin l → RealVec m) (i : Fin l) (c : ℝ)
    (a : RealVec m),fermionVector (Function.update v i (c • a))=
      c • fermionVector (Function.update v i a)
  | 0,_,i,_,_ => i.elim0
  | l+1,v,i,c,a => by
    cases i using Fin.cases with
    | zero =>
      rw [fermionVector_succ,fermionVector_succ (Function.update v 0 a),Function.update_self,
        Function.update_self,Fin.tail_update_zero,Fin.tail_update_zero,cplx_smul,map_smul,
        LinearMap.smul_apply,Complex.coe_smul]
    | succ i =>
      rw [fermionVector_succ,fermionVector_succ (Function.update v i.succ a),
        Function.update_of_ne (Fin.succ_ne_zero i).symm,
        Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,Fin.tail_update_succ,
        fermionVector_update_smul (Fin.tail v) i c a]
      exact LinearMap.map_smul_of_tower _ _ _

def fermionAlternating (m : ℕ) (l : ℕ) :
    RealVec m [⋀^Fin l]→ₗ[ℝ] Bost.Amenable.Fock m where
  toFun v := fermionVector v
  map_update_add' := by
    intro inst v i a b
    have h : inst=instDecidableEqFin l := Subsingleton.elim _ _
    subst h
    exact fermionVector_update_add v i a b
  map_update_smul' := by
    intro inst v i c a
    have h : inst=instDecidableEqFin l := Subsingleton.elim _ _
    subst h
    exact fermionVector_update_smul v i c a
  map_eq_zero_of_eq' := by
    intro v i j hv hij
    induction l with
    | zero => exact i.elim0
    | succ l ih =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j =>
          have h := crv_fermionVector_mem (Fin.tail v) j
          change crv (cplx (v 0)) (fermionVector (Fin.tail v))=0
          rw [hv]
          exact h
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          have h := crv_fermionVector_mem (Fin.tail v) i
          change crv (cplx (v 0)) (fermionVector (Fin.tail v))=0
          rw [← hv]
          exact h
        | succ j =>
          have h := ih (Fin.tail v) i j hv fun h => hij (congrArg Fin.succ h)
          change crv (cplx (v 0)) (fermionVector (Fin.tail v))=0
          rw [h,map_zero]

theorem fermionVector_strictMono : ∀ {l : ℕ} (g : Fin l → Fin m),StrictMono g →
    fermionVector (unit ∘ g)=eK (Finset.univ.image g)
  | 0,g,_ => by
    rw [fermionVector,Finset.univ_eq_empty,Finset.image_empty]
  | l+1,g,hg => by
    have ht : Fin.tail (unit ∘ g)=unit ∘ Fin.tail g := rfl
    have hm : StrictMono (Fin.tail g) := fun a b h => hg (Fin.succ_lt_succ_iff.mpr h)
    have hlt : ∀ x ∈ Finset.univ.image (Fin.tail g),g 0<x := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact hg (Fin.succ_pos i)
    have hi : Finset.univ.image g=insert (g 0) (Finset.univ.image (Fin.tail g)) := by
      rw [Fin.univ_succ,Finset.cons_eq_insert,Finset.image_insert,Finset.map_eq_image,
        Finset.image_image]
      rfl
    rw [fermionVector,ht,fermionVector_strictMono (Fin.tail g) hm,hi,eK_insert hlt]
    change crv (cplx (unit (g 0))) _=_
    rw [cplx_unit,crv_single]

theorem drop_zero_eq {X : Type*} {n : ℕ} (u : Fin (n+1) → X) : drop 0 u=Fin.tail u := by
  funext i
  exact congrArg u (Fin.zero_succAbove i)

theorem drop_succ_eq {X : Type*} {n : ℕ} (u : Fin (n+2) → X) (j : Fin (n+1)) :
    drop j.succ u=Fin.cons (u 0) (drop j (Fin.tail u)) := by
  have h := FockSpace.cons_succ_succAbove (u 0) (Fin.tail u) j
  rwa [Fin.cons_self_tail] at h

theorem anv_fermionVector : ∀ {l : ℕ} (w : RealVec m) (v : Fin l → RealVec m),
    anv (cplx w) (fermionVector v)=
      ∑ j : Fin l,((-1:ℂ)^(j:ℕ)*((⟪w,v j⟫_ℝ : ℝ) : ℂ)) • fermionVector (drop j v)
  | 0,w,v => by
    rw [fermionVector,anv_eK_empty,Finset.univ_eq_empty,Finset.sum_empty]
  | l+1,w,v => by
    rw [fermionVector,anv_crv_apply,inner_cplx,anv_fermionVector w (Fin.tail v),map_sum,
      Fin.sum_univ_succ,sub_eq_add_neg,← Finset.sum_neg_distrib]
    congr 1
    · rw [Fin.val_zero,pow_zero,one_mul,drop_zero_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    match l, v, j with
    | n+1, v, j =>
      rw [map_smul,drop_succ_eq,fermionVector_cons,← neg_smul,Fin.val_succ,pow_succ,mul_neg_one,
        neg_mul]
      rfl

end Bost.Amenable.HigsonKasparov.Schrodinger
