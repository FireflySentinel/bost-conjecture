module

public import Bost.Amenable.HigsonKasparovDeformationTensorReal
public import Bost.Amenable.HigsonKasparovSchrodingerSymmetry
public import Bost.Amenable.HigsonKasparovCliffordSplit
public import Bost.Amenable.HigsonKasparovBlockFock
public import Bost.Amenable.HigsonKasparovFockSplit

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ContDiff TensorProduct

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace Deformation

variable {m k : ℕ}

theorem leftPart_inclRight (w : RealVec k) : leftPart m k (rightCoordinateIncl m k w)=0 :=
  congrArg Prod.fst (rightCoordinateIncl_split (m:=m) w)

theorem rightPart_inclRight (w : RealVec k) : rightPart m k (rightCoordinateIncl m k w)=w :=
  congrArg Prod.snd (rightCoordinateIncl_split (m:=m) w)

theorem inner_inclRight (w : RealVec k) (z : RealVec (m+k)) :
    ⟪rightCoordinateIncl m k w,z⟫_ℝ=⟪w,rightPart m k z⟫_ℝ := by
  conv_lhs => rw [← coordinates_sum z]
  rw [inner_add_right,LinearIsometry.inner_map_map,inner_left_right,zero_add]
  rfl

theorem create_splitRight (w : RealVec k) {g : RealVec m → ℝ} {f : RealVec k → ℝ}
    (hg : Differentiable ℝ g) (hf : Differentiable ℝ f) :
    create (rightCoordinateIncl m k w) (fun z => g (leftPart m k z)*f (rightPart m k z))=
      fun z => g (leftPart m k z)*create w f (rightPart m k z) := by
  funext z
  have h₁ := (hg (leftPart m k z)).hasFDerivAt.comp z (leftPart m k).hasFDerivAt
  have h₂ := (hf (rightPart m k z)).hasFDerivAt.comp z (rightPart m k).hasFDerivAt
  have hd : fderiv ℝ (fun z => g (leftPart m k z)*f (rightPart m k z)) z
      (rightCoordinateIncl m k w)=g (leftPart m k z)*fderiv ℝ f (rightPart m k z) w := by
    have h : HasFDerivAt (fun z => g (leftPart m k z)*f (rightPart m k z))
        (g (leftPart m k z) • (fderiv ℝ f (rightPart m k z)).comp (rightPart m k)+
          f (rightPart m k z) • (fderiv ℝ g (leftPart m k z)).comp (leftPart m k)) z := h₁.mul h₂
    rw [h.fderiv]
    change g (leftPart m k z)*fderiv ℝ f (rightPart m k z)
        (rightPart m k (rightCoordinateIncl m k w))+
      f (rightPart m k z)*fderiv ℝ g (leftPart m k z) (leftPart m k (rightCoordinateIncl m k w))=_
    rw [rightPart_inclRight,leftPart_inclRight,map_zero,mul_zero,add_zero]
  change (⟪rightCoordinateIncl m k w,z⟫_ℝ *(g (leftPart m k z)*f (rightPart m k z))-
      fderiv ℝ (fun z => g (leftPart m k z)*f (rightPart m k z)) z
        (rightCoordinateIncl m k w))/Real.sqrt 2=
    g (leftPart m k z)*((⟪w,rightPart m k z⟫_ℝ *f (rightPart m k z)-
      fderiv ℝ f (rightPart m k z) w)/Real.sqrt 2)
  rw [hd,inner_inclRight]
  ring

theorem bosonFn_eq_foldr : ∀ {l : ℕ} (u : Fin l → RealVec m),
    bosonFn u=(List.ofFn u).foldr create (ground m)
  | 0,_ => rfl
  | l+1,u => by
    rw [bosonFn_succ,bosonFn_eq_foldr (Fin.tail u),List.ofFn_succ,List.foldr_cons]
    rfl

theorem differentiable_foldr_create (l : List (RealVec m)) :
    Differentiable ℝ (l.foldr create (ground m)) := by
  have h : ContDiff ℝ ∞ (l.foldr create (ground m)) := by
    induction l with
    | nil => exact contDiff_hermD _
    | cons a l ih => exact contDiff_create a ih
  exact h.differentiable (by simp)

theorem foldr_create_split (l : List (RealVec m)) (r : List (RealVec k)) :
    (l.map (leftCoordinateIncl m k)++r.map (rightCoordinateIncl m k)).foldr create (ground (m+k))=
      fun z => l.foldr create (ground m) (leftPart m k z)*
        r.foldr create (ground k) (rightPart m k z) := by
  have hr : (r.map (rightCoordinateIncl m k)).foldr create (ground (m+k))=
      fun z => ground m (leftPart m k z)*r.foldr create (ground k) (rightPart m k z) := by
    induction r with
    | nil => exact funext fun z => ground_add m k z
    | cons a r ih =>
      rw [List.map_cons,List.foldr_cons,ih,List.foldr_cons]
      exact create_splitRight a (differentiable_foldr_create (m:=m) [])
        (differentiable_foldr_create r)
  rw [List.foldr_append,hr]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.foldr_cons,ih,List.foldr_cons]
    exact create_split a (differentiable_foldr_create l) (differentiable_foldr_create r)

theorem bosonFn_append {a b : ℕ} (u : Fin a → RealVec m) (v : Fin b → RealVec k)
    (z : RealVec (m+k)) :
    bosonFn (Fin.append (leftCoordinateIncl m k ∘ u) (rightCoordinateIncl m k ∘ v)) z=
      bosonFn u (leftPart m k z)*bosonFn v (rightPart m k z) := by
  rw [bosonFn_eq_foldr,bosonFn_eq_foldr,bosonFn_eq_foldr,List.ofFn_fin_append,
    ← List.map_ofFn,← List.map_ofFn,foldr_create_split]

theorem fermionVector_eq_foldr : ∀ {l : ℕ} (v : Fin l → RealVec m),
    fermionVector v=(List.ofFn v).foldr (fun a x => crv (cplx a) x) (eK ∅)
  | 0,_ => rfl
  | l+1,v => by
    rw [fermionVector_succ,fermionVector_eq_foldr (Fin.tail v),List.ofFn_succ,List.foldr_cons]
    rfl

theorem complexSplit_inclLeft (a : RealVec m) :
    complexSplit (m:=m) (n:=k) (cplx (leftCoordinateIncl m k a))=(cplx a,0) := by
  have h := complexPosition_split (m:=m) (n:=k) 0 (leftCoordinateIncl m k a)
  rw [leftCoordinateIncl_split] at h
  refine h.trans (Prod.ext rfl ?_)
  change complexPosition (realSplit (m:=m) (n:=k) 0).2 0=0
  refine PiLp.ext fun j => ?_
  apply Complex.ext <;> simp [complexPosition,realSplit]

theorem complexSplit_inclRight (b : RealVec k) :
    complexSplit (m:=m) (n:=k) (cplx (rightCoordinateIncl m k b))=(0,cplx b) := by
  have h := complexPosition_split (m:=m) (n:=k) 0 (rightCoordinateIncl m k b)
  rw [rightCoordinateIncl_split] at h
  refine h.trans (Prod.ext ?_ rfl)
  change complexPosition (realSplit (m:=m) (n:=k) 0).1 0=0
  refine PiLp.ext fun j => ?_
  apply Complex.ext <;> simp [complexPosition,realSplit]

theorem foldr_fermion_split (l : List (RealVec m)) (r : List (RealVec k)) :
    (l.map (leftCoordinateIncl m k)++r.map (rightCoordinateIncl m k)).foldr
        (fun a x => crv (cplx a) x) (eK ∅)=
      fockJoin m k (l.foldr (fun a x => crv (cplx a) x) (eK ∅) ⊗ₜ[ℂ]
        r.foldr (fun a x => crv (cplx a) x) (eK ∅)) := by
  have hr : (r.map (rightCoordinateIncl m k)).foldr (fun a x => crv (cplx a) x) (eK ∅)=
      fockJoin m k (eK ∅ ⊗ₜ[ℂ] r.foldr (fun a x => crv (cplx a) x) (eK ∅)) := by
    induction r with
    | nil =>
      rw [List.map_nil,List.foldr_nil,List.foldr_nil,fockJoin_apply,fockIndexJoin_empty]
    | cons b r ih =>
      rw [List.map_cons,List.foldr_cons,ih,List.foldr_cons]
      have h := fockJoin_createVector_right (m:=m) (n:=k) (cplx (rightCoordinateIncl m k b))
        (by rw [complexSplit_inclRight]) (eK ∅) (r.foldr (fun a x => crv (cplx a) x) (eK ∅))
      rw [complexSplit_inclRight] at h
      have hp : spinParity m (eK ∅)=eK ∅ := by
        change par m (eK ∅)=eK ∅
        rw [par_eK,Finset.card_empty,pow_zero,one_smul]
      rw [hp] at h
      exact h
  rw [List.foldr_append,hr]
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.foldr_cons,ih,List.foldr_cons]
    have h := fockJoin_createVector_left (m:=m) (n:=k) (cplx (leftCoordinateIncl m k a))
      (by rw [complexSplit_inclLeft]) (l.foldr (fun a x => crv (cplx a) x) (eK ∅))
      (r.foldr (fun a x => crv (cplx a) x) (eK ∅))
    rw [complexSplit_inclLeft] at h
    exact h

theorem fermionVector_append {a b : ℕ} (u : Fin a → RealVec m) (v : Fin b → RealVec k) :
    fermionVector (Fin.append (leftCoordinateIncl m k ∘ u) (rightCoordinateIncl m k ∘ v))=
      fockJoin m k (fermionVector u ⊗ₜ[ℂ] fermionVector v) := by
  rw [fermionVector_eq_foldr,fermionVector_eq_foldr u,fermionVector_eq_foldr v,
    List.ofFn_fin_append,← List.map_ofFn,← List.map_ofFn,foldr_fermion_split]

end Bost.Amenable.HigsonKasparov.Schrodinger
