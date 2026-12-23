module

public import Bost.Amenable.HigsonKasparovSchrodingerDirac

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace (drop)

variable {m n : ℕ}

theorem leftPart_incl (w : RealVec m) : leftPart m n (leftCoordinateIncl m n w)=w :=
  congrArg Prod.fst (leftCoordinateIncl_split (n:=n) w)

theorem rightPart_incl (w : RealVec m) : rightPart m n (leftCoordinateIncl m n w)=0 :=
  congrArg Prod.snd (leftCoordinateIncl_split (n:=n) w)

theorem inner_incl (w : RealVec m) (z : RealVec (m+n)) :
    ⟪leftCoordinateIncl m n w,z⟫_ℝ=⟪w,leftPart m n z⟫_ℝ := by
  conv_lhs => rw [← coordinates_sum z]
  rw [inner_add_right,LinearIsometry.inner_map_map,
    real_inner_comm (rightCoordinateIncl m n (realSplit z).2),inner_left_right,add_zero]
  rfl

theorem create_split (w : RealVec m) {g : RealVec m → ℝ} {k : RealVec n → ℝ}
    (hg : Differentiable ℝ g) (hk : Differentiable ℝ k) :
    create (leftCoordinateIncl m n w) (fun z => g (leftPart m n z)*k (rightPart m n z))=
      fun z => create w g (leftPart m n z)*k (rightPart m n z) := by
  funext z
  have h₁ := (hg (leftPart m n z)).hasFDerivAt.comp z (leftPart m n).hasFDerivAt
  have h₂ := (hk (rightPart m n z)).hasFDerivAt.comp z (rightPart m n).hasFDerivAt
  have hd : fderiv ℝ (fun z => g (leftPart m n z)*k (rightPart m n z)) z
      (leftCoordinateIncl m n w)=fderiv ℝ g (leftPart m n z) w*k (rightPart m n z) := by
    have h : HasFDerivAt (fun z => g (leftPart m n z)*k (rightPart m n z))
        (g (leftPart m n z) • (fderiv ℝ k (rightPart m n z)).comp (rightPart m n)+
          k (rightPart m n z) • (fderiv ℝ g (leftPart m n z)).comp (leftPart m n)) z := h₁.mul h₂
    rw [h.fderiv]
    change g (leftPart m n z)*fderiv ℝ k (rightPart m n z)
        (rightPart m n (leftCoordinateIncl m n w))+
      k (rightPart m n z)*fderiv ℝ g (leftPart m n z) (leftPart m n (leftCoordinateIncl m n w))=_
    rw [rightPart_incl,leftPart_incl,map_zero,mul_zero,zero_add,mul_comm]
  change (⟪leftCoordinateIncl m n w,z⟫_ℝ*(g (leftPart m n z)*k (rightPart m n z))-
      fderiv ℝ (fun z => g (leftPart m n z)*k (rightPart m n z)) z
        (leftCoordinateIncl m n w))/Real.sqrt 2=
    (⟪w,leftPart m n z⟫_ℝ*g (leftPart m n z)-fderiv ℝ g (leftPart m n z) w)/Real.sqrt 2*
      k (rightPart m n z)
  rw [hd,inner_incl]
  ring

theorem bosonFn_split : ∀ {k : ℕ} (u : Fin k → RealVec m),
    bosonFn (leftCoordinateIncl m n ∘ u)=
      fun z => bosonFn u (leftPart m n z)*ground n (rightPart m n z)
  | 0,_ => funext fun z => ground_add m n z
  | k+1,u => by
    have ht : Fin.tail (leftCoordinateIncl m n ∘ u)=leftCoordinateIncl m n ∘ Fin.tail u := rfl
    rw [bosonFn_succ,ht,bosonFn_split (Fin.tail u),bosonFn_succ u]
    exact create_split (u 0) (differentiable_bosonFn _)
      ((contDiff_hermD _).differentiable (by simp))

def fermionPush (m n : ℕ) : Bost.Amenable.Fock m →ₗ[ℂ] Bost.Amenable.Fock (m+n) :=
  (fb m).constr ℂ fun K => eK (K.map (Fin.castAddEmb n))

theorem fermionPush_eK (K : Finset (Fin m)) :
    fermionPush m n (eK K)=eK (K.map (Fin.castAddEmb n)) := by
  rw [← fb_apply,fermionPush,Module.Basis.constr_basis]

theorem sgn_map_castAdd (K : Finset (Fin m)) (a : Fin m) :
    sgn (K.map (Fin.castAddEmb n)) (Fin.castAdd n a)=sgn K a := by
  have h : (K.map (Fin.castAddEmb n)).filter (· < Fin.castAdd n a)=
      (K.filter (· < a)).map (Fin.castAddEmb n) := by
    rw [Finset.filter_map]
    exact congrArg (Finset.map _) (Finset.filter_congr fun x _ => Iff.rfl)
  rw [sgn,sgn,h,Finset.card_map]

theorem incl_unit (a : Fin m) :
    leftCoordinateIncl m n (unit a)=unit (Fin.castAdd n a) := by
  have h₁ (i : Fin m) : leftCoordinateIncl m n (unit a) (Fin.castAdd n i)=unit a i :=
    congrArg (fun p : RealVec m × RealVec n => p.1 i) (leftCoordinateIncl_split (n:=n) (unit a))
  have h₂ (i : Fin n) : leftCoordinateIncl m n (unit a) (Fin.natAdd m i)=0 :=
    congrArg (fun p : RealVec m × RealVec n => p.2 i) (leftCoordinateIncl_split (n:=n) (unit a))
  ext j
  induction j using Fin.addCases with
  | left i =>
    rw [h₁]
    simp [unit,Fin.castAdd_inj]
  | right i =>
    have hne : Fin.natAdd m i ≠ Fin.castAdd n a := fun h => by
      have := congrArg Fin.val h
      have := a.isLt
      simp at *
      omega
    rw [h₂]
    simp [unit,hne]

theorem fermionPush_cr (a : Fin m) (x : Bost.Amenable.Fock m) :
    fermionPush m n (cr a x)=cr (Fin.castAdd n a) (fermionPush m n x) := by
  have h : fermionPush m n ∘ₗ cr a=cr (Fin.castAdd n a) ∘ₗ fermionPush m n := by
    refine (fb m).ext fun K => ?_
    rw [fb_apply,LinearMap.comp_apply,LinearMap.comp_apply,fermionPush_eK,cr_eK,cr_eK]
    have hm : Fin.castAdd n a ∈ K.map (Fin.castAddEmb n) ↔ a ∈ K :=
      Finset.mem_map' (Fin.castAddEmb n)
    by_cases ha : a ∈ K
    · rw [ite_eq_left ha,ite_eq_left (hm.mpr ha),map_zero]
    · rw [ite_eq_right ha,ite_eq_right (mt hm.mp ha),map_smul,fermionPush_eK,sgn_map_castAdd,
        Finset.map_insert]
      rfl
  exact LinearMap.congr_fun h x

theorem fermionPush_crv (w : RealVec m) (x : Bost.Amenable.Fock m) :
    fermionPush m n (crv (cplx w) x)=
      crv (cplx (leftCoordinateIncl m n w)) (fermionPush m n x) := by
  have h₁ : (fermionPush m n).restrictScalars ℝ ∘ₗ
      (LinearMap.applyₗ x).restrictScalars ℝ ∘ₗ createFermion m=
      (LinearMap.applyₗ (fermionPush m n x)).restrictScalars ℝ ∘ₗ createFermion (m+n) ∘ₗ
        (leftCoordinateIncl m n).toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.ext fun a => ?_
    have hb : (EuclideanSpace.basisFun (Fin m) ℝ).toBasis a=unit a := by
      rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
      rfl
    rw [hb]
    change fermionPush m n (crv (cplx (unit a)) x)=
      crv (cplx (leftCoordinateIncl m n (unit a))) (fermionPush m n x)
    rw [incl_unit,cplx_unit,cplx_unit,crv_single,crv_single,fermionPush_cr]
  exact LinearMap.congr_fun h₁ w

theorem fermionVector_incl : ∀ {l : ℕ} (v : Fin l → RealVec m),
    fermionVector (leftCoordinateIncl m n ∘ v)=fermionPush m n (fermionVector v)
  | 0,_ => by
    rw [fermionVector,fermionVector,fermionPush_eK,Finset.map_empty]
  | l+1,v => by
    have ht : Fin.tail (leftCoordinateIncl m n ∘ v)=leftCoordinateIncl m n ∘ Fin.tail v := rfl
    rw [fermionVector_succ,ht,fermionVector_incl (Fin.tail v),fermionVector_succ v,fermionPush_crv]
    rfl

end Bost.Amenable.HigsonKasparov.Schrodinger
