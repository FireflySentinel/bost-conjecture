module

public import Bost.Amenable.HigsonKasparovSchrodingerDirac

@[expose] public noncomputable section

open Set Filter
open scoped InnerProductSpace ContDiff

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace (drop)

variable {m : ℕ}

variable (U : RealVec m ≃ₗᵢ[ℝ] RealVec m)

theorem ground_rotate (x : RealVec m) : ground m (U.symm x)=ground m x := by
  rw [ground_eq,ground_eq,U.symm.norm_map]

theorem create_rotate (w : RealVec m) (g : RealVec m → ℝ) :
    create (U w) (fun x => g (U.symm x))=fun x => create w g (U.symm x) := by
  funext x
  have hd : fderiv ℝ (fun x => g (U.symm x)) x (U w)=fderiv ℝ g (U.symm x) w := by
    have h := U.symm.toContinuousLinearEquiv.comp_right_fderiv (f:=g) (x:=x)
    change fderiv ℝ (g ∘ U.symm.toContinuousLinearEquiv) x (U w)=_
    rw [h]
    change fderiv ℝ g (U.symm x) (U.symm (U w))=_
    rw [U.symm_apply_apply]
  change (⟪U w,x⟫_ℝ*g (U.symm x)-fderiv ℝ (fun x => g (U.symm x)) x (U w))/Real.sqrt 2=
    (⟪w,U.symm x⟫_ℝ*g (U.symm x)-fderiv ℝ g (U.symm x) w)/Real.sqrt 2
  rw [hd,U.inner_map_eq_flip]

theorem bosonFn_rotate : ∀ {k : ℕ} (u : Fin k → RealVec m),
    bosonFn (U ∘ u)=fun x => bosonFn u (U.symm x)
  | 0,_ => funext fun x => (ground_rotate U x).symm
  | k+1,u => by
    have ht : Fin.tail (U ∘ u)=U ∘ Fin.tail u := rfl
    rw [bosonFn_succ,ht,bosonFn_rotate (Fin.tail u),bosonFn_succ u]
    exact create_rotate U (u 0) _

theorem diracDiff_const_smul (h : RealVec m →ₗ[ℝ] RealVec m) (α : ℝ) (c : ℂ)
    (G : RealVec m → Bost.Amenable.Fock m) (x : RealVec m) :
    diracDiff h α (fun y => c • G y) x=c • diracDiff h α G x := by
  have hd : fderiv ℝ (fun y => c • G y) x=c • fderiv ℝ G x := congrFun (fderiv_const_smul_field c) x
  unfold diracDiff
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd]
  change (((x i : ℝ) : ℂ)) • (crv (cplx (h (unit i))) (c • G x)+anv (cplx (h (unit i))) (c • G x))+
    (α:ℂ) • (crv (cplx (h (unit i))) (c • fderiv ℝ G x (unit i))-
      anv (cplx (h (unit i))) (c • fderiv ℝ G x (unit i)))=_
  simp only [map_smul]
  module

end Bost.Amenable.HigsonKasparov.Schrodinger
