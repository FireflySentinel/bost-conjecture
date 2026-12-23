module

public import Bost.Amenable.HigsonKasparovSchrodingerSymmetry
public import Bost.Amenable.HigsonKasparovCoherent
public import Bost.Amenable.HigsonKasparovGaussianHermite
public import Bost.Amenable.HigsonKasparovDeformationAffineField

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace

namespace Bost.Amenable.HigsonKasparov

open Deformation FockSpace Schrodinger

variable {m : ℕ}

theorem bosonForm_modes_const (n : Fin m → ℕ) (a : RealVec m) :
    bosonForm (unit ∘ modes n) (fun _ => a)=
      ((∑ i,n i).factorial : ℝ)*∏ i,(a i)^(n i) := by
  have hp (j : Fin (∑ i,n i)) : ⟪unit (modes n j),a⟫_ℝ=a (modes n j) := inner_unit _ _
  have h (σ : Equiv.Perm (Fin (∑ i,n i))) :
      ∏ j,pairing (unit ∘ modes n) (fun _ => a) (σ j) j=∏ i,(a i)^(n i) := by
    change ∏ j,⟪unit (modes n (σ j)),a⟫_ℝ=_
    simp only [hp]
    rw [Equiv.prod_comp σ fun j => a (modes n j)]
    unfold modes
    rw [Equiv.prod_comp finSigmaFinEquiv.symm fun s : (i : Fin m) × Fin (n i) => a s.1,
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ∏ _y : Fin (n i),a i=(a i)^(n i)
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [bosonForm,Matrix.permanent]
  simp only [h]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem inner_fockVector_zero_monomial (K : Finset (Fin m)) {l : ℕ} (v : Fin l → RealVec m) :
    ⟪fockVector (0,K),monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ=(fermionVector v) K := by
  rw [← (schrodinger m).inner_map_map,schrodinger_fockVector,PiLp.inner_apply,
    Finset.sum_eq_single K]
  · have h : ⇑((schrodinger m (monomial (Fin.elim0 : Fin 0 → RealVec m) v)) K)=ᵐ[volume]
        fun x => (ground m x : ℂ)*(fermionVector v) K := schrodinger_monomial _ v K
    have he : (schrodinger m (monomial (Fin.elim0 : Fin 0 → RealVec m) v)) K=
        (fermionVector v) K • hermDLp (0 : Fin m → ℕ) := by
      refine Lp.ext ?_
      filter_upwards [h,(memLp_hermD (0 : Fin m → ℕ)).coeFn_toLp,
        Lp.coeFn_smul ((fermionVector v) K) (hermDLp (0 : Fin m → ℕ))] with x h₁ h₂ h₃
      rw [h₁,h₃,Pi.smul_apply,smul_eq_mul,mul_comm]
      exact congrArg ((fermionVector v) K*·) h₂.symm
    rw [targetVector_apply,ite_eq_left rfl,he,inner_smul_right,
      orthonormal_iff_ite.mp (orthonormal_hermDLp (d:=m)),ite_eq_left rfl,mul_one]
  · intro j _ hj
    rw [targetVector_apply,ite_eq_right hj,inner_zero_left]
  · exact fun h => absurd (Finset.mem_univ K) h

theorem inner_fockVector_coherent (p : Index m) (a : RealVec m) {l : ℕ}
    (v : Fin l → RealVec m) :
    ⟪fockVector p,coherent a v⟫_ℂ=
      ((hermNorm 0^m*hermiteMoment p.1 a : ℝ) : ℂ)*(fermionVector v) p.2 := by
  rw [← inner_fockVector_zero_monomial p.2 v]
  have hf : ⟪fockVector (0,p.2),monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ=
      ⟪(((weightFactorial (0 : Fin m → ℕ))⁻¹ : ℝ) : ℂ) •
        monomial (unit ∘ modes (0 : Fin m → ℕ)) (unit ∘ p.2.orderEmbOfFin rfl),
        monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ := rfl
  have hterm (n : ℕ) (h : ¬(n=∑ i,p.1 i ∧ l=p.2.card)) :
      ⟪fockVector p,coherentTerm a v n⟫_ℂ=0 := by
    rw [fockVector,coherentTerm,inner_smul_left,inner_smul_right,inner_monomial_ne _ _ _ _ h,
      mul_zero,mul_zero]
  rw [coherent,inner_smul_right]
  change _*(innerSL ℂ (fockVector p)) (∑' n,coherentTerm a v n)=_
  rw [(innerSL ℂ (fockVector p)).map_tsum (summable_coherentTerm a v)]
  change _*(∑' n,⟪fockVector p,coherentTerm a v n⟫_ℂ)=_
  rw [tsum_eq_single (∑ i,p.1 i) fun n hn => hterm n fun h => hn h.1]
  by_cases hl : l=p.2.card
  swap
  · have h₀ : ⟪fockVector (0,p.2),monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ=0 := by
      rw [fockVector,inner_smul_left,inner_monomial_ne _ _ _ _ (fun h => hl h.2),mul_zero]
    rw [h₀,mul_zero,fockVector,coherentTerm,inner_smul_left,inner_smul_right,
      inner_monomial_ne _ _ _ _ (fun h => hl h.2),mul_zero,mul_zero,mul_zero]
  subst hl
  have hz : ⟪fockVector (0,p.2),monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ=
      ((fermionForm (unit ∘ p.2.orderEmbOfFin rfl) v : ℝ) : ℂ) := by
    have hm : ∑ i : Fin m,(0 : Fin m → ℕ) i=0 := by simp
    have hw : weightFactorial (0 : Fin m → ℕ)=1 := by simp [weightFactorial]
    have key : ∀ (N : ℕ) (hN : N=0) (u : Fin N → RealVec m),
        ⟪monomial u (unit ∘ p.2.orderEmbOfFin rfl),
          monomial (Fin.elim0 : Fin 0 → RealVec m) v⟫_ℂ=
          ((fermionForm (unit ∘ p.2.orderEmbOfFin rfl) v : ℝ) : ℂ) := by
      rintro N rfl u
      rw [inner_monomial,show u=Fin.elim0 from funext fun i => i.elim0]
      have hb : bosonForm (Fin.elim0 : Fin 0 → RealVec m) Fin.elim0=1 := by
        rw [bosonForm,Matrix.permanent]
        simp
      rw [hb,one_mul]
    rw [hf,inner_smul_left,key _ hm,hw,inv_one,Complex.ofReal_one,map_one,one_mul]
  rw [hz,fockVector,coherentTerm,inner_smul_left,inner_smul_right,inner_monomial,
    bosonForm_modes_const,Complex.conj_ofReal]
  have hc : Real.exp (-(‖a‖^2/4))*((weightFactorial p.1)⁻¹*
      (coherentCoefficient (∑ i,p.1 i)*(((∑ i,p.1 i).factorial : ℝ)*∏ i,(a i)^(p.1 i))))=
      hermNorm 0^m*hermiteMoment p.1 a := by
    have hn (k : ℕ) : hermNorm k*Real.sqrt Real.pi*hermNorm 0=
        (Real.sqrt (k.factorial : ℝ))⁻¹*(Real.sqrt 2^k)⁻¹ := by
      have h₂ : Real.sqrt (2^k : ℝ)=Real.sqrt 2^k := by
        refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
        rw [← pow_mul,mul_comm,pow_mul,Real.sq_sqrt zero_le_two]
      have hs : Real.sqrt (Real.sqrt Real.pi)*Real.sqrt (Real.sqrt Real.pi)=Real.sqrt Real.pi :=
        Real.mul_self_sqrt (Real.sqrt_nonneg _)
      have h0 : hermNorm 0=(Real.sqrt (Real.sqrt Real.pi))⁻¹ := by simp [hermNorm]
      have hk : hermNorm k=(Real.sqrt 2^k*Real.sqrt (k.factorial : ℝ)*
          Real.sqrt (Real.sqrt Real.pi))⁻¹ := by
        rw [hermNorm,Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),h₂]
      have h₁ : Real.sqrt (Real.sqrt Real.pi) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (Real.sqrt_pos.mpr Real.pi_pos)
      have h₃ : Real.sqrt (k.factorial : ℝ) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (by exact_mod_cast k.factorial_pos)
      have h₄ : Real.sqrt 2^k ≠ 0 := pow_ne_zero _ (Real.sqrt_ne_zero'.mpr two_pos)
      rw [hk,h0]
      nth_rw 2 [← hs]
      field_simp
    have hprod : hermNorm 0^m*∏ i,hermNorm (p.1 i)*(a i)^(p.1 i)*Real.sqrt Real.pi=
        (∏ i,(Real.sqrt ((p.1 i).factorial : ℝ))⁻¹)*(∏ i,(Real.sqrt 2^(p.1 i))⁻¹)*
          ∏ i,(a i)^(p.1 i) := by
      rw [show hermNorm 0^m=∏ _i : Fin m,hermNorm 0 by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin],← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hn]
      ring
    have hw : (weightFactorial p.1)⁻¹=∏ i,(Real.sqrt ((p.1 i).factorial : ℝ))⁻¹ := by
      rw [Finset.prod_inv_distrib,weightFactorial,Nat.cast_prod]
      exact congrArg _ (Real.sqrt_prod _ fun i _ => by positivity)
    have h2 : (∏ i,(Real.sqrt 2^(p.1 i))⁻¹)=(Real.sqrt 2^(∑ i,p.1 i))⁻¹ := by
      rw [Finset.prod_inv_distrib,Finset.prod_pow_eq_pow_sum]
    have hcc : coherentCoefficient (∑ i,p.1 i)*((∑ i,p.1 i).factorial : ℝ)=
        (Real.sqrt 2^(∑ i,p.1 i))⁻¹ := by
      have h₁ : ((∑ i,p.1 i).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (∑ i,p.1 i).factorial_ne_zero
      rw [coherentCoefficient,mul_inv,mul_comm,← mul_assoc,mul_inv_cancel₀ h₁,one_mul]
    rw [hermiteMoment,show hermNorm 0^m*(Real.exp (-(‖a‖^2/4))*
        ∏ i,hermNorm (p.1 i)*(a i)^(p.1 i)*Real.sqrt Real.pi)=
      Real.exp (-(‖a‖^2/4))*(hermNorm 0^m*
        ∏ i,hermNorm (p.1 i)*(a i)^(p.1 i)*Real.sqrt Real.pi) by ring,hprod,← hw,h2,← hcc]
    ring
  rw [← hc]
  push_cast
  ring

theorem schrodinger_coherent (a : RealVec m) {l : ℕ} (v : Fin l → RealVec m)
    (K : Finset (Fin m)) :
    (schrodinger m (coherent a v)) K=
      (fermionVector v) K • ((hermNorm 0^m : ℝ) : ℂ) •
        translatedGaussian (E:=RealVec m) (1/2) (by norm_num) a := by
  refine (hermBasis m).repr.injective (lp.ext (funext fun β => ?_))
  have hβ : hermBasis m β=hermDLp β := congrFun coe_hermBasis β
  rw [(hermBasis m).repr_apply_apply,(hermBasis m).repr_apply_apply,hβ,inner_smul_right,
    inner_smul_right,inner_hermDLp_translatedGaussian]
  have h : ⟪targetVector (β,K),schrodinger m (coherent a v)⟫_ℂ=
      ⟪hermDLp β,(schrodinger m (coherent a v)) K⟫_ℂ := by
    rw [PiLp.inner_apply,Finset.sum_eq_single K]
    · rw [targetVector_apply,ite_eq_left rfl]
    · intro j _ hj
      rw [targetVector_apply,ite_eq_right hj,inner_zero_left]
    · exact fun h => absurd (Finset.mem_univ K) h
  rw [← h,← schrodinger_fockVector,(schrodinger m).inner_map_map,inner_fockVector_coherent,
    Complex.ofReal_mul]
  ring

theorem shiftOp_translatedGaussian (a b : RealVec m) :
    shiftOp (-b) (translatedGaussian (E:=RealVec m) (1/2) (by norm_num) a)=
      translatedGaussian (1/2) (by norm_num) (a+b) := by
  refine Lp.ext ?_
  have h := (measurePreserving_add_right volume (-b)).quasiMeasurePreserving.ae
    (translatedGaussian_ae (E:=RealVec m) (1/2) (by norm_num) a)
  filter_upwards [shiftOp_ae (-b) (translatedGaussian (E:=RealVec m) (1/2) (by norm_num) a),h,
    translatedGaussian_ae (E:=RealVec m) (1/2) (by norm_num) (a+b)] with z h₁ h₂ h₃
  rw [h₁,h₂,h₃,show z+ -b-a=z-(a+b) by abel]

theorem schrodinger_translation (b : RealVec m) (ξ : Fock (RealVec m)) (K : Finset (Fin m)) :
    (schrodinger m (translation b ξ)) K=shiftOp (-b) ((schrodinger m ξ) K) := by
  let P : HS m m →L[ℂ] Bost.Amenable.L2 m :=
    PiLp.proj 2 (fun _ : Finset (Fin m) => Bost.Amenable.L2 m) K
  let S := (schrodinger m).toContinuousLinearEquiv.toContinuousLinearMap
  have h : P.comp (S.comp (translation b).toContinuousLinearEquiv.toContinuousLinearMap)=
      (shiftOp (-b)).comp (P.comp S) := by
    refine coherent_ext fun l a v => ?_
    change (schrodinger m (translation b (coherent a v))) K=
      shiftOp (-b) ((schrodinger m (coherent a v)) K)
    rw [translation_coherent,schrodinger_coherent,schrodinger_coherent,map_smul,map_smul,
      shiftOp_translatedGaussian]
  exact DFunLike.congr_fun h ξ

theorem dilation_shift_pull {r : ℝ} (hr : r ≠ 0) (U : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (b : RealVec m) (ψ : Bost.Amenable.L2 m) :
    Schrodinger.dilation r hr (shiftOp (-(r • b))
      (Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving ψ))=
      affinePullEquiv U.symm (-U.symm b) (Schrodinger.dilation r hr ψ) := by
  refine Lp.ext ?_
  let φ : Bost.Amenable.L2 m := Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving ψ
  have hq := quasiMeasurePreserving_smul (m:=m) hr
  have h₁ := Schrodinger.dilation_ae hr (shiftOp (-(r • b)) φ)
  have h₂ := hq.ae (shiftOp_ae (-(r • b)) φ)
  have h₃ := hq.ae ((measurePreserving_add_right volume
    (-(r • b))).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ
      U.symm.measurePreserving))
  have h₄ := pullOp_ae _ (affineCoordinates_measurePreserving U.symm (-U.symm b))
    (Schrodinger.dilation r hr ψ)
  have h₅ := (affineCoordinates_measurePreserving U.symm
    (-U.symm b)).quasiMeasurePreserving.ae (Schrodinger.dilation_ae hr ψ)
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with x e₁ e₂ e₃ e₄ e₅
  change (Schrodinger.dilation r hr (shiftOp (-(r • b)) φ) : RealVec m → ℂ) x=
    (affinePullEquiv U.symm (-U.symm b) (Schrodinger.dilation r hr ψ) : RealVec m → ℂ) x
  rw [e₁,e₂]
  change _=(pullOp (affineCoordinates U.symm (-U.symm b))
    (affineCoordinates_measurePreserving U.symm (-U.symm b))
      (Schrodinger.dilation r hr ψ) : RealVec m → ℂ) x
  rw [e₄,e₅]
  refine congrArg (_*·) (e₃.trans ?_)
  rw [Function.comp_apply,affineCoordinates_apply,smul_add,smul_neg,
    show U.symm (r • x+ -(r • b))=r • U.symm x+ -(r • U.symm b) by
      rw [map_add,map_neg,map_smul,map_smul]]

def spinPull (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (ψ : HS m m)
    (K : Finset (Fin m)) : Bost.Amenable.L2 m :=
  ∑ L,(lam (complexLinear U) (eK L)) K •
    affinePullEquiv U.symm (-U.symm b) (ψ L)

theorem schrodingerAt_affineAction {α : ℝ} (hα : 0<α) (U : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (b : RealVec m) (ξ : Fock (RealVec m)) (K : Finset (Fin m)) :
    (schrodingerAt m α hα (affineAction U ((Real.sqrt α)⁻¹ • b) ξ)) K=
      spinPull U b (schrodingerAt m α hα ξ) K := by
  have hr : (Real.sqrt α)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hα)
  change Schrodinger.dilation _ hr ((schrodinger m (translation ((Real.sqrt α)⁻¹ • b)
      (secondQuantizationEquiv U ξ))) K)=
    ∑ L,(lam (complexLinear U) (eK L)) K •
      affinePullEquiv U.symm (-U.symm b) (Schrodinger.dilation _ hr ((schrodinger m ξ) L))
  rw [schrodinger_translation,schrodinger_rotate,map_sum,map_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul,map_smul,dilation_shift_pull]

end Bost.Amenable.HigsonKasparov
