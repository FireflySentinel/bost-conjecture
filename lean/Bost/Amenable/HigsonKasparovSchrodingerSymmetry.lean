module

public import Bost.Amenable.HigsonKasparovSchrodinger
public import Bost.Amenable.HigsonKasparovSchrodingerTransport
public import Bost.Amenable.HigsonKasparovSchrodingerRotation
public import Bost.Amenable.HigsonKasparovSchrodingerSpinRotation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public noncomputable section

open Set Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace

variable {m n : ℕ}

theorem schrodinger_incl {k l : ℕ} (u : Fin k → RealVec m) (v : Fin l → RealVec m)
    (K : Finset (Fin (m+n))) :
    ⇑((schrodinger (m+n) (secondQuantization (leftCoordinateIncl m n) (monomial u v))) K)=ᵐ[volume]
      fun z => ((bosonFn u (leftPart m n z)*ground n (rightPart m n z) : ℝ) : ℂ)*
        (fermionPush m n (fermionVector v)) K := by
  rw [secondQuantization_monomial]
  refine (schrodinger_monomial _ _ K).trans (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [bosonFn_split,fermionVector_incl]

theorem lam_apply (g : Vec m →ₗ[ℂ] Vec m) (F : Bost.Amenable.Fock m) (K : Finset (Fin m)) :
    (lam g F) K=∑ L,(lam g (eK L)) K*F L := by
  have h : F=∑ L,F L • eK L := by
    have h := (EuclideanSpace.basisFun (Finset (Fin m)) ℂ).sum_repr F
    simp only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] at h
    exact h.symm
  conv_lhs => rw [h]
  rw [map_sum,WithLp.ofLp_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,mul_comm]

theorem schrodinger_rotate (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (ξ : Fock (RealVec m))
    (K : Finset (Fin m)) :
    (schrodinger m (secondQuantizationEquiv U ξ)) K=
      ∑ L,(lam (complexLinear U) (eK L)) K • Lp.compMeasurePreservingₗᵢ ℂ U.symm
        U.symm.measurePreserving ((schrodinger m ξ) L) := by
  let P (L : Finset (Fin m)) : HS m m →L[ℂ] Bost.Amenable.L2 m :=
    PiLp.proj 2 (fun _ : Finset (Fin m) => Bost.Amenable.L2 m) L
  let Φ : Fock (RealVec m) →L[ℂ] HS m m :=
    (schrodinger m).toLinearIsometry.toContinuousLinearMap
  let Γ : Fock (RealVec m) →L[ℂ] Fock (RealVec m) :=
    (secondQuantizationEquiv U).toLinearIsometry.toContinuousLinearMap
  let R : Bost.Amenable.L2 m →L[ℂ] Bost.Amenable.L2 m :=
    (Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving).toContinuousLinearMap
  have h : (P K).comp (Φ.comp Γ)=∑ L,(lam (complexLinear U) (eK L)) K • R.comp ((P L).comp Φ) := by
    refine linearMap_ext fun p => ?_
    obtain ⟨k,l,u,v⟩ := p
    change (schrodinger m (secondQuantizationEquiv U (monomial u v))) K=_
    rw [_root_.sum_apply]
    change _=∑ L,(lam (complexLinear U) (eK L)) K •
      Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving
        ((schrodinger m (monomial u v)) L)
    rw [secondQuantizationEquiv_monomial]
    refine Lp.ext ((schrodinger_monomial _ _ K).trans ?_)
    have hr (L : Finset (Fin m)) : ⇑((lam (complexLinear U) (eK L)) K •
        Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving
          ((schrodinger m (monomial u v)) L))=ᵐ[volume] fun x =>
        (lam (complexLinear U) (eK L)) K*((bosonFn u (U.symm x) : ℂ)*(fermionVector v) L) := by
      have h₁ := Lp.coeFn_compMeasurePreserving ((schrodinger m (monomial u v)) L)
        U.symm.measurePreserving
      have h₂ := U.symm.measurePreserving.quasiMeasurePreserving.ae
        (schrodinger_monomial u v L)
      filter_upwards [Lp.coeFn_smul ((lam (complexLinear U) (eK L)) K)
        (Lp.compMeasurePreservingₗᵢ ℂ U.symm U.symm.measurePreserving
          ((schrodinger m (monomial u v)) L)),h₁,h₂] with x hx hy hz
      change ((Lp.compMeasurePreserving U.symm U.symm.measurePreserving)
        ((schrodinger m (monomial u v)) L) : RealVec m → ℂ) x=
        ((schrodinger m (monomial u v)) L : RealVec m → ℂ) (U.symm x) at hy
      rw [hx,Pi.smul_apply,smul_eq_mul]
      exact congrArg _ (hy.trans hz)
    refine EventuallyEq.symm ((Lp.coeFn_finsetSum _ _).trans ?_)
    refine (eventuallyEq_sum fun L (_ : L ∈ Finset.univ) => hr L).trans
      (Eventually.of_forall fun x => ?_)
    rw [Finset.sum_apply]
    dsimp only
    rw [bosonFn_rotate,fermionVector_rotate,lam_apply (complexLinear U) (fermionVector v),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => by ring
  have h' := congrArg (fun T : Fock (RealVec m) →L[ℂ] Bost.Amenable.L2 m => T ξ) h
  dsimp only at h'
  rw [_root_.sum_apply] at h'
  exact h'

theorem quasiMeasurePreserving_smul {r : ℝ} (hr : r ≠ 0) :
    QuasiMeasurePreserving (fun x : RealVec m => r • x) volume volume := by
  refine ⟨(continuous_const_smul r).measurable,?_⟩
  rw [Measure.map_addHaar_smul volume hr]
  exact Measure.smul_absolutelyContinuous

theorem memLp_comp_smul {r : ℝ} (hr : r ≠ 0) (f : Bost.Amenable.L2 m) :
    MemLp (fun x : RealVec m => (f : RealVec m → ℂ) (r • x)) 2 volume := by
  have h : MemLp (f : RealVec m → ℂ) 2 (Measure.map (fun x : RealVec m => r • x) volume) := by
    rw [Measure.map_addHaar_smul volume hr]
    exact (Lp.memLp f).smul_measure ENNReal.ofReal_ne_top
  exact h.comp_of_map (continuous_const_smul r).aemeasurable

def dilationValue (r : ℝ) (hr : r ≠ 0) (f : Bost.Amenable.L2 m) : Bost.Amenable.L2 m :=
  ((memLp_comp_smul hr f).const_mul ((Real.sqrt (|r|^m) : ℝ) : ℂ)).toLp _

theorem dilationValue_ae {r : ℝ} (hr : r ≠ 0) (f : Bost.Amenable.L2 m) :
    ⇑(dilationValue r hr f)=ᵐ[volume]
      fun x => ((Real.sqrt (|r|^m) : ℝ) : ℂ)*(f : RealVec m → ℂ) (r • x) :=
  MemLp.coeFn_toLp _

theorem inner_dilationValue {r : ℝ} (hr : r ≠ 0) (f g : Bost.Amenable.L2 m) :
    ⟪dilationValue r hr f,dilationValue r hr g⟫_ℂ=⟪f,g⟫_ℂ := by
  let F (y : RealVec m) : ℂ := ⟪(f : RealVec m → ℂ) y,(g : RealVec m → ℂ) y⟫_ℂ
  have h : (fun x => ⟪(dilationValue r hr f : RealVec m → ℂ) x,
      (dilationValue r hr g : RealVec m → ℂ) x⟫_ℂ)=ᵐ[volume]
        fun x => ((|r|^m : ℝ) : ℂ)*F (r • x) := by
    filter_upwards [dilationValue_ae hr f,dilationValue_ae hr g] with x hx hy
    have hs : ((Real.sqrt (|r|^m) : ℝ) : ℂ)*((Real.sqrt (|r|^m) : ℝ) : ℂ)=((|r|^m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt (pow_nonneg (abs_nonneg _) _)]
    rw [hx,hy]
    simp only [F,RCLike.inner_apply,map_mul,Complex.conj_ofReal]
    rw [← hs]
    ring
  rw [L2.inner_def,L2.inner_def,integral_congr_ae h,integral_const_mul,
    Measure.integral_comp_smul volume F r,finrank_euclideanSpace_fin,Complex.real_smul,← mul_assoc,
    ← Complex.ofReal_mul,abs_inv,abs_pow,mul_inv_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr hr)),
    Complex.ofReal_one,one_mul]

def dilationLinear (r : ℝ) (hr : r ≠ 0) : Bost.Amenable.L2 m →ₗ[ℂ] Bost.Amenable.L2 m where
  toFun := dilationValue r hr
  map_add' f g := by
    refine Lp.ext ?_
    have h := (quasiMeasurePreserving_smul (m:=m) hr).ae (Lp.coeFn_add f g)
    filter_upwards [dilationValue_ae hr (f+g),
      Lp.coeFn_add (dilationValue r hr f) (dilationValue r hr g),dilationValue_ae hr f,
      dilationValue_ae hr g,h] with x h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₂,Pi.add_apply,h₃,h₄,h₅,Pi.add_apply,mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    have h := (quasiMeasurePreserving_smul (m:=m) hr).ae (Lp.coeFn_smul c f)
    filter_upwards [dilationValue_ae hr (c • f),Lp.coeFn_smul c (dilationValue r hr f),
      dilationValue_ae hr f,h] with x h₁ h₂ h₃ h₄
    rw [RingHom.id_apply,h₁,h₂,Pi.smul_apply,h₃,h₄,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_left_comm]

theorem dilationValue_inverse {r : ℝ} (hr : r ≠ 0) (f : Bost.Amenable.L2 m) :
    dilationValue r hr (dilationValue r⁻¹ (inv_ne_zero hr) f)=f := by
  refine Lp.ext ?_
  have h := (quasiMeasurePreserving_smul (m:=m) hr).ae (dilationValue_ae (inv_ne_zero hr) f)
  filter_upwards [dilationValue_ae hr (dilationValue r⁻¹ (inv_ne_zero hr) f),h] with x h₁ h₂
  have hs : ((Real.sqrt (|r|^m) : ℝ) : ℂ)*((Real.sqrt (|r⁻¹|^m) : ℝ) : ℂ)=1 := by
    rw [← Complex.ofReal_mul,← Real.sqrt_mul (pow_nonneg (abs_nonneg _) _),← mul_pow,abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.mpr hr),one_pow,Real.sqrt_one,Complex.ofReal_one]
  rw [h₁,h₂,inv_smul_smul₀ hr,← mul_assoc,hs,one_mul]

def dilation (r : ℝ) (hr : r ≠ 0) : Bost.Amenable.L2 m ≃ₗᵢ[ℂ] Bost.Amenable.L2 m :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := dilationLinear r hr
      norm_map' := fun f => by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        change ‖dilationValue r hr f‖^2=‖f‖^2
        rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),
          inner_dilationValue] }
    fun f => ⟨dilationValue r⁻¹ (inv_ne_zero hr) f,dilationValue_inverse hr f⟩

theorem dilation_ae {r : ℝ} (hr : r ≠ 0) (f : Bost.Amenable.L2 m) :
    ⇑(dilation r hr f)=ᵐ[volume]
      fun x => ((Real.sqrt (|r|^m) : ℝ) : ℂ)*(f : RealVec m → ℂ) (r • x) :=
  dilationValue_ae hr f

def schrodingerAt (m : ℕ) (α : ℝ) (hα : 0<α) : Fock (RealVec m) ≃ₗᵢ[ℂ] HS m m :=
  (schrodinger m).trans (LinearIsometryEquiv.piLpCongrRight 2 fun _ : Finset (Fin m) =>
    dilation (Real.sqrt α)⁻¹ (inv_ne_zero (Real.sqrt_ne_zero'.mpr hα)))

theorem schrodingerAt_ae {α : ℝ} (hα : 0<α) (ξ : Fock (RealVec m)) (K : Finset (Fin m))
    {F : RealVec m → ℂ} (h : ⇑((schrodinger m ξ) K)=ᵐ[volume] F) :
    ⇑((schrodingerAt m α hα ξ) K)=ᵐ[volume] fun x =>
      ((Real.sqrt (|(Real.sqrt α)⁻¹|^m) : ℝ) : ℂ)*F ((Real.sqrt α)⁻¹ • x) := by
  have hr : (Real.sqrt α)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hα)
  change ⇑(dilation _ hr ((schrodinger m ξ) K))=ᵐ[volume] _
  filter_upwards [dilation_ae hr ((schrodinger m ξ) K),
    (quasiMeasurePreserving_smul (m:=m) hr).ae h] with x h₁ h₂
  rw [h₁,h₂]

theorem schrodingerAt_monomial {α : ℝ} (hα : 0<α) {k l : ℕ} (u : Fin k → RealVec m)
    (v : Fin l → RealVec m) (K : Finset (Fin m)) :
    ⇑((schrodingerAt m α hα (monomial u v)) K)=ᵐ[volume] fun x =>
      ((Real.sqrt (|(Real.sqrt α)⁻¹|^m) : ℝ) : ℂ)*
        ((bosonFn u ((Real.sqrt α)⁻¹ • x) : ℂ)*(fermionVector v) K) :=
  schrodingerAt_ae hα _ K (schrodinger_monomial u v K)

theorem schrodingerAt_dirac {α : ℝ} (hα : 0<α) (h : RealVec m →ₗ[ℝ] RealVec m)
    (hs : ∀ a b,⟪h a,b⟫_ℝ=⟪a,h b⟫_ℝ) (p : Mode (⊤ : Submodule ℝ (RealVec m)))
    (K : Finset (Fin m)) :
    ⇑((schrodingerAt m α hα ((Real.sqrt α : ℂ) •
        image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p)) K)=ᵐ[volume] fun x =>
      (diracDiff h α (fun y => ((Real.sqrt (|(Real.sqrt α)⁻¹|^m) : ℝ) : ℂ) •
        ((bosonFn (fun j => (p.boson j : RealVec m)) ((Real.sqrt α)⁻¹ • y) : ℂ) •
          fermionVector fun j => (p.fermion j : RealVec m))) x) K := by
  let G (y : RealVec m) : Bost.Amenable.Fock m :=
    (bosonFn (fun j => (p.boson j : RealVec m)) y : ℂ) •
      fermionVector fun j => (p.fermion j : RealVec m)
  let c : ℂ := ((Real.sqrt (|(Real.sqrt α)⁻¹|^m) : ℝ) : ℂ)
  have h₁ := schrodingerAt_ae hα (image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p) K
    (schrodinger_dirac h hs p K)
  have h₂ : (schrodingerAt m α hα ((Real.sqrt α : ℂ) •
      image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p)) K=(Real.sqrt α : ℂ) •
        (schrodingerAt m α hα (image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p)) K := by
    rw [map_smul]
    rfl
  rw [h₂]
  filter_upwards [Lp.coeFn_smul (Real.sqrt α : ℂ)
    ((schrodingerAt m α hα (image ⊤ (h ∘ₗ (⊤ : Submodule ℝ (RealVec m)).subtype) p)) K),h₁]
    with x hx hy
  have h₃ : diracDiff h α (fun y => c • G ((Real.sqrt α)⁻¹ • y)) x=
      c • (Real.sqrt α : ℂ) • diracDiff h 1 G ((Real.sqrt α)⁻¹ • x) := by
    rw [diracDiff_const_smul,diracDiff_scale h hα G x]
  change _=(diracDiff h α (fun y => c • G ((Real.sqrt α)⁻¹ • y)) x) K
  rw [hx,Pi.smul_apply,hy,h₃,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_left_comm]

end Bost.Amenable.HigsonKasparov.Schrodinger
