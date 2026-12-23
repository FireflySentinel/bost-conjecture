module

public import Bost.Amenable.HigsonKasparovSchrodingerSum
public import Bost.Amenable.HigsonKasparovStageProductSpin

@[expose] public noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace TensorProduct

namespace Bost.Amenable.HigsonKasparov.Schrodinger

open FockSpace Deformation

variable (m k : ℕ)

def fockSplitReal : Fock (RealVec (m+k)) ≃ₗᵢ[ℂ] TensorFock (RealVec m) (RealVec k) :=
  (secondQuantizationEquiv (realSplitting m k)).trans split

variable {m k}

theorem fockSplitReal_symm_pure (p : Mode (RealVec m)) (q : Mode (RealVec k)) :
    (fockSplitReal m k).symm (TensorHilbert.pure (vector p) (vector q))=
      monomial
        (Fin.append (leftCoordinateIncl m k ∘ p.boson) (rightCoordinateIncl m k ∘ q.boson))
        (Fin.append (leftCoordinateIncl m k ∘ p.fermion) (rightCoordinateIncl m k ∘ q.fermion)) := by
  have h : split.symm (TensorHilbert.pure (vector p) (vector q))=vector (pairMode p q) := by
    rw [← split_pairMode,LinearIsometryEquiv.symm_apply_apply]
  change secondQuantization (realSplitting m k).symm.toLinearIsometry
    (split.symm (TensorHilbert.pure (vector p) (vector q)))=_
  rw [h,secondQuantization_vector]
  refine congrArg vector ?_
  change (⟨p.bosons+q.bosons,p.fermions+q.fermions,
    (realSplitting m k).symm ∘ Fin.append (inl _ _ ∘ p.boson) (inr _ _ ∘ q.boson),
    (realSplitting m k).symm ∘ Fin.append (inl _ _ ∘ p.fermion) (inr _ _ ∘ q.fermion)⟩ :
      Mode (RealVec (m+k)))=_
  have hc (x y : ℕ) (u : Fin x → RealVec m) (v : Fin y → RealVec k) :
      (realSplitting m k).symm ∘ Fin.append (inl _ _ ∘ u) (inr _ _ ∘ v)=
        Fin.append (leftCoordinateIncl m k ∘ u) (rightCoordinateIncl m k ∘ v) := by
    funext i
    induction i using Fin.addCases with
    | left i =>
      rw [Function.comp_apply,Fin.append_left,Fin.append_left]
      rfl
    | right i =>
      rw [Function.comp_apply,Fin.append_right,Fin.append_right]
      rfl
  rw [hc,hc]

def pureLeft {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (b : W) :
    V →L[ℂ] TensorHilbert.TensorCompletion V W :=
  LinearMap.mkContinuous
    { toFun := fun a => TensorHilbert.pure a b
      map_add' := fun a a' => TensorHilbert.pure_add_left a a' b
      map_smul' := fun c a => TensorHilbert.pure_smul_left c a b }
    ‖b‖ fun a => by
      change ‖TensorHilbert.pure a b‖≤‖b‖*‖a‖
      rw [TensorHilbert.norm_pure,mul_comm]

def pureRight {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] (a : V) :
    W →L[ℂ] TensorHilbert.TensorCompletion V W :=
  LinearMap.mkContinuous
    { toFun := fun b => TensorHilbert.pure a b
      map_add' := TensorHilbert.pure_add_right a
      map_smul' := fun c b => TensorHilbert.pure_smul_right c a b }
    ‖a‖ fun b => (TensorHilbert.norm_pure a b).le

theorem schrodinger_split_vector (p : Mode (RealVec m)) (q : Mode (RealVec k))
    (I : Finset (Fin m)) (J : Finset (Fin k)) :
    schrodinger (m+k) ((fockSplitReal m k).symm (TensorHilbert.pure (vector p) (vector q)))
        (fockIndexJoin m k (I,J))=
      l2Tensor (realSplitting m k)
        (TensorHilbert.pure (schrodinger m (vector p) I) (schrodinger k (vector q) J)) := by
  rw [fockSplitReal_symm_pure]
  refine Lp.ext ?_
  filter_upwards [schrodinger_monomial
      (Fin.append (leftCoordinateIncl m k ∘ p.boson) (rightCoordinateIncl m k ∘ q.boson))
      (Fin.append (leftCoordinateIncl m k ∘ p.fermion) (rightCoordinateIncl m k ∘ q.fermion))
      (fockIndexJoin m k (I,J)),
    l2Tensor_realSplitting_ae m k (schrodinger m (vector p) I) (schrodinger k (vector q) J),
    (quasiMeasurePreserving_splittingFst (realSplitting m k)).ae
      (schrodinger_monomial p.boson p.fermion I),
    (quasiMeasurePreserving_splittingSnd (realSplitting m k)).ae
      (schrodinger_monomial q.boson q.fermion J)] with z h₁ h₂ h₃ h₄
  change (schrodinger m (vector p) I : RealVec m → ℂ) (leftPart m k z)=
    (bosonFn p.boson (leftPart m k z) : ℂ)*fermionVector p.fermion I at h₃
  change (schrodinger k (vector q) J : RealVec k → ℂ) (rightPart m k z)=
    (bosonFn q.boson (rightPart m k z) : ℂ)*fermionVector q.fermion J at h₄
  rw [h₁,h₂,h₃,h₄,bosonFn_append,fermionVector_append,fockJoin_apply_coord,Complex.ofReal_mul]
  ring

theorem schrodinger_split (ξ : Fock (RealVec m)) (η : Fock (RealVec k)) (I : Finset (Fin m))
    (J : Finset (Fin k)) :
    schrodinger (m+k) ((fockSplitReal m k).symm (TensorHilbert.pure ξ η))
        (fockIndexJoin m k (I,J))=
      l2Tensor (realSplitting m k)
        (TensorHilbert.pure (schrodinger m ξ I) (schrodinger k η J)) := by
  let P (n : ℕ) (K : Finset (Fin n)) : Fock (RealVec n) →L[ℂ] Bost.Amenable.L2 n :=
    (PiLp.proj (𝕜:=ℂ) 2 (fun _ : Finset (Fin n) => Bost.Amenable.L2 n) K).comp
      (schrodinger n).toContinuousLinearEquiv.toContinuousLinearMap
  let A : TensorFock (RealVec m) (RealVec k) →L[ℂ] Bost.Amenable.L2 (m+k) :=
    (P (m+k) (fockIndexJoin m k (I,J))).comp
      (fockSplitReal m k).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let B : TensorHilbert.TensorCompletion (Deformation.L2 (RealVec m)) (Deformation.L2 (RealVec k)) →L[ℂ]
      Bost.Amenable.L2 (m+k) :=
    (l2Tensor (realSplitting m k)).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ (q : Mode (RealVec k)) : A.comp (pureLeft (vector q))=
      (B.comp (pureLeft (schrodinger k (vector q) J))).comp (P m I) := by
    refine ContinuousLinearMap.ext_on dense_span_vector ?_
    rintro _ ⟨p,rfl⟩
    exact schrodinger_split_vector p q I J
  have h₂ : A.comp (pureRight ξ)=(B.comp (pureRight (schrodinger m ξ I))).comp (P k J) := by
    refine ContinuousLinearMap.ext_on dense_span_vector ?_
    rintro _ ⟨q,rfl⟩
    exact congrArg (fun L : Fock (RealVec m) →L[ℂ] Bost.Amenable.L2 (m+k) => L ξ) (h₁ q)
  exact congrArg (fun L : Fock (RealVec k) →L[ℂ] Bost.Amenable.L2 (m+k) => L η) h₂

theorem dilation_split {r : ℝ} (hr : r≠0) (f : Bost.Amenable.L2 m) (g : Bost.Amenable.L2 k) :
    dilation (m:=m+k) r hr (l2Tensor (realSplitting m k) (TensorHilbert.pure f g))=
      l2Tensor (realSplitting m k)
        (TensorHilbert.pure (dilation r hr f) (dilation r hr g)) := by
  refine Lp.ext ?_
  filter_upwards [dilation_ae hr (l2Tensor (realSplitting m k) (TensorHilbert.pure f g)),
    (quasiMeasurePreserving_smul (m:=m+k) hr).ae (l2Tensor_realSplitting_ae m k f g),
    l2Tensor_realSplitting_ae m k (dilation r hr f) (dilation r hr g),
    (quasiMeasurePreserving_splittingFst (realSplitting m k)).ae (dilation_ae hr f),
    (quasiMeasurePreserving_splittingSnd (realSplitting m k)).ae (dilation_ae hr g)]
    with z h₁ h₂ h₃ h₄ h₅
  change (dilation r hr f : RealVec m → ℂ) (leftPart m k z)=
    (Real.sqrt (|r|^m) : ℂ)*(f : RealVec m → ℂ) (r • leftPart m k z) at h₄
  change (dilation r hr g : RealVec k → ℂ) (rightPart m k z)=
    (Real.sqrt (|r|^k) : ℂ)*(g : RealVec k → ℂ) (r • rightPart m k z) at h₅
  rw [h₁,h₂,h₃,h₄,h₅,map_smul,map_smul,pow_add,Real.sqrt_mul (pow_nonneg (abs_nonneg r) m),
    Complex.ofReal_mul]
  ring

theorem schrodingerAt_split {α : ℝ} (hα : 0<α) (ξ : Fock (RealVec m)) (η : Fock (RealVec k))
    (I : Finset (Fin m)) (J : Finset (Fin k)) :
    schrodingerAt (m+k) α hα ((fockSplitReal m k).symm (TensorHilbert.pure ξ η))
        (fockIndexJoin m k (I,J))=
      l2Tensor (realSplitting m k)
        (TensorHilbert.pure (schrodingerAt m α hα ξ I) (schrodingerAt k α hα η J)) := by
  have hr : (Real.sqrt α)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hα)
  change dilation (m:=m+k) _ hr (schrodinger (m+k)
    ((fockSplitReal m k).symm (TensorHilbert.pure ξ η)) (fockIndexJoin m k (I,J)))=_
  rw [schrodinger_split,dilation_split]
  rfl

end Bost.Amenable.HigsonKasparov.Schrodinger
