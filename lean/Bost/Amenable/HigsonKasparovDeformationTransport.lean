module

public import Bost.Amenable.HigsonKasparovDeformationPositive
public import Bost.Amenable.HigsonKasparovSchrodingerTranslation
public import Bost.Amenable.HigsonKasparovDeformationAffineField
public import Bost.Amenable.HigsonKasparovAffineFunctor

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap Bost.Amenable
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Amenable.HigsonKasparov

open Deformation FockSpace

variable {m : ℕ}

attribute [local instance] suspendedDeformationOrder suspendedDeformationStarOrder
  suspendedOperatorOrder suspendedOperatorStarOrder

def c0Image {Y B C : Type*} [TopologicalSpace Y] [TopologicalSpace B] [Zero B]
    [TopologicalSpace C] [Zero C] (Φ : B → C) (hΦ : Continuous Φ) (h0 : Φ 0=0) (x : C₀(Y,B)) :
    C₀(Y,C) where
  toContinuousMap := ⟨fun y => Φ (x y),hΦ.comp (map_continuous x)⟩
  zero_at_infty' := h0 ▸ (hΦ.tendsto 0).comp (ZeroAtInftyContinuousMapClass.zero_at_infty x)

def twistedEntries {I A : Type*} [Fintype I] [NonUnitalCStarAlgebra A] (c : I → I → ℂ)
    (α : A → A) (M : CStarMatrix I I A) : CStarMatrix I I A :=
  CStarMatrix.ofMatrix fun i j => ∑ k,∑ l,(c i k*star (c j l)) • α (M k l)

theorem map_twistedEntries {I A B : Type*} [Fintype I] [NonUnitalCStarAlgebra A]
    [AddCommMonoid B] [Module ℂ B] (c : I → I → ℂ) (α : A → A) (M : CStarMatrix I I A)
    (i j : I) (φ : A → B) (h₀ : φ 0=0) (ha : ∀ x y,φ (x+y)=φ x+φ y)
    (hs : ∀ (d : ℂ) x,φ (d • x)=d • φ x) :
    φ (twistedEntries c α M i j)=∑ k,∑ l,(c i k*star (c j l)) • φ (α (M k l)) := by
  let Φ : A →+ B := ⟨⟨φ,h₀⟩,ha⟩
  change Φ (∑ k,∑ l,(c i k*star (c j l)) • α (M k l))=_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => hs _ _

theorem continuous_twistedEntries {I A : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (c : I → I → ℂ)
    (α : A → A) (hα : Continuous α) : Continuous (twistedEntries c α) := by
  have he (k l : I) : Continuous fun M : CStarMatrix I I A => M k l :=
    (continuous_apply l).comp ((continuous_apply k).comp
      (CStarMatrix.ofMatrixL (A:=A) (m:=I) (n:=I)).symm.continuous)
  refine (CStarMatrix.ofMatrixL (A:=A) (m:=I) (n:=I)).continuous.comp
    (continuous_pi fun i => continuous_pi fun j => ?_)
  exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
    (hα.comp (he k l)).const_smul _

theorem twistedEntries_zero {I A : Type*} [Fintype I] [NonUnitalCStarAlgebra A] (c : I → I → ℂ)
    (α : A → A) (hα : α 0=0) : twistedEntries c α 0=0 := by
  refine CStarMatrix.ext fun i j => ?_
  change ∑ k,∑ l,(c i k*star (c j l)) • α 0=0
  simp only [hα,smul_zero,Finset.sum_const_zero]

theorem opMatrix_twisted {I H : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : I → I → ℂ) (hc : ∀ l L,∑ j,star (c j l)*c j L=if l=L then 1 else 0)
    (W : H ≃ₗᵢ[ℂ] H) (E E' : I → I → H →L[ℂ] H)
    (hE : ∀ i j h,E' i j h=∑ k,∑ l,(c i k*star (c j l)) • W (E k l (W.symm h)))
    (ψ : I → H) (i : I) :
    ∑ j,E' i j (∑ L,c j L • W (ψ L))=∑ K,c i K • W (∑ j,E K j (ψ j)) := by
  have h (j : I) : E' i j (∑ L,c j L • W (ψ L))=
      ∑ k,∑ l,∑ L,(c i k*(star (c j l)*c j L)) • W (E k l (ψ L)) := by
    rw [hE]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_sum,map_sum,map_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [map_smul,W.symm_apply_apply,map_smul,map_smul,smul_smul,mul_assoc]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  have h₁ (L : I) : ∑ j,(c i k*(star (c j l)*c j L)) • W (E k l (ψ L))=
      if l=L then c i k • W (E k l (ψ L)) else 0 := by
    rw [← Finset.sum_smul,← Finset.mul_sum,hc]
    split_ifs
    · rw [mul_one]
    · rw [mul_zero,zero_smul]
  simp only [h₁,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem suspendedMatrixOperator_sum {I A V : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {_ : PartialOrder (V →L[ℂ] V)}
    {_ : StarOrderedRing (V →L[ℂ] V)} (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    (x : C₀(ℝ,CStarMatrix I I A)) (s : ℝ) (ψ : I → V) (i : I) :
    (suspendedMatrixOperator ev x s (WithLp.toLp 2 ψ)) i=∑ j,ev (x s i j) (ψ j) := by
  change (Bost.KK.BottDirac.opMatrix (𝕜:=ℂ) fun i j => ev (x s i j)) (WithLp.toLp 2 ψ) i=_
  rw [Bost.KK.BottDirac.opMatrix_apply]

theorem continuous_affineSectionTransform (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    Continuous (affineSectionTransform U b) := by
  have h₁ : LipschitzWith 1 fun f : C₀(RealVec m × RealVec m,ℂ) =>
      f.comp (affinePhaseTransform U b).toCocompactMap := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    rw [NNReal.coe_one,one_mul,← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun q => ?_
    rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
    exact BoundedContinuousFunction.dist_coe_le_dist (f:=f.toBCF) (g:=g.toBCF) _
  exact (h₁.continuous.comp continuous_fst).prodMk
    ((BoundedContinuousFunction.lipschitz_comp
      (StarAlgEquiv.isometry (affineOperatorTransform U b)).lipschitzWith).continuous.comp
        continuous_snd)

def deformationAffine (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : DeformationAlgebra (RealVec m)) : DeformationAlgebra (RealVec m) :=
  ⟨affineSectionTransform U b x.val,affineSectionTransform_deformation U b x.property⟩

theorem continuous_deformationAffine (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    Continuous (deformationAffine U b) :=
  ((continuous_affineSectionTransform U b).comp continuous_subtype_val).subtype_mk _

theorem deformationAffine_map_zero (U : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) :
    deformationAffine U b 0=0 :=
  Subtype.ext (affineSectionTransform_zero U b)

def spinCoefficient (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (i k : StageMatrixIndex m) : ℂ :=
  fockAction (complexifyCoordinates u) (eK k) i

theorem spinCoefficient_unitary (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (l L : StageMatrixIndex m) :
    ∑ j,star (spinCoefficient u j l)*spinCoefficient u j L=if l=L then 1 else 0 := by
  have h : ⟪fockAction (complexifyCoordinates u) (eK l),
      fockAction (complexifyCoordinates u) (eK L)⟫_ℂ=if l=L then 1 else 0 := by
    rw [(fockAction (complexifyCoordinates u)).inner_map_map]
    exact orthonormal_iff_ite.mp EuclideanSpace.orthonormal_single l L
  rw [← h,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.inner_apply,mul_comm]
  rfl

theorem complexLinear_eq_complexify (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (L K : StageMatrixIndex m) :
    (lam (Schrodinger.complexLinear u) (eK L)) K=spinCoefficient u K L := by
  have h : Schrodinger.complexLinear u=(complexifyCoordinates u).toLinearEquiv.toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin m) ℂ).toBasis.ext fun a => ?_
    have ha : (EuclideanSpace.basisFun (Fin m) ℂ).toBasis a=
        Schrodinger.cplx (Schrodinger.unit a) := by
      rw [coordinateBasis_single,Schrodinger.cplx_unit]
    rw [ha,Schrodinger.complexLinear_cplx]
    have h₁ : complexifyCoordinates u (complexPosition 0 (Schrodinger.unit a))=
        complexPosition 0 (u (Schrodinger.unit a)) := by
      rw [complexifyCoordinates_position,map_zero]
    exact h₁.symm
  rw [h]
  rfl

def transportSection (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) :
    SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m) :=
  c0Image (twistedEntries (spinCoefficient u) (deformationAffine u.symm (-u.symm b)))
    (continuous_twistedEntries _ _ (continuous_deformationAffine _ _))
    (twistedEntries_zero _ _ (deformationAffine_map_zero _ _)) x

theorem suspendedMatrixOperator_twisted {I A V : Type*} [Fintype I] [DecidableEq I]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {_ : PartialOrder (V →L[ℂ] V)}
    {_ : StarOrderedRing (V →L[ℂ] V)} (ev : A →⋆ₙₐ[ℂ] (V →L[ℂ] V))
    (x y : C₀(ℝ,CStarMatrix I I A)) (s : ℝ) (c : I → I → ℂ)
    (hc : ∀ l L,∑ j,star (c j l)*c j L=if l=L then 1 else 0) (W : V ≃ₗᵢ[ℂ] V)
    (h : ∀ i j v,ev (y s i j) v=∑ k,∑ l,(c i k*star (c j l)) • W (ev (x s k l) (W.symm v)))
    (ψ φ : PiLp 2 fun _ : I => V) (hφ : ∀ j,φ j=∑ L,c j L • W (ψ L)) (i : I) :
    (suspendedMatrixOperator ev y s φ) i=
      ∑ L,c i L • W ((suspendedMatrixOperator ev x s ψ) L) := by
  have h₁ : φ=WithLp.toLp 2 fun j => ∑ L,c j L • W (ψ L) := PiLp.ext hφ
  have h₂ : ψ=WithLp.toLp 2 fun j => ψ j := rfl
  rw [h₁,suspendedMatrixOperator_sum]
  conv_rhs => rw [h₂]
  simp only [suspendedMatrixOperator_sum]
  exact opMatrix_twisted c hc W (fun k l => ev (x s k l)) (fun i j => ev (y s i j)) h
    (fun L => ψ L) i

theorem spinOperatorEquiv_twisted (u : RealVec m ≃ₗᵢ[ℝ] RealVec m)
    (M N : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ)
    (h : ∀ i j,N i j=∑ k,∑ l,(spinCoefficient u i k*star (spinCoefficient u j l))*M k l) :
    spinOperatorEquiv m N=stageFiberAction u (spinOperatorEquiv m M) := by
  let C : CStarMatrix (StageMatrixIndex m) (StageMatrixIndex m) ℂ :=
    CStarMatrix.ofMatrix (spinCoefficient u)
  have hN : N=C*M*star C := by
    refine CStarMatrix.ext fun i j => ?_
    rw [h,CStarMatrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [CStarMatrix.mul_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (spinCoefficient u i k*star (spinCoefficient u j l))*M k l=
      spinCoefficient u i k*M k l*star (spinCoefficient u j l)
    ring
  have hC : spinOperatorEquiv m C=
      (fockAction (complexifyCoordinates u)).toContinuousLinearEquiv.toContinuousLinearMap := by
    have h : (spinOperatorEquiv m).symm (fockAction (complexifyCoordinates u)
        ).toContinuousLinearEquiv.toContinuousLinearMap=C := by
      refine CStarMatrix.ext fun i j => ?_
      rw [spinOperatorEquiv_symm_entry]
      rfl
    rw [← h,StarAlgEquiv.apply_symm_apply]
  have hs : star (fockAction (complexifyCoordinates u)).toContinuousLinearEquiv.toContinuousLinearMap=
      (fockAction (complexifyCoordinates u)).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
    refine ((eq_adjoint_iff _ _).mpr fun v w => ?_).symm
    change ⟪(fockAction (complexifyCoordinates u)).symm v,w⟫_ℂ=
      ⟪v,fockAction (complexifyCoordinates u) w⟫_ℂ
    rw [← (fockAction (complexifyCoordinates u)).inner_map_map,
      LinearIsometryEquiv.apply_symm_apply]
  rw [hN,map_mul,map_mul,map_star,hC,hs]
  rfl

theorem transportSection_zero_value (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (s : ℝ)
    (i j : StageMatrixIndex m) (q : RealVec m × RealVec m) :
    (transportSection u b x s i j : DeformationAlgebra (RealVec m)).val.1 q=
      ∑ k,∑ l,(spinCoefficient u i k*star (spinCoefficient u j l))*
        (x s k l : DeformationAlgebra (RealVec m)).val.1
          (u.symm q.1+ -u.symm b,u.symm q.2) := by
  refine (map_twistedEntries (spinCoefficient u) (deformationAffine u.symm (-u.symm b)) (x s) i j
    (fun y : DeformationAlgebra (RealVec m) => y.val.1 q) ?_ ?_ ?_).trans ?_
  · exact rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact rfl

theorem transportSection_positive_value (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (s : ℝ)
    (i j : StageMatrixIndex m) (a : Time) (h : Bost.Amenable.L2 m) :
    (transportSection u b x s i j : DeformationAlgebra (RealVec m)).val.2 a h=
      ∑ k,∑ l,(spinCoefficient u i k*star (spinCoefficient u j l)) •
        affinePullEquiv u.symm (-u.symm b)
          ((x s k l : DeformationAlgebra (RealVec m)).val.2 a
            ((affinePullEquiv u.symm (-u.symm b)).symm h)) := by
  refine (map_twistedEntries (spinCoefficient u) (deformationAffine u.symm (-u.symm b)) (x s) i j
    (fun y : DeformationAlgebra (RealVec m) => y.val.2 a h) ?_ ?_ ?_).trans ?_
  · exact rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact rfl

theorem stage_point (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m) (y : StageSpace m) :
    ((u.symm y.2.2+ -u.symm b,u.symm ((2*Real.pi)⁻¹ • y.2.1)) : RealVec m × RealVec m)=
      (u.symm (y.2.2-b),(2*Real.pi)⁻¹ • u.symm y.2.1) := by
  rw [map_sub,sub_eq_add_neg,map_smul]

theorem deformationStageZero_transport (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) :
    deformationStageZero m (transportSection u b x)=
      stageAffineFunction u b (deformationStageZero m x) := by
  refine ZeroAtInftyContinuousMap.ext fun y => ?_
  refine (deformationStageZero_apply (transportSection u b x) y).trans ?_
  refine Eq.trans ?_ (congrArg (stageFiberAction u)
    (deformationStageZero_apply x ((stageAffineHomeo u b).symm y))).symm
  refine spinOperatorEquiv_twisted u _ _ fun i j => ?_
  refine (transportSection_zero_value u b x y.1 i j
    (y.2.2,(2*Real.pi)⁻¹ • y.2.1)).trans ?_
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
    congrArg (fun q : RealVec m × RealVec m =>
      (spinCoefficient u i k*star (spinCoefficient u j l))*(x y.1 k l).val.1 q)
      (stage_point u b y)

theorem deformationStagePositive_transport (u : RealVec m ≃ₗᵢ[ℝ] RealVec m) (b : RealVec m)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) (a : Time) (s : ℝ)
    (ψ : Fock (RealVec m)) :
    stagePositiveOperator a (transportSection u b x) s
        (Schrodinger.schrodingerAt m a a.property.1 (affineAction u ((Real.sqrt a)⁻¹ • b) ψ))=
      Schrodinger.schrodingerAt m a a.property.1 (affineAction u ((Real.sqrt a)⁻¹ • b)
        ((Schrodinger.schrodingerAt m a a.property.1).symm (stagePositiveOperator a x s
          (Schrodinger.schrodingerAt m a a.property.1 ψ)))) := by
  let S := Schrodinger.schrodingerAt m a a.property.1
  let W := affinePullEquiv u.symm (-u.symm b)
  have hS (ξ : Fock (RealVec m)) (K : StageMatrixIndex m) :
      S (affineAction u ((Real.sqrt a)⁻¹ • b) ξ) K=∑ L,spinCoefficient u K L • W (S ξ L) := by
    rw [schrodingerAt_affineAction,spinPull]
    exact Finset.sum_congr rfl fun L _ => by rw [complexLinear_eq_complexify]
  refine PiLp.ext fun i => ?_
  rw [hS,S.apply_symm_apply]
  exact suspendedMatrixOperator_twisted (evaluationTime (E:=RealVec m) a) x
    (transportSection u b x) s (spinCoefficient u) (spinCoefficient_unitary u) W
    (fun i j v => transportSection_positive_value u b x s i j a v) (S ψ)
    (S (affineAction u ((Real.sqrt a)⁻¹ • b) ψ)) (hS ψ) i

theorem exists_transportSection {n : ℕ} (e : RealVec m ≃ᵃⁱ[ℝ] RealVec n)
    (x : SuspendedMatrixDeformation (StageMatrixIndex m) (RealVec m)) :
    ∃ x' : SuspendedMatrixDeformation (StageMatrixIndex n) (RealVec n),
      deformationStageZero n x'=stageOfAffineIso e (deformationStageZero m x) ∧
      ∀ (a : Time) (s : ℝ) (ψ : Fock (RealVec m)),
        stagePositiveOperator a x' s (Schrodinger.schrodingerAt n a a.property.1
          (translation ((Real.sqrt a)⁻¹ • e 0)
            (secondQuantizationEquiv e.linearIsometryEquiv ψ)))=
        Schrodinger.schrodingerAt n a a.property.1 (translation ((Real.sqrt a)⁻¹ • e 0)
          (secondQuantizationEquiv e.linearIsometryEquiv
            ((Schrodinger.schrodingerAt m a a.property.1).symm (stagePositiveOperator a x s
              (Schrodinger.schrodingerAt m a a.property.1 ψ))))) := by
  have h : m=n := dim_eq_of_affineIso e
  subst n
  refine ⟨transportSection e.linearIsometryEquiv (e 0) x,?_,fun a s ψ => ?_⟩
  · exact (deformationStageZero_transport e.linearIsometryEquiv (e 0) x).trans
      (stageOfAffineIso_same e (deformationStageZero m x)).symm
  · exact deformationStagePositive_transport e.linearIsometryEquiv (e 0) x a s ψ

end Bost.Amenable.HigsonKasparov
