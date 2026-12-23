module

public import Bost.LocallyCompact.KasparovCycle
public import Bost.Almost.ScalarCovariance
public import Bost.Lafforgue.Dirac.CompactOrder
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

noncomputable section
open Set Topology ContinuousLinearMap Bost.Analytic
open scoped InnerProductSpace

namespace Bost.Lafforgue

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

abbrev scalarFredholmModule : HilbertModule ℂ ℂ where
  V := H
  right := ContinuousLinearMap.lsmul ℂ ℂ
  right_mul b c x := by change (b*c) • x = c • b • x; rw [mul_comm,mul_smul]
  right_bound := norm_smul_le
  inner := inner ℂ
  inner_add := inner_add_right
  inner_smul := fun r x y => inner_smul_right x y r
  inner_right x y b := by change ⟪x,b • y⟫_ℂ = _; rw [inner_smul_right,mul_comm]
  inner_star x y := inner_conj_symm (𝕜 := ℂ) y x
  inner_positive x := by
    refine ⟨(‖x‖:ℂ),?_⟩
    rw [inner_self_eq_norm_sq_to_K,pow_two]
    change (‖x‖:ℂ) * (‖x‖:ℂ) = star (‖x‖:ℂ) * (‖x‖:ℂ)
    rw [Complex.star_def,Complex.conj_ofReal]
  inner_norm x := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg x)]
  inner_bound := norm_inner_le_norm

local notation "HM" => scalarFredholmModule (H := H)

def scalarAdjointableOperator (T : H →L[ℂ] H) : (HM).adjointable :=
  ⟨T,star T,fun x y => (adjoint_inner_right T x y).symm⟩

theorem scalarAdjointableOperator_star (T : H →L[ℂ] H) :
    (HM).adjointVal (scalarAdjointableOperator T) = star T :=
  ((HM).isAdjoint_adjointVal (scalarAdjointableOperator T)).unique
    (fun x y => (adjoint_inner_right T x y).symm)

theorem scalarHilbert_rankOne (x y : H) :
    (HM).rankOne x y = InnerProductSpace.rankOne ℂ x y :=
  ContinuousLinearMap.ext fun _ => rfl

theorem scalarHilbert_memCompact (T : H →L[ℂ] H) (hT : IsCompactOperator T) :
    T ∈ (HM).compactOperators := by
  change T ∈ closure (Submodule.span ℂ (range fun p : H × H => (HM).rankOne p.1 p.2) : Set _)
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K,hK,hTK⟩ := hT.image_closedBall_subset_compact 1
  obtain ⟨s,hs,hsK⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε/2) (by positivity)
  let V := Submodule.span ℂ s
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ hs
  let P := V.starProjection
  let A := P*T
  have ha : A ∈ Submodule.span ℂ (range fun p : H × H => (HM).rankOne p.1 p.2) := by
    change V.starProjection*T ∈ _
    rw [(stdOrthonormalBasis ℂ V).starProjection_eq_sum_rankOne,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [ContinuousLinearMap.mul_def,InnerProductSpace.rankOne_comp,← scalarHilbert_rankOne]
    exact Submodule.subset_span ⟨(_, _),rfl⟩
  refine ⟨A,ha,?_⟩
  rw [dist_eq_norm]
  have hn : ‖T-A‖ ≤ ε/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hTx : T x ∈ K := hTK ⟨x,by simp [Metric.mem_closedBall,dist_eq_norm,hx],rfl⟩
    have hsx := hsK hTx
    simp only [Set.mem_iUnion] at hsx
    obtain ⟨y,hy,hyx⟩ := hsx
    have hv : y ∈ V := Submodule.subset_span hy
    change ‖T x-P (T x)‖ ≤ ε/2
    rw [← dist_eq_norm,V.dist_starProjection_eq_infDist]
    exact (Metric.infDist_le_dist_of_mem hv).trans (Metric.mem_ball.mp hyx).le
  exact hn.trans_lt (half_lt_self hε)

variable {Q : Type*} [Group Q] [TopologicalSpace Q]
  (U : Q → H ≃ₗᵢ[ℂ] H) (hU₁ : ∀ x, U 1 x = x) (hU₂ : ∀ g h x, U (g*h) x = U g (U h x))

abbrev scalarFredholmEquivariantModule : EquivariantHilbertModule (IsometricAction.trivial : IsometricAction ℂ Q ℂ) where
  hilbert := HM
  act := U
  act_one := hU₁
  act_mul := hU₂
  act_right g x b := (U g).map_smul b x
  act_inner g x y := (U g).inner_map_map x y

local notation "EM" => scalarFredholmEquivariantModule U hU₁ hU₂

def scalarFredholmTranslate (U : Q → H ≃ₗᵢ[ℂ] H) (g : Q) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  (U g).toLinearIsometry.toContinuousLinearMap * T * (U g⁻¹).toLinearIsometry.toContinuousLinearMap

omit [TopologicalSpace Q] in
theorem scalarFredholmTranslate_eq (g : Q) (T : H →L[ℂ] H) :
    (EM).translateMap g T = scalarFredholmTranslate U g T := rfl

variable (Γ F : H →L[ℂ] H)
  (hΓ : IsSelfAdjoint Γ) (hF : IsSelfAdjoint F) (hΓsq : Γ*Γ=1) (hodd : F*Γ= -(Γ*F))
  (hΓG : ∀ g, scalarFredholmTranslate U g Γ = Γ)
  (hFsq : IsCompactOperator (↑(F*F-1) : H → H)) (hFG : ∀ g, IsCompactOperator (↑(scalarFredholmTranslate U g F-F) : H → H))
  (hFC : Continuous fun g => scalarFredholmTranslate U g F)

def continuousScalarFredholmCycle (hStrong : ∀ x : H, Continuous fun g => U g x) (hCount : (HM).CountablyGenerated) :
    ContinuousKasparovCycle (IsometricAction.trivial : IsometricAction ℂ Q ℂ) (IsometricAction.trivial : IsometricAction ℂ Q ℂ) where
  E := EM
  countablyGenerated := hCount
  grading := scalarAdjointableOperator Γ
  grading_star := by
    apply Subtype.ext
    change (HM).adjointVal (scalarAdjointableOperator Γ) = Γ
    exact (scalarAdjointableOperator_star Γ).trans hΓ.star_eq
  grading_square := Subtype.ext hΓsq
  grading_equivariant g := Subtype.ext ((scalarFredholmTranslate_eq U hU₁ hU₂ g Γ).trans (hΓG g))
  representation := scalarRepresentation H
  representation_star a x y := by
    exact ((HM).inner_smul_left a x y).trans ((HM).inner_smul (star a) x y).symm
  representation_bound := scalarRepresentation_bound H
  representation_even a := ContinuousLinearMap.ext fun x => Γ.map_smul a x
  representation_equivariant g a := by
    apply ContinuousLinearMap.ext
    intro x
    change (EM).act g (a • (EM).act g⁻¹ x) = a • x
    rw [((EM).act g).map_smul,(EM).act_inv]
  operator := scalarAdjointableOperator F
  operator_odd := Subtype.ext (by
    change Γ*F = -(F*Γ)
    rw [hodd,neg_neg])
  compact_commutator a := by
    change F * scalarRepresentation H a - scalarRepresentation H a * F ∈ _
    rw [show F * scalarRepresentation H a = scalarRepresentation H a*F from
      ContinuousLinearMap.ext fun x => F.map_smul a x,sub_self]
    exact (HM).compactOperators.zero_mem
  compact_square a := scalarHilbert_memCompact _ (Dirac.isCompactOperator_mul_right hFsq _)
  compact_adjoint a := by
    change (F-(HM).adjointVal (scalarAdjointableOperator F)) * scalarRepresentation H a ∈ _
    rw [scalarAdjointableOperator_star,hF.star_eq,sub_self,zero_mul]
    exact (HM).compactOperators.zero_mem
  compact_equivariance g a := by
    change (scalarFredholmTranslate U g F-F) * scalarRepresentation H a ∈ _
    exact scalarHilbert_memCompact _ (Dirac.isCompactOperator_mul_right (hFG g) _)
  continuous_domain := ⟨fun _ => continuous_const⟩
  continuous_codomain := ⟨fun _ => continuous_const⟩
  continuous_module := ⟨hStrong⟩
  continuous_equivariance_defect a := by
    change Continuous (fun g => (scalarFredholmTranslate U g F-F) * scalarRepresentation H a)
    exact (hFC.sub continuous_const).mul continuous_const

end Bost.Lafforgue
