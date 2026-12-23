module

public import Bost.Almost.CliffordProductCore
public import Bost.MeyerNest.CliffordAveragedProduct
public import Bost.MeyerNest.CliffordSectionGrading

@[expose] public noncomputable section

open Bost.Analytic Bost.Lafforgue.Dirac ContinuousLinearMap MeasureTheory
open scoped ENNReal InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Chart

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Q G : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  [Group G] [TopologicalSpace G] (C : Chart V Q)

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V,CF)
local notation "L2" => Lp (Lam V) 2 C.vol
local instance cliffordHilbertExponent : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance cliffordHilbertInner : InnerProductSpace ℂ L2 := MeasureTheory.L2.innerProductSpace
local instance cliffordHilbertComplete : CompleteSpace L2 := MeasureTheory.Lp.instCompleteSpace

variable (Γ : (CliffordFibre V)) (hΓ : star Γ = Γ) (hΓsq : Γ*Γ = 1)
  (hGrade : ∀ b : (CliffordFibre V), Γ*b*Γ = cliffordGrade V b)

def cliffordHilbertMultiplier : L2 →L[ℂ] L2 :=
  C.hilbertPointField 0 (fun _ => Γ.val) continuous_const (norm_nonneg Γ.val) (fun _ => le_rfl)

local notation "J" => C.cliffordHilbertMultiplier Γ

theorem cliffordHilbertMultiplier_coe (u : L2) :
    ((J u : L2) : V → Lam V) =ᵐ[C.vol] fun x => Γ.val (u x) :=
  C.hilbertPointField_coe 0 (fun _ => Γ.val) continuous_const (norm_nonneg Γ.val) (fun _ => le_rfl) u

include hΓ in
theorem cliffordHilbertMultiplier_star : star J = J := by
  unfold cliffordHilbertMultiplier
  rw [C.hilbertPointField_star]
  apply C.hilbertPointField_congr
  intro x
  exact congrArg Subtype.val hΓ

include hΓsq in
theorem cliffordHilbertMultiplier_square (u : L2) : J (J u) = u := by
  apply Lp.ext
  filter_upwards [C.cliffordHilbertMultiplier_coe Γ (J u),C.cliffordHilbertMultiplier_coe Γ u]
    with x hx hu
  rw [hx,hu]
  exact DFunLike.congr_fun (congrArg Subtype.val hΓsq) (u x)

def cliffordHilbertIsometry : L2 →ₗᵢ[ℂ] L2 where
  toLinearMap := (J).toLinearMap
  norm_map' := (norm_map_iff_adjoint_comp_self J).mpr (by
    rw [← star_eq_adjoint,C.cliffordHilbertMultiplier_star Γ hΓ]
    exact ContinuousLinearMap.ext (C.cliffordHilbertMultiplier_square Γ hΓsq))

theorem cliffordHilbertMultiplier_left (f : CS) (u : L2) :
    C.cliffordMultiply (cliffordLeftSection Γ f) u = J (C.cliffordMultiply f u) := by
  apply Lp.ext
  filter_upwards [C.cliffordMultiply_coe (cliffordLeftSection Γ f) u,C.cliffordMultiply_coe f u,
    C.cliffordHilbertMultiplier_coe Γ (C.cliffordMultiply f u)] with x hx hy hz
  rw [hx,cliffordLeftSection_apply,hz,hy]
  rfl

theorem cliffordHilbertMultiplier_right (f : CS) (u : L2) :
    C.cliffordMultiply (cliffordRightSectionIsometry Γ hΓ hΓsq f) u = C.cliffordMultiply f (J u) := by
  apply Lp.ext
  filter_upwards [C.cliffordMultiply_coe (cliffordRightSectionIsometry Γ hΓ hΓsq f) u,
    C.cliffordMultiply_coe f (J u),C.cliffordHilbertMultiplier_coe Γ u] with x hx hy hz
  rw [hx,cliffordRightSectionIsometry_apply,hy,hz]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
include hΓsq hGrade in
theorem cliffordLeftSection_grade (f : CS) :
    cliffordSectionGrade (V:=V) (cliffordLeftSection Γ f) =
      cliffordLeftSection Γ (cliffordSectionGrade (V:=V) f) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    change cliffordGrade V (Γ*f x) = Γ*cliffordGrade V (f x)
    rw [map_mul,cliffordGrade_parityUnitary Γ hΓsq hGrade]

omit [MeasurableSpace V] [BorelSpace V] in
include hΓsq hGrade in
theorem cliffordLeftSection_eq_right_grade (f : CS) :
    cliffordLeftSection Γ f = cliffordRightSectionIsometry Γ hΓ hΓsq (cliffordSectionGrade (V:=V) f) :=
  ZeroAtInftyContinuousMap.ext fun x => by
    change Γ*f x = cliffordGrade V (f x)*Γ
    rw [← hGrade,mul_assoc (Γ*f x),hΓsq,mul_one]

include hΓsq hGrade in
theorem cliffordHilbertMultiplier_parity [IsTopologicalGroup Q] (u : L2) :
    J (C.deRhamHilbertParity u) = C.deRhamHilbertParity (J u) := by
  apply Lp.ext
  filter_upwards [C.cliffordHilbertMultiplier_coe Γ (C.deRhamHilbertParity u),C.deRhamHilbertParity_coe u,
    C.deRhamHilbertParity_coe (J u),C.cliffordHilbertMultiplier_coe Γ u] with x h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄]
  have h := DFunLike.congr_fun (congrArg Subtype.val (cliffordGrade_parityUnitary Γ hΓsq hGrade))
    ((lamGrading V) (u x))
  change (lamGrading V).conjStarAlgEquiv Γ.val ((lamGrading V) (u x)) =
    Γ.val ((lamGrading V) (u x)) at h
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply] at h
  exact h.symm

private theorem deRhamHilbertAct_lamTransport (g : Q) (u : L2) :
    (C.deRhamHilbertAct g u : V → Lam V) =ᵐ[C.vol]
      fun x => C.lamTransport g x (u (g⁻¹ • x)) := by
  refine (C.deRhamHilbertAct_coe g u).trans (.of_forall fun x => ?_)
  rw [C.pt_actRaw_eq]
  have h := C.lamTransport_apply g x (u (g⁻¹ • x))
  rw [C.pt_actRaw_eq] at h
  exact h.symm

theorem cliffordHilbertMultiplier_equivariant (g : Q) (hfix : ∀ x, C.cliffordTransport g x Γ = Γ)
    (u : L2) : J (C.deRhamHilbertAct g u) = C.deRhamHilbertAct g (J u) := by
  apply Lp.ext
  have hu := (C.measurePreserving_smul g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (C.cliffordHilbertMultiplier_coe Γ u)
  filter_upwards [C.cliffordHilbertMultiplier_coe Γ (C.deRhamHilbertAct g u),C.deRhamHilbertAct_lamTransport g u,
    C.deRhamHilbertAct_lamTransport g (J u),hu] with x h₁ h₂ h₃ h₄
  have ht (v : Lam V) : C.lamTransport g x (Γ.val v) = Γ.val (C.lamTransport g x v) := by
    have h := DFunLike.congr_fun (congrArg Subtype.val (hfix x)) (C.lamTransport g x v)
    change (C.lamTransport g x).conjStarAlgEquiv Γ.val (C.lamTransport g x v) = _ at h
    rwa [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply] at h
  rw [h₁,h₂,h₃,show J u (g⁻¹ • x) = Γ.val (u (g⁻¹ • x)) from h₄,ht]

variable [IsTopologicalGroup Q] [LocallyCompactSpace Q] {s : ℝ} (hs : C.region s 2)
  (q : G →* Q) (hq : Continuous q)
  (hfix : ∀ g : G, ∀ x : V, C.cliffordTransport (q g) x Γ = Γ)

local notation "d" => Analytic.GradedKasparovCycle.pullbackGroup (C.cliffordDirac hs) q hq
local notation "j" => C.cliffordHilbertIsometry Γ hΓ hΓsq

def cliffordLeftGradingInvolution : MeyerNest.LeftGradingInvolution d where
  map := j
  square := C.cliffordHilbertMultiplier_square Γ hΓsq
  inner u v := (LinearMap.norm_map_iff_inner_map_map (j).toLinearMap).mp (j).norm_map u v
  equivariant g := C.cliffordHilbertMultiplier_equivariant Γ (q g) (hfix g)
  grading := C.cliffordHilbertMultiplier_parity Γ hΓsq hGrade
  representation f u :=
    (C.cliffordHilbertMultiplier_left Γ f u).symm.trans
      ((congrArg (fun g => C.cliffordMultiply g u)
        (cliffordLeftSection_eq_right_grade Γ hΓ hΓsq hGrade f)).trans
        (C.cliffordHilbertMultiplier_right Γ hΓ hΓsq (cliffordSectionGrade (V:=V) f) u))

end Bost.Lafforgue.Chart
