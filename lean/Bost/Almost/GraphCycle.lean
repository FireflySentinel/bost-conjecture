module

public import Bost.Almost.GraphOperators
public import Bost.Almost.GraphPair
public import Bost.Lafforgue.Poincare.EquivariantThetaGraph
public import Bost.LocallyCompact.HaarBanachOperator

@[expose] public section

noncomputable section
open scoped ENNReal
open Bost.Analytic

namespace Bost.Lafforgue.Chart

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V]
  (C : Chart V Q)
  {t α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
  (hz : C.regionA t α p)

local notation "B₀" => C.hatPair (s := t) (p := p) (q := q)

theorem augmented_fredholm_adjoint (y : C.EhatLA t α p q) (x : C.EhatA t α p) :
    B₀ ((C.augmentedLeftFredholm (q := q) hz y).val.1) x.val.1 =
      B₀ y.val.1 ((C.augmentedRightFredholm hz x).val.1) := by
  exact graph_fredholm_pairing (fun (w : C.EhatLA t α p q) (z : C.EhatA t α p) => B₀ w.val.1 z.val.1)
    (fun w v z => C.hatPair_add_left w.val.1 v.val.1 z.val.1)
    (fun w z v => C.hatPair_add_right w.val.1 z.val.1 v.val.1)
    (C.augmentedLeftDifferential (q := q) hz) (C.augmentedLeftContraction (q := q) hz)
    (C.augmentedRightDifferential hz) (C.augmentedRightContraction hz)
    (fun w z => C.pairHat_dA (p := p) (q := q) w.val w.property z.val z.property)
    (fun w z => C.JAtop_pair (p := p) (q := q) hz w.val.1 z.val.1) y x

theorem graphClosed_of_inverse {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (D : Submodule ℂ (X × X)) (E : Submodule ℂ (Y × Y)) (f : X →L[ℂ] Y) (g : Y →L[ℂ] X)
    (hgf : ∀ x, g (f x) = x) (hD : ∀ x : X × X, x ∈ D → (f x.1,f x.2) ∈ E)
    (hE : ∀ y : Y × Y, y ∈ E → (g y.1,g y.2) ∈ D) (h : IsClosed (E : Set (Y × Y))) :
    IsClosed (D : Set (X × X)) := by
  have he : (D : Set (X × X)) = (f.prodMap f) ⁻¹' (E : Set (Y × Y)) := by
    ext x
    refine ⟨hD x, fun hx => ?_⟩
    have hx' := hE _ hx
    change (g (f x.1),g (f x.2)) ∈ D at hx'
    rwa [hgf,hgf,Prod.mk.eta] at hx'
  rw [he]
  exact h.preimage (f.prodMap f).continuous

include hz in
theorem isClosed_augmentedRight :
    IsClosed (C.EhatA t α p : Set ((ℂ × C.wLp t p) × (ℂ × C.wLp t p))) :=
  graphClosed_of_inverse (C.EhatA t α p) (C.Ehat (t+α) p) (C.thetaInOp t α p) (C.thetaOutOp t α p)
    (C.thetaOutIn t α p) (C.thetaInGraph (t := t) (α := α) (p := p))
    (C.thetaOutGraph (t := t) (α := α) (p := p)) (C.isClosed_Ehat hz.2.2)

def hatBilinear : (ℂ × C.wLp (-t) q) →L[ℂ] (ℂ × C.wLp t p) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun y => (1/2 : ℂ) • C.hatPairCLM (p := p) y
      map_add' := fun y z => ContinuousLinearMap.ext fun x => by
        change (1/2 : ℂ) * B₀ (y+z) x = (1/2 : ℂ) * B₀ y x + (1/2 : ℂ) * B₀ z x
        rw [C.hatPair_add_left, mul_add]
      map_smul' := fun a y => ContinuousLinearMap.ext fun x => by
        change (1/2 : ℂ) * B₀ (a • y) x = a * ((1/2 : ℂ) * B₀ y x)
        rw [C.hatPair_smul_left]
        ring }
    1 (fun y => ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => by
      change ‖(1/2 : ℂ) * B₀ y x‖ ≤ 1 * ‖y‖ * ‖x‖
      rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      have h := C.norm_hatPair_le y x
      linarith))

theorem hatBilinear_apply (y : ℂ × C.wLp (-t) q) (x : ℂ × C.wLp t p) :
    C.hatBilinear (q := q) y x = (1/2 : ℂ) * B₀ y x := rfl

theorem norm_hatBilinear_le : ‖C.hatBilinear (t := t) (p := p) (q := q)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun y x => ?_
  rw [hatBilinear_apply, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  have h := C.norm_hatPair_le y x
  linarith

theorem augmentedLeft_eq_pairingDualGraph :
    C.EhatLA t α p q = pairingDualGraph (C.hatBilinear (t := t) (p := p) (q := q)) (C.EhatA t α p) := by
  apply Submodule.ext
  intro y
  constructor
  · intro hy x hx
    change C.hatBilinear (q := q) y.2 x.1 = C.hatBilinear (q := q) y.1 x.2
    rw [hatBilinear_apply,hatBilinear_apply,show B₀ y.2 x.1 = B₀ y.1 x.2 from hy x hx]
  · intro hy x hx
    change B₀ y.2 x.1 = B₀ y.1 x.2
    have h := hy x hx
    change C.hatBilinear (q := q) y.2 x.1 = C.hatBilinear (q := q) y.1 x.2 at h
    rw [hatBilinear_apply,hatBilinear_apply] at h
    exact mul_left_cancel₀ (by norm_num : (1/2 : ℂ) ≠ 0) h

theorem isClosed_augmentedLeft :
    IsClosed (C.EhatLA t α p q : Set ((ℂ × C.wLp (-t) q) × (ℂ × C.wLp (-t) q))) := by
  rw [augmentedLeft_eq_pairingDualGraph]
  exact isClosed_pairingDualGraph _ _

def augmentedPairing : C.EhatLA t α p q →L[ℂ] C.EhatA t α p →L[ℂ] ℂ :=
  graphPairingCLM (C.hatBilinear (t := t) (p := p) (q := q)) (C.EhatA t α p) (C.EhatLA t α p q)

@[simp] theorem augmentedPairing_apply (y : C.EhatLA t α p q) (x : C.EhatA t α p) :
    C.augmentedPairing (q := q) y x = (1/2 : ℂ) * B₀ y.val.1 x.val.1 := rfl

abbrev augmentedPair : BanachPair ℂ ℂ :=
  graphBanachPair (C.hatBilinear (t := t) (p := p) (q := q)) (C.EhatA t α p) (C.EhatLA t α p q)
    (C.norm_hatBilinear_le) (C.isClosed_augmentedRight hz) (C.isClosed_augmentedLeft (t := t) (α := α) (p := p) (q := q))

def augmentedOperator : (C.augmentedPair (q := q) hz).Operator := by
  change (C.EhatLA t α p q →L[ℂ] C.EhatLA t α p q) × (C.EhatA t α p →L[ℂ] C.EhatA t α p)
  exact (C.augmentedLeftFredholm hz, C.augmentedRightFredholm hz)

theorem augmentedOperator_module : (C.augmentedPair (q := q) hz).IsModuleOperator (C.augmentedOperator hz) := by
  constructor
  · intro a y
    change C.augmentedLeftFredholm hz (a • y) = a • C.augmentedLeftFredholm hz y
    exact map_smul _ _ _
  · intro a x
    change C.augmentedRightFredholm hz (a • x) = a • C.augmentedRightFredholm hz x
    exact map_smul _ _ _
  · intro (y : C.EhatLA t α p q) (x : C.EhatA t α p)
    change C.augmentedPairing (C.augmentedLeftFredholm hz y) x = C.augmentedPairing y (C.augmentedRightFredholm hz x)
    exact congrArg ((1/2 : ℂ) * ·) (C.augmented_fredholm_adjoint hz y x)


end Bost.Lafforgue.Chart
