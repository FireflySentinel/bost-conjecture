module

public import Bost.Almost.CliffordFibre
public import Bost.Lafforgue.Poincare.ActionCont
public import Bost.Lafforgue.Poincare.ActionPairing
public import Bost.LocallyCompact.C0SectionAction

@[expose] public noncomputable section

open ContinuousLinearMap MeasureTheory Filter Topology
open Bost.Lafforgue
open scoped InnerProductSpace ZeroAtInfty

namespace Bost.Lafforgue.Chart

open Bost.Lafforgue.Dirac

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Q : Type} [Group Q] [TopologicalSpace Q] [MulAction Q V] (C : Chart V Q)

local instance lamNormedAdd : NormedAddCommGroup (Lam V) :=
  inferInstanceAs (NormedAddCommGroup (PiLp 2 fun k : Fin (Module.finrank ℝ V + 1) => Fib V k))
local instance lamNormedSpace : NormedSpace ℂ (Lam V) :=
  inferInstanceAs (NormedSpace ℂ (PiLp 2 fun k : Fin (Module.finrank ℝ V + 1) => Fib V k))

def tangentPullback (g : Q) (x : V) : V ≃ₗᵢ[ℝ] V := by
  let L : V →ₗᵢ[ℝ] V := ⟨(C.pt_L g x).toLinearMap, C.pt_norm_L g x⟩
  exact LinearIsometryEquiv.ofSurjective L (LinearMap.surjective_of_injective L.injective)

def lamTransport (g : Q) (x : V) : Lam V ≃ₗᵢ[ℂ] Lam V :=
  lamIso (C.tangentPullback g x).symm

theorem lamTransport_apply (g : Q) (x : V) (a : Lam V) :
    C.lamTransport g x a = C.actRaw g (fun _ => a) x := by
  rw [C.pt_actRaw_eq]
  rfl

theorem lamTransport_one (x : V) : C.lamTransport 1 x = LinearIsometryEquiv.refl ℂ (Lam V) := by
  apply LinearIsometryEquiv.ext
  intro a
  rw [C.lamTransport_apply, actRaw, pt_act_one, C.frmT_unfrm]
  rfl

theorem lamTransport_mul (g h : Q) (x : V) :
    C.lamTransport (g*h) x = (C.lamTransport h (g⁻¹ • x)).trans (C.lamTransport g x) := by
  apply LinearIsometryEquiv.ext
  intro a
  change C.lamTransport (g*h) x a = C.lamTransport g x (C.lamTransport h (g⁻¹ • x) a)
  rw [C.lamTransport_apply, ← C.pt_actRaw_mul, C.pt_actRaw_eq, C.lamTransport_apply h]
  rfl

theorem lamTransport_symm (g : Q) (x : V) :
    (C.lamTransport g x).symm = C.lamTransport g⁻¹ (g⁻¹ • x) := by
  apply LinearIsometryEquiv.ext
  intro a
  apply (C.lamTransport g x).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  change a = ((C.lamTransport g⁻¹ (g⁻¹ • x)).trans (C.lamTransport g x)) a
  rw [← C.lamTransport_mul, mul_inv_cancel, C.lamTransport_one]
  rfl

theorem continuous_lamTransport : Continuous fun p : Q × V =>
    (C.lamTransport p.1 p.2).toLinearIsometry.toContinuousLinearMap := by
  let U : Q × V → (Lam V →L[ℂ] Lam V) := fun p =>
    (C.lamTransport p.1 p.2).toLinearIsometry.toContinuousLinearMap
  let : FiniteDimensional ℂ (Lam V) := instFiniteDimensionalLam
  refine (continuous_clm_apply (f := U)).mpr fun a => ?_
  exact (C.pt_continuous_actRaw (continuous_const : Continuous fun _ : V => a)).congr
    (fun p => (C.lamTransport_apply p.1 p.2 a).symm)

def cliffordTransport (g : Q) (x : V) : CliffordFibre V →⋆ₐ[ℂ] CliffordFibre V :=
  cliffordOrthogonalHom (C.tangentPullback g x).symm

theorem cliffordTransport_one (x : V) (T : ↥(ClAlg V)) : C.cliffordTransport 1 x T = T := by
  apply Subtype.ext
  change (C.lamTransport 1 x).conjStarAlgEquiv T.val = T.val
  rw [C.lamTransport_one, LinearIsometryEquiv.conjStarAlgEquiv_refl]
  rfl

theorem cliffordTransport_mul (g h : Q) (x : V) (T : ↥(ClAlg V)) :
    C.cliffordTransport (g*h) x T = C.cliffordTransport g x (C.cliffordTransport h (g⁻¹ • x) T) := by
  apply Subtype.ext
  change (C.lamTransport (g*h) x).conjStarAlgEquiv T.val =
    (C.lamTransport g x).conjStarAlgEquiv ((C.lamTransport h (g⁻¹ • x)).conjStarAlgEquiv T.val)
  rw [C.lamTransport_mul, LinearIsometryEquiv.conjStarAlgEquiv_trans, StarAlgEquiv.trans_apply]

theorem cliffordTransport_norm (g : Q) (x : V) (T : ↥(ClAlg V)) :
    ‖C.cliffordTransport g x T‖ = ‖T‖ :=
  cliffordOrthogonalHom_norm (C.tangentPullback g x).symm T

theorem lamTransport_grade (g : Q) (x : V) (a : Lam V) :
    lamGrading V (C.lamTransport g x a) = C.lamTransport g x (lamGrading V a) := by
  change lamGrading V (pt_trL (C.pt_L g x) a) = pt_trL (C.pt_L g x) (lamGrading V a)
  apply PiLp.ext
  intro k
  rw [lamGrading_apply]
  change degreeSign k.val • pt_trF (C.pt_L g x) (a k) =
    pt_trF (C.pt_L g x) ((lamGrading V a) k)
  rw [lamGrading_apply, pt_trF_smul]

theorem cliffordTransport_grade (g : Q) (x : V) (T : ↥(ClAlg V)) :
    cliffordGrade V (C.cliffordTransport g x T) = C.cliffordTransport g x (cliffordGrade V T) := by
  apply Subtype.ext
  change (lamGrading V).conjStarAlgEquiv ((C.lamTransport g x).conjStarAlgEquiv T.val) =
    (C.lamTransport g x).conjStarAlgEquiv ((lamGrading V).conjStarAlgEquiv T.val)
  have h : (C.lamTransport g x).trans (lamGrading V) = (lamGrading V).trans (C.lamTransport g x) :=
    LinearIsometryEquiv.ext (C.lamTransport_grade g x)
  exact congrArg (fun U : Lam V ≃ₗᵢ[ℂ] Lam V => U.conjStarAlgEquiv T.val) h

theorem continuous_cliffordTransport [IsTopologicalGroup Q] : Continuous fun p : (Q × V) × ↥(ClAlg V) =>
    C.cliffordTransport p.1.1 p.1.2 p.2 := by
  apply Continuous.subtype_mk
  let U : Q × V → (Lam V →L[ℂ] Lam V) :=
    fun p => (C.lamTransport p.1 p.2).toLinearIsometry.toContinuousLinearMap
  have hU : Continuous U := C.continuous_lamTransport
  have hInv : Continuous (fun p : (Q × V) × ↥(ClAlg V) => U (p.1.1⁻¹, p.1.1⁻¹ • p.1.2)) :=
    hU.comp ((continuous_fst.comp continuous_fst).inv.prodMk (C.pt_continuous_inv_smul.comp continuous_fst))
  have hc := (hU.comp (continuous_fst : Continuous (Prod.fst : (Q × V) × ↥(ClAlg V) → Q × V))).clm_comp
    ((continuous_subtype_val.comp continuous_snd).clm_comp hInv)
  refine hc.congr fun p => ?_
  change U p.1 ∘L (p.2.val ∘L U (p.1.1⁻¹, p.1.1⁻¹ • p.1.2)) =
    (C.lamTransport p.1.1 p.1.2).conjStarAlgEquiv p.2.val
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply, C.lamTransport_symm]
  rfl

variable [IsTopologicalGroup Q]

local notation "CF" => CliffordFibre V
local notation "CS" => C₀(V, CF)
local instance : CStarAlgebra CF := cliffordFibreCStar V
local instance : NonUnitalCStarAlgebra CF := @CStarAlgebra.toNonUnitalCStarAlgebra CF (cliffordFibreCStar V)

abbrev cliffordSectionGrade : CS →⋆ₙₐ[ℂ] CS :=
  Bost.LocallyCompact.sectionHom (X := V) (A := CF) (B := CF)
    (cliffordGrade V).toNonUnitalStarAlgHom (continuous_cliffordGrade (V := V))

@[simp] theorem cliffordSectionGrade_apply (f : CS) (x : V) :
    cliffordSectionGrade (V := V) f x = cliffordGrade V (f x) := rfl

theorem cliffordSectionGrade_square (f : CS) :
    cliffordSectionGrade (V := V) (cliffordSectionGrade (V := V) f) = f :=
  ZeroAtInftyContinuousMap.ext fun x => cliffordGrade_square (f x)

def cliffordSectionTransport : Bost.LocallyCompact.SectionTransport Q V CF where
  transport g x := (C.cliffordTransport g x).toNonUnitalStarAlgHom
  transport_one := C.cliffordTransport_one
  transport_mul := C.cliffordTransport_mul
  transport_norm := C.cliffordTransport_norm
  continuous_transport := C.continuous_cliffordTransport

def cliffordAction : IsometricAction ℂ Q CS :=
  let : ContinuousSMul Q V := ⟨C.continuous_smul⟩
  C.cliffordSectionTransport.action

@[simp] theorem cliffordAction_apply (g : Q) (f : CS) (x : V) :
    C.cliffordAction g f x = C.cliffordTransport g x (f (g⁻¹ • x)) := rfl

theorem cliffordAction_grade (g : Q) (f : CS) :
    cliffordSectionGrade (V := V) (C.cliffordAction g f) = C.cliffordAction g (cliffordSectionGrade (V := V) f) :=
  ZeroAtInftyContinuousMap.ext fun x => C.cliffordTransport_grade g x (f (g⁻¹ • x))

instance cliffordAction_preservesStar : C.cliffordAction.PreservesStar :=
  let : ContinuousSMul Q V := ⟨C.continuous_smul⟩
  Bost.LocallyCompact.SectionTransport.preservesStar C.cliffordSectionTransport

instance cliffordAction_stronglyContinuous [LocallyCompactSpace Q] : C.cliffordAction.StronglyContinuous :=
  let : ContinuousSMul Q V := ⟨C.continuous_smul⟩
  Bost.LocallyCompact.SectionTransport.stronglyContinuous C.cliffordSectionTransport

end Bost.Lafforgue.Chart
