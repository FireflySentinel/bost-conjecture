module

public import Bost.KK.BottTensorCompact
public import Bost.Criterion.Universal.HilbertTensorCorner
public import Bost.Criterion.Universal.Morita
public import Bost.KK.BottTensorAmp
public import Bost.KK.Suspension
public import Bost.KK.Descent.Factorization.SplitCycle
public import Bost.Criterion.Universal.HilbertTensorAction
public import Bost.Analytic.HilbertModuleCountableGeneration

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Set Filter
open scoped ZeroAtInfty unitInterval BoundedContinuousFunction Matrix.Norms.L2Operator InnerProductSpace

namespace Bost.KK.BottScalarCycle

open Analytic Statement Criterion Criterion.Universal BottTensor Suspension
open Factorization.Kernel



universe u v

set_option Elab.async false



variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [SeparableSpace H] (v₀ : H) (hv : ‖v₀‖=1)

abbrev spinorSpace : GHilbertSpace 𝕜 G where
  H := H
  U := 1
  isUnitary _ := by simp
  continuous _ := continuous_const
  unit := v₀
  norm_unit := hv

local notation "A" => X.alg.carrier
local notation "M" => selfHilbertModule (𝕜 := 𝕜) (B := X.alg.carrier)

local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩

abbrev tensorModule : EquivariantHilbertModule X.alg.action :=
  HilbertTensor.equivariant (spinorSpace (G:=G) H v₀ hv) (selfEquivariantModule X.alg.action)

local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) M H

local instance : (selfEquivariantModule X.alg.action).StronglyContinuous :=
  ⟨fun x => IsometricAction.StronglyContinuous.continuous_orbit (α := X.alg.action) x⟩

instance : (tensorModule X H v₀ hv).StronglyContinuous := HilbertTensor.moduleContinuous _ _

instance : SeparableSpace (L).V := HilbertTensor.separableSpace M H

local instance : StarRing (L).adjointable :=
  HilbertModule.instStarRingSubtypeContinuousLinearMapIdVMemSubalgebraAdjointable L

omit [CompleteSpace H] in
theorem tensor_countablyGenerated : (L).CountablyGenerated := by
  let x := denseSeq ((L).V)
  let S := Submodule.span 𝕜 {z : (L).V | ∃ (n : ℕ) (b : A), (L).right b (x n) = z}
  have hr (b : A) (v : (L).V) : (L).right b v ∈ S.topologicalClosure := by
    change (L).right b v ∈ (S.topologicalClosure : Set (L).V)
    rw [Submodule.topologicalClosure_coe]
    exact map_mem_closure (f := (L).right b) ((L).right b).continuous (denseRange_denseSeq _ v)
      (fun _ h => by
        rcases h with ⟨n,rfl⟩
        exact Submodule.subset_span ⟨n,b,rfl⟩)
  have ht (v : H) (b : A) : HilbertTensor.tmul M H v b ∈ S.topologicalClosure := by
    let F := HilbertTensor.tmul M H v
    have hspan : Submodule.span 𝕜 (range fun p : A × A => p.1 * star p.2) ≤
        S.topologicalClosure.comap F.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨a,c⟩,rfl⟩
      change F (a * star c) ∈ S.topologicalClosure
      rw [show F (a * star c) = (L).right (star c) (F a) from
        (HilbertTensor.right_tmul_eq M H (star c) v a).symm]
      exact hr _ _
    exact closure_minimal (fun a ha => hspan ha)
      ((Submodule.isClosed_topologicalClosure S).preimage F.continuous)
      (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 b)
  refine ⟨x,fun v => ?_⟩
  change v ∈ closure (S : Set (L).V)
  rw [← Submodule.topologicalClosure_coe]
  apply closure_minimal (t := (S.topologicalClosure : Set (L).V))
    (s := ((Submodule.span 𝕜 (range fun p : H × A => HilbertTensor.tmul M H p.1 p.2) : Submodule 𝕜 (L).V) : Set (L).V))
    _ (Submodule.isClosed_topologicalClosure S) ((HilbertTensor.dense_span_tmul M H) v)
  exact Submodule.span_le.mpr (by rintro _ ⟨⟨v,b⟩,rfl⟩; exact ht v b)

def ampHom : (H →L[𝕜] H) →⋆ₐ[𝕜] (L).adjointable := scalarAmpCLM' H A M

def matrixAmp (T : H →L[𝕜] H) : (L).adjointable := ampHom X H T

def repBase : A →⋆ₙₐ[𝕜] (L).adjointable :=
  ((coeffAmp H A M).toNonUnitalStarAlgHom).comp (fullLeftHom X)

omit [SeparableSpace H] [CompleteSpace H] in
theorem repBase_norm_le (a : A) : ‖repBase X H a‖ ≤ ‖a‖ :=
  (coeffAmp_norm_le H A M (fullLeftHom X a)).trans (fullLeft_norm (X := X) a)

def repBaseCLM : A →L[𝕜] ((L).V →L[𝕜] (L).V) :=
  ({toFun a := (repBase X H a).val
    map_add' a b := by rw [map_add]; rfl
    map_smul' c a := by rw [map_smul]; rfl} : A →ₗ[𝕜] _).mkContinuous 1
      (fun a => by rw [one_mul]; exact repBase_norm_le X H a)

omit [SeparableSpace H] in
theorem matrixAmp_tmul (T : H →L[𝕜] H) (v : H) (a : A) :
    (matrixAmp X H T).val (HilbertTensor.tmul M H v a) =
      HilbertTensor.tmul M H (T v) a := scalarAmpCLM'_tmul H A M T v a

omit [SeparableSpace H] [CompleteSpace H] in
theorem repBase_tmul (a n : A) (v : H) :
    (repBase X H a).val (HilbertTensor.tmul M H v n) = HilbertTensor.tmul M H v (a*n) := by
  rw [repBase]
  apply coeffAmp_tmul

omit [SeparableSpace H] in
theorem matrixAmp_commute_repBase (T : H →L[𝕜] H) (a : A) :
    Commute (matrixAmp X H T) (repBase X H a) :=
by
  apply Subtype.ext
  apply HilbertTensor.ext_tmul M H
  intro v n
  change (matrixAmp X H T).val ((repBase X H a).val (HilbertTensor.tmul M H v n)) =
    (repBase X H a).val ((matrixAmp X H T).val (HilbertTensor.tmul M H v n))
  rw [repBase_tmul,matrixAmp_tmul,matrixAmp_tmul,repBase_tmul]

theorem tensor_act_tmul (g : G) (v : H) (n : A) :
    (tensorModule X H v₀ hv).act g (HilbertTensor.tmul M H v n) =
      HilbertTensor.tmul M H v (X.alg.action g n) := by
  exact HilbertTensor.act_tmul (spinorSpace (G:=G) H v₀ hv) (selfEquivariantModule X.alg.action) g v n

theorem matrixAmp_act (g : G) (T : H →L[𝕜] H) (w : (L).V) :
    (tensorModule X H v₀ hv).act g ((matrixAmp X H T).val w) =
      (matrixAmp X H T).val ((tensorModule X H v₀ hv).act g w) := by
  let actMap := ((tensorModule X H v₀ hv).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (matrixAmp X H T).val = (matrixAmp X H T).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X H v₀ hv).act g ((matrixAmp X H T).val (HilbertTensor.tmul M H v n)) =
      (matrixAmp X H T).val ((tensorModule X H v₀ hv).act g (HilbertTensor.tmul M H v n))
    rw [matrixAmp_tmul,tensor_act_tmul,tensor_act_tmul,matrixAmp_tmul]
  exact DFunLike.congr_fun he w

theorem repBase_act (g : G) (a : A) (w : (L).V) :
    (tensorModule X H v₀ hv).act g ((repBase X H a).val w) =
      (repBase X H (X.alg.action g a)).val ((tensorModule X H v₀ hv).act g w) := by
  let actMap := ((tensorModule X H v₀ hv).act g).toLinearIsometry.toContinuousLinearMap
  have he : actMap.comp (repBase X H a).val = (repBase X H (X.alg.action g a)).val.comp actMap := by
    apply HilbertTensor.ext_tmul M H
    intro v n
    change (tensorModule X H v₀ hv).act g ((repBase X H a).val (HilbertTensor.tmul M H v n)) =
      (repBase X H (X.alg.action g a)).val ((tensorModule X H v₀ hv).act g (HilbertTensor.tmul M H v n))
    rw [repBase_tmul,tensor_act_tmul,tensor_act_tmul,repBase_tmul,map_mul]
  exact DFunLike.congr_fun he w

def representation : A →ₙₐ[𝕜] ((L).V →L[𝕜] (L).V) where
  toFun a := (repBase X H a).val
  map_zero' := by rw [map_zero]; rfl
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl
  map_mul' a b := by rw [map_mul]; rfl

theorem amp_equivariant (g : G) (T : H →L[𝕜] H) :
    (tensorModule X H v₀ hv).translate g (matrixAmp X H T) = matrixAmp X H T := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro w
  change (tensorModule X H v₀ hv).act g ((matrixAmp X H T).val
    ((tensorModule X H v₀ hv).act g⁻¹ w)) = (matrixAmp X H T).val w
  rw [matrixAmp_act,← (tensorModule X H v₀ hv).act_mul,mul_inv_cancel,(tensorModule X H v₀ hv).act_one]

theorem representation_equivariant (g : G) (a : A) :
    (tensorModule X H v₀ hv).translateMap g (representation X H a) =
      representation X H (X.alg.action g a) := by
  apply ContinuousLinearMap.ext
  intro w
  change (tensorModule X H v₀ hv).act g ((repBase X H a).val
    ((tensorModule X H v₀ hv).act g⁻¹ w)) = (repBase X H (X.alg.action g a)).val w
  rw [repBase_act,← (tensorModule X H v₀ hv).act_mul,mul_inv_cancel,(tensorModule X H v₀ hv).act_one]

omit [SeparableSpace H] in
theorem amp_compact_square (F : H →L[𝕜] H) (hF : IsCompactOperator (F*F-1 : H →L[𝕜] H)) (a : A) :
    (((matrixAmp X H F).val * (matrixAmp X H F).val - 1) * representation X H a) ∈ (L).compactOperators := by
  have he : (matrixAmp X H F).val * (matrixAmp X H F).val - 1 =
      (matrixAmp X H (F*F-1)).val := by
    have h := congrArg Subtype.val ((ampHom X H).map_sub (F*F) 1)
    change (ampHom X H (F*F-1)).val = _ at h
    rw [map_mul,map_one] at h
    exact h.symm
  rw [he]
  change (scalarAmpCLM' H A M (F*F-1)).val *
    (coeffAmp H A M (fullLeftHom X a)).val ∈ _
  apply scalarCoeffAmpCompact H A M
  · exact compactOperator_mem_scalar H _ hF
  · exact selfLeft_mem_compact (RealCStar.mem_closure_span_mul_star_rclike X.admissible.2.1 a)

structure FredholmData where
  grading : H →L[𝕜] H
  operator : H →L[𝕜] H
  grading_star : star grading = grading
  grading_square : grading*grading = 1
  operator_star : star operator = operator
  operator_odd : grading*operator = -(operator*grading)
  compact_square : IsCompactOperator (operator*operator-1 : H →L[𝕜] H)

variable (D : FredholmData (𝕜:=𝕜) H)

omit [SeparableSpace H] in
theorem grading_star_amp : star (matrixAmp X H D.grading) = matrixAmp X H D.grading := by
  change star (ampHom X H D.grading) = _
  rw [← map_star,D.grading_star]
  rfl

omit [SeparableSpace H] in
theorem grading_square_amp : matrixAmp X H D.grading * matrixAmp X H D.grading = 1 := by
  change ampHom X H D.grading * ampHom X H D.grading = 1
  rw [← map_mul,D.grading_square,map_one]

omit [SeparableSpace H] in
theorem operator_star_amp : star (matrixAmp X H D.operator) = matrixAmp X H D.operator := by
  change star (ampHom X H D.operator) = _
  rw [← map_star,D.operator_star]
  rfl

omit [SeparableSpace H] in
theorem operator_odd_amp : matrixAmp X H D.grading * matrixAmp X H D.operator =
    -(matrixAmp X H D.operator * matrixAmp X H D.grading) := by
  change ampHom X H D.grading * ampHom X H D.operator = -(ampHom X H D.operator * ampHom X H D.grading)
  rw [← map_mul,← map_mul,← map_neg,D.operator_odd]

omit [SeparableSpace H] in
theorem representation_even (a : A) :
    (matrixAmp X H D.grading).val * representation X H a =
    representation X H a * (matrixAmp X H D.grading).val :=
  congrArg Subtype.val (matrixAmp_commute_repBase X H D.grading a).eq

omit [SeparableSpace H] in
theorem operator_commutes (a : A) :
    (matrixAmp X H D.operator).val * representation X H a =
    representation X H a * (matrixAmp X H D.operator).val :=
  congrArg Subtype.val (matrixAmp_commute_repBase X H D.operator a).eq

omit [SeparableSpace H] [CompleteSpace H] in
theorem representation_star (a : A) : (L).IsAdjoint (representation X H a) (representation X H (star a)) := by
  change (L).IsAdjoint (repBase X H a).val (repBase X H (star a)).val
  rw [map_star]
  exact (L).isAdjoint_star _

theorem operator_translateMap (g : G) :
    (tensorModule X H v₀ hv).translateMap g (matrixAmp X H D.operator).val =
      (matrixAmp X H D.operator).val :=
  congrArg Subtype.val (amp_equivariant X H v₀ hv g D.operator)

def cycle : X.Cycle X where
  E := tensorModule X H v₀ hv
  countablyGenerated := tensor_countablyGenerated X H
  grading := matrixAmp X H D.grading
  grading_star := grading_star_amp X H D
  grading_square := grading_square_amp X H D
  grading_equivariant g := amp_equivariant X H v₀ hv g D.grading
  representation := representation X H
  representation_star := representation_star X H
  representation_bound := repBase_norm_le X H
  representation_even := representation_even X H D
  representation_equivariant := representation_equivariant X H v₀ hv
  operator := matrixAmp X H D.operator
  operator_odd := operator_odd_amp X H D
  compact_commutator a := by rw [operator_commutes X H D a,sub_self]; exact Submodule.zero_mem _
  compact_square := amp_compact_square X H D.operator D.compact_square
  compact_adjoint a := by rw [operator_star_amp X H D,sub_self,zero_mul]; exact Submodule.zero_mem _
  compact_equivariance g a := by rw [operator_translateMap X H v₀ hv D g,sub_self,zero_mul]; exact Submodule.zero_mem _
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    change Continuous (fun g : G => ((tensorModule X H v₀ hv).translateMap g (matrixAmp X H D.operator).val -
      (matrixAmp X H D.operator).val) * representation X H a)
    have e : (fun g : G => ((tensorModule X H v₀ hv).translateMap g (matrixAmp X H D.operator).val -
      (matrixAmp X H D.operator).val) * representation X H a) = fun _ : G => (0 : (L).V →L[𝕜] (L).V) := by
      funext g
      rw [operator_translateMap X H v₀ hv D g,sub_self,zero_mul]
    rw [e]
    exact continuous_const

end Bost.KK.BottScalarCycle
