module
public import Bost.KK.BottScalarCorner
public import Bost.KK.BottFixedOperator
@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace
namespace Bost.KK.BottScalarCycle
open Analytic Statement Criterion Criterion.Universal Bost.KK.Group
universe u v
variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  (X : Obj.{u} 𝕜 G) (H : Type) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [SeparableSpace H] (v₀ : H) (hv : ‖v₀‖=1)

local notation "A" => X.alg.carrier
local notation "BaseM" => selfHilbertModule (𝕜 := 𝕜) (B := A)
local notation "L" => HilbertTensor.hilb (𝕜 := 𝕜) BaseM H
local notation "C" => vacuumCorner X H v₀ hv
local notation "P" => CornerData.complementProjection C
local notation "N" => EquivariantHilbertModule.hilbert (CornerData.complementModule C)
local instance : Fact (IsCStar 𝕜 A) := ⟨X.admissible.2.1⟩
set_option backward.isDefEq.respectTransparency false

variable (D : FredholmData (𝕜:=𝕜) H)

local notation "g₀" => matrixAmp X H D.grading
local notation "f₀" => matrixAmp X H D.operator

theorem amp_create (T : H →L[𝕜] H) (b : A) :
    (matrixAmp X H T).val ((C).create b) = HilbertTensor.tmul BaseM H (T v₀) b :=
  matrixAmp_tmul X H T v₀ b

theorem amp_corner_grade (he : D.grading v₀ = v₀) :
    g₀ * (CornerData.cornerProjection C) = CornerData.cornerProjection C := by
  apply Subtype.ext
  ext1 x
  change (matrixAmp X H D.grading).val ((C).create ((C).annihilate x)) = (C).create ((C).annihilate x)
  rw [amp_create,he]
  rfl

theorem amp_corner_operator (he : D.operator v₀ = 0) :
    f₀ * (CornerData.cornerProjection C) = 0 := by
  apply Subtype.ext
  ext1 x
  change (matrixAmp X H D.operator).val ((C).create ((C).annihilate x)) = 0
  rw [amp_create,he,map_zero,zero_apply]

theorem commute_complement_grade (he : D.grading v₀ = v₀) : Commute (P).val (g₀).val := by
  have h := amp_corner_grade X H v₀ hv D he
  have hs := congrArg star h
  rw [star_mul,grading_star_amp,CornerData.cornerProjection_star] at hs
  have e : Commute P g₀ := by
    change (1-CornerData.cornerProjection C)*g₀ = g₀*(1-CornerData.cornerProjection C)
    rw [sub_mul,mul_sub,one_mul,mul_one,h,hs]
  exact congrArg Subtype.val e.eq

theorem commute_complement_operator (he : D.operator v₀ = 0) : Commute (P).val (f₀).val := by
  have h := amp_corner_operator X H v₀ hv D he
  have hs := congrArg star h
  rw [star_mul,operator_star_amp,CornerData.cornerProjection_star,star_zero] at hs
  have e : Commute P f₀ := by
    change (1-CornerData.cornerProjection C)*f₀ = f₀*(1-CornerData.cornerProjection C)
    rw [sub_mul,mul_sub,one_mul,mul_one,h,hs]
  exact congrArg Subtype.val e.eq

theorem commute_complement_rep (a : A) : Commute (P).val (representation X H a) := by
  have e : Commute P (repBase X H a) := by
    have h := matrixAmp_commute_repBase X H (InnerProductSpace.rankOne 𝕜 v₀ v₀) a
    rw [← cornerProjection_amp X H v₀ hv] at h
    change (1-CornerData.cornerProjection C)*repBase X H a = repBase X H a*(1-CornerData.cornerProjection C)
    rw [sub_mul,mul_sub,one_mul,mul_one,h.eq]
  exact congrArg Subtype.val e.eq

theorem amp_operator_square (hs : D.operator * D.operator =
    1-InnerProductSpace.rankOne 𝕜 v₀ v₀) : f₀*f₀=P := by
  change ampHom X H D.operator * ampHom X H D.operator = _
  rw [← map_mul,hs,map_sub,map_one]
  change 1-matrixAmp X H (InnerProductSpace.rankOne 𝕜 v₀ v₀) = P
  rw [← cornerProjection_amp X H v₀ hv]
  rfl

variable (hg : D.grading v₀ = v₀) (hf : D.operator v₀ = 0)

def complementGrade : (N).adjointable :=
  (L).restrictFixedAdj P g₀ (commute_complement_grade X H v₀ hv D hg)
    (by rw [grading_star_amp]; exact commute_complement_grade X H v₀ hv D hg)

def complementOperator : (N).adjointable :=
  (L).restrictFixedAdj P f₀ (commute_complement_operator X H v₀ hv D hf)
    (by rw [operator_star_amp]; exact commute_complement_operator X H v₀ hv D hf)

def complementRep : A →ₙₐ[𝕜] ((N).V →L[𝕜] (N).V) where
  toFun a := (L).restrictFixed P (representation X H a) (commute_complement_rep X H v₀ hv a)
  map_zero' := by
    ext1 x; apply Subtype.ext
    exact DFunLike.congr_fun ((representation X H).map_zero) x.val
  map_add' a b := by
    ext1 x; apply Subtype.ext
    exact DFunLike.congr_fun ((representation X H).map_add a b) x.val
  map_smul' r a := by
    ext1 x; apply Subtype.ext
    exact DFunLike.congr_fun ((representation X H).map_smul r a) x.val
  map_mul' a b := by
    ext1 x; apply Subtype.ext
    exact DFunLike.congr_fun ((representation X H).map_mul a b) x.val

theorem complementGrade_star : star (complementGrade X H v₀ hv D hg) = complementGrade X H v₀ hv D hg := by
  apply Subtype.ext
  apply ((N).isAdjoint_star _).unique
  intro x y
  change (L).inner ((g₀).val x.val) y.val = (L).inner x.val ((g₀).val y.val)
  have h := (L).isAdjoint_star g₀
  rw [grading_star_amp] at h
  exact h x.val y.val

theorem complementOperator_star : star (complementOperator X H v₀ hv D hf) = complementOperator X H v₀ hv D hf := by
  apply Subtype.ext
  apply ((N).isAdjoint_star _).unique
  intro x y
  change (L).inner ((f₀).val x.val) y.val = (L).inner x.val ((f₀).val y.val)
  have h := (L).isAdjoint_star f₀
  rw [operator_star_amp] at h
  exact h x.val y.val

theorem complementGrade_square : complementGrade X H v₀ hv D hg * complementGrade X H v₀ hv D hg = 1 := by
  apply Subtype.ext
  ext1 x
  apply Subtype.ext
  exact DFunLike.congr_fun (congrArg Subtype.val (grading_square_amp X H D)) x.val

theorem complementOperator_square (hs : D.operator*D.operator = 1-InnerProductSpace.rankOne 𝕜 v₀ v₀) :
    complementOperator X H v₀ hv D hf * complementOperator X H v₀ hv D hf = 1 := by
  apply Subtype.ext
  ext1 x
  apply Subtype.ext
  exact (DFunLike.congr_fun (congrArg Subtype.val (amp_operator_square X H v₀ hv D hs)) x.val).trans
    (((L).mem_fixedSubmodule P _).mp x.property)

local notation "G₁" => complementGrade X H v₀ hv D hg
local notation "F₁" => complementOperator X H v₀ hv D hf
local notation "ρ" => complementRep X H v₀ hv
local notation "E₁" => CornerData.complementModule C

theorem complementGrade_equivariant (g : G) : (E₁).translate g G₁ = G₁ := by
  apply Subtype.ext; ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (congrArg Subtype.val (amp_equivariant X H v₀ hv g D.grading)) x.val

theorem complementOperator_equivariant (g : G) : (E₁).translate g F₁ = F₁ := by
  apply Subtype.ext; ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (congrArg Subtype.val (amp_equivariant X H v₀ hv g D.operator)) x.val

theorem complementOperator_odd : G₁*F₁ = -(F₁*G₁) := by
  apply Subtype.ext; ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (congrArg Subtype.val (operator_odd_amp X H D)) x.val

theorem complementRep_even (a : A) : (G₁).val*ρ a = ρ a*(G₁).val := by
  ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (representation_even X H D a) x.val

theorem complementRep_commute (a : A) : (F₁).val*ρ a = ρ a*(F₁).val := by
  ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (operator_commutes X H D a) x.val

theorem complementRep_equivariance (g : G) (a : A) :
    (E₁).translateMap g (ρ a) = ρ (X.alg.action g a) := by
  ext1 x; apply Subtype.ext
  exact DFunLike.congr_fun (representation_equivariant X H v₀ hv g a) x.val

variable (hs : D.operator * D.operator = 1-InnerProductSpace.rankOne 𝕜 v₀ v₀)

def phaseComplementCycle : X.Cycle X where
  E := E₁
  countablyGenerated := (L).fixedModule_countablyGenerated P (CornerData.complementProjection_square C)
    (tensor_countablyGenerated X H)
  grading := G₁
  grading_star := complementGrade_star X H v₀ hv D hg
  grading_square := complementGrade_square X H v₀ hv D hg
  grading_equivariant := complementGrade_equivariant X H v₀ hv D hg
  representation := ρ
  representation_star a x y := representation_star X H a x.val y.val
  representation_bound a := ((L).restrictFixed_norm P (representation X H a) (commute_complement_rep X H v₀ hv a)).trans
    (repBase_norm_le X H a)
  representation_even := complementRep_even X H v₀ hv D hg
  representation_equivariant := complementRep_equivariance X H v₀ hv
  operator := F₁
  operator_odd := complementOperator_odd X H v₀ hv D hg hf
  compact_commutator a := by rw [complementRep_commute X H v₀ hv D hf a,sub_self]; exact Submodule.zero_mem _
  compact_square a := by
    rw [show (F₁).val*(F₁).val=1 from congrArg Subtype.val (complementOperator_square X H v₀ hv D hf hs),sub_self,zero_mul]
    exact Submodule.zero_mem _
  compact_adjoint a := by rw [complementOperator_star X H v₀ hv D hf,sub_self,zero_mul]; exact Submodule.zero_mem _
  compact_equivariance g a := by
    rw [show (E₁).translateMap g (F₁).val = (F₁).val from congrArg Subtype.val (complementOperator_equivariant X H v₀ hv D hf g),sub_self,zero_mul]
    exact Submodule.zero_mem _
  continuous_domain := inferInstance
  continuous_codomain := inferInstance
  continuous_module := inferInstance
  continuous_equivariance_defect a := by
    have e : (fun g : G => ((E₁).translateMap g (F₁).val-(F₁).val)*ρ a) =
        fun _ : G => (0 : (N).V →L[𝕜] (N).V) := by
      funext g
      rw [show (E₁).translateMap g (F₁).val = (F₁).val from congrArg Subtype.val (complementOperator_equivariant X H v₀ hv D hf g),sub_self,zero_mul]
    rw [e]
    exact continuous_const

theorem phaseComplement_degenerate :
    (phaseComplementCycle X H v₀ hv D hg hf hs).toKasparovCycle.Degenerate := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun a => complementRep_commute X H v₀ hv D hf a
  · intro a
    change ((F₁).val*(F₁).val-1)*ρ a = 0
    rw [show (F₁).val*(F₁).val=1 from congrArg Subtype.val
      (complementOperator_square X H v₀ hv D hf hs),sub_self,zero_mul]
  · intro a
    change ((F₁).val-(star F₁).val)*ρ a = 0
    rw [complementOperator_star X H v₀ hv D hf,sub_self,zero_mul]
  · intro k a
    change ((E₁).translateMap k (F₁).val-(F₁).val)*ρ a = 0
    rw [show (E₁).translateMap k (F₁).val = (F₁).val from congrArg Subtype.val
      (complementOperator_equivariant X H v₀ hv D hf k),sub_self,zero_mul]

local notation "W" => sumModule BaseM (N)
local notation "E" => CornerData.E C

def phaseDecomposition :
    CycleEquiv (sumCycleC (selfCycle (EquivHom.id X))
      (phaseComplementCycle X H v₀ hv D hg hf hs)).toKasparovCycle
      (cycle X H v₀ hv D).toKasparovCycle := by
  refine ⟨CornerData.decompositionEquiv C,?_,CornerData.decomposition_inner C,?_,?_,?_,?_⟩
  · intro x b
    change (W).V at x
    change (C).create (x.1*b) + (L).right b x.2.val = (L).right b ((C).create x.1+x.2.val)
    rw [← (C).create_right,map_add]
  · intro k x
    change (W).V at x
    change (C).create (X.alg.action k x.1) + (E).act k x.2.val =
      (E).act k ((C).create x.1+x.2.val)
    rw [map_add,(C).create_equivariant]
  · intro x
    change (W).V at x
    change (C).create x.1 + (g₀).val x.2.val = (g₀).val ((C).create x.1+x.2.val)
    rw [map_add,amp_create,hg]
    rfl
  · intro a x
    change (W).V at x
    change (C).create (a*x.1) + representation X H a x.2.val =
      representation X H a ((C).create x.1+x.2.val)
    rw [map_add]
    change HilbertTensor.tmul BaseM H v₀ (a*x.1) + _ =
      (repBase X H a).val (HilbertTensor.tmul BaseM H v₀ x.1) + _
    rw [repBase_tmul]
  · intro x
    change (W).V at x
    change (C).create 0 + (f₀).val x.2.val = (f₀).val ((C).create x.1+x.2.val)
    rw [map_zero,zero_add,map_add,amp_create,hf,map_zero,zero_apply,zero_add]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

include hg hf hs in
theorem phase_class : cls (cycle X H v₀ hv D) = 𝟙 X := by
  have hz : cls (phaseComplementCycle X H v₀ hv D hg hf hs) = 0 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨degenerateHomotopy _
      (phaseComplement_degenerate X H v₀ hv D hg hf hs)⟩)
  have hcl : cls (sumCycleC (selfCycle (EquivHom.id X))
      (phaseComplementCycle X H v₀ hv D hg hf hs)) = cls (cycle X H v₀ hv D) :=
    (phaseDecomposition X H v₀ hv D hg hf hs).mk_eq
  rw [← hcl,← cls_add_cls,hz,add_zero,← ofHom_eq_cls_selfCycle,ofHom_id]

end Bost.KK.BottScalarCycle
