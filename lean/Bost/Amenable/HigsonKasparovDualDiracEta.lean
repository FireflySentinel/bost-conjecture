module

public import Bost.Amenable.HigsonKasparovDualDiracStart
public import Bost.Amenable.HigsonKasparovDualDiracCompressionPath
public import Bost.Amenable.HigsonKasparovDualDiracSlowPath
public import Bost.Amenable.Asymptotic.LinearHomotopy


@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] (A : AffineData H G)
  (hlinear : ∀ x, Continuous fun g => A.linear g x) (hcocycle : Continuous A.cocycle)

local notation "P" => hilbertAlgebraObject A hlinear hcocycle
local notation "M" => Bost.Analytic.selfHilbertModule (𝕜:=ℂ) (B:=HilbertAlgebra H)
local notation "Λ" => hilbertLeft A hlinear hcocycle
local notation "E" => dualDiracTarget A hlinear hcocycle

local instance factDualDiracEta : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance DualDiracEtaCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance DualDiracEtaPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

variable [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

omit [T2Space G] [SecondCountableTopology G] [CompleteSpace H] in
theorem eqvGen_dualDirac_eta
    (φ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (dualDiracOddCycle A hlinear hcocycle).target.compacts.alg.action)
    (hφ : (dualDiracOddCycle A hlinear hcocycle).IsEta φ) :
    Relation.EqvGen (fun a b => Nonempty (Bost.Asymptotic.Homotopy a b)) φ
      (dualDiracSuspension A hlinear hcocycle) := by
  obtain ⟨V,hVs,hVn,hVm,hVc,hVl,hVQ,hVg,hVu,hQm,hw⟩ :=
    exists_dualDiracUnits A hlinear hcocycle φ hφ
  let := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  let d : Ici (1:ℝ) → (M).adjointable := fun θ =>
    Λ (dualDiracMorphism H unitTime (bottDilationDefect θ))
  have hdc : Continuous d :=
    (AddMonoidHomClass.continuous_of_bound ((Λ).comp (dualDiracMorphism H unitTime)) 1 fun f =>
      (NonUnitalStarAlgHom.norm_apply_le _ f).trans_eq (one_mul _).symm).comp
        continuous_bottDilationDefect
  obtain ⟨s,hsc,hst,hsd⟩ := exists_slow_parameter (u:=V) (d:=d) hVn hdc
    (leftRange A hlinear hcocycle) (fun θ => ⟨_,rfl⟩) hVl
  obtain ⟨Φ,hΦ⟩ := exists_dualDiracCompressionPath A hlinear hcocycle V hVs hVn hVm hVc hVg
    hVu s hsc hst
  obtain ⟨Ψ,hΨ⟩ := exists_dualDiracSlowPath A hlinear hcocycle s hsc hst
  let Qs : Ici (1:ℝ) → (M).adjointable := dilatedProjection A hlinear hcocycle
  let S := compressionRoot V
  have h₁ := asymptoticEquivalent_dualDirac_endpoint A hlinear hcocycle φ V hVs hVn hVl hVQ hQm
    hw s hsd Φ hΦ
  let cl := compactLeft A hlinear hcocycle
  let end' := endpointMorphism A hlinear hcocycle
  have hpath := fun Θ => nonempty_homotopy_endpointMorphism A hlinear hcocycle Θ
  have h₂ : AsymptoticEquivalent (end' Φ 0) (end' Ψ 0) := by
    intro x
    have h (t) : (end' Φ 0).map t x = (end' Ψ 0).map t x := by
      refine congrArg cl (injective_hilbertLeft A hlinear hcocycle ?_)
      change Λ (Φ.map t x 0) = Λ (Ψ.map t x 0)
      rw [hΦ,hΨ]
      have hS0 : S 0 t = 1 := by
        change cfc complementRoot ((((0:I):ℝ) : ℂ) • V t) = 1
        rw [show ((((0:I):ℝ)) : ℂ) = 0 from Complex.ofReal_zero,zero_smul,cfc_complementRoot_zero]
      have hsp0 : slowPath s 0 t = s t := Subtype.ext (by
        change (1-((0:I):ℝ))*(s t:ℝ)+((0:I):ℝ)*(t:ℝ) = (s t:ℝ)
        rw [Set.Icc.coe_zero,sub_zero,one_mul,zero_mul,add_zero])
      have he : compressionElement A hlinear hcocycle V s 0 t = 1-Qs (slowPath s 0 t) := by
        change 1-S 0 t*Qs (s t)*S 0 t = 1-Qs (slowPath s 0 t)
        rw [hS0,one_mul,mul_one,hsp0]
      rw [he]
    simp only [h,sub_self]
    exact tendsto_const_nhds
  have h₃ : AsymptoticEquivalent (end' Ψ 1) (dualDiracSuspension A hlinear hcocycle) := by
    intro x
    have h (t) : (end' Ψ 1).map t x = (dualDiracSuspension A hlinear hcocycle).map t x := by
      refine congrArg cl (injective_hilbertLeft A hlinear hcocycle ?_)
      change Λ (Ψ.map t x 1) = Λ (dualDiracMorphism H t (pullHom (downSections x)))
      rw [hΨ]
      have hsp1 : slowPath s 1 t = t := Subtype.ext (by
        change (1-((1:I):ℝ))*(s t:ℝ)+((1:I):ℝ)*(t:ℝ) = (t:ℝ)
        rw [Set.Icc.coe_one,sub_self,zero_mul,one_mul,zero_add])
      change cfc (extendZero cubeCoordinate (downSections x)) (1-Qs (slowPath s 1 t)) = _
      rw [hsp1]
      exact cfc_complement_dilatedProjection A hlinear hcocycle t (downSections x)
    simp only [h,sub_self]
    exact tendsto_const_nhds
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₁.nonempty_homotopy) ?_
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _
    (Relation.EqvGen.rel _ _ (hpath Φ))) ?_
  refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h₂.nonempty_homotopy) ?_
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (hpath Ψ))
    (Relation.EqvGen.rel _ _ h₃.nonempty_homotopy)

omit [CompleteSpace H] in
theorem oddEta_dualDirac :
    oddEta (dualUnit.{u,v} G) (P)
        (Quotient.mk (oddHomotopySetoid (dualUnit.{u,v} G) (P))
          (dualDiracOddCycle A hlinear hcocycle)) =
      Quotient.mk (moduleHomotopySetoid (dualUnit.{u,v} G).susp (P))
        ⟨E,dualDiracSuspension A hlinear hcocycle⟩ := by
  let c := dualDiracOddCycle A hlinear hcocycle
  obtain ⟨φ,hφ⟩ := c.exists_isEta
  refine (oddEta_mk c φ hφ).trans ?_
  exact (E).classes_eq_of_eqvGen (A:=(dualUnit.{u,v} G).susp)
    (eqvGen_dualDirac_eta A hlinear hcocycle φ hφ)

end Bost.Amenable.HigsonKasparov
