module

public import Bost.Criterion.Haar.CompactGreenJulgForward
public import Bost.Criterion.Haar.CompactGreenJulgEssential
public import Bost.LocallyCompact.HaarKasparovHomotopyDescent
public import Bost.LocallyCompact.KasparovLeftCoefficientFunctor
public import Bost.KK.Uniqueness

@[expose] public noncomputable section

namespace Bost.Criterion.Haar

open Analytic LocallyCompact Statement MeasureTheory MeasureTheory.Measure Filter Set TopologicalSpace
open scoped unitInterval

universe u v

variable {G : Type v} {B : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [SeparableSpace B] {β : IsometricAction ℂ G B} [β.StronglyContinuous] [β.PreservesStar]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] [μ.InnerRegular]

local notation "τ" => IsometricAction.trivial (𝕜 := ℂ) (G := G) (A := ℂ)
local instance greenClassesTrivialSC : IsometricAction.StronglyContinuous τ := ⟨fun _ => continuous_const⟩
local instance greenClassesTrivialStar : IsometricAction.PreservesStar τ := ⟨fun _ _ => rfl⟩
local instance greenClassesScalarOrder : PartialOrder ℂ := CStarAlgebra.spectralOrder _
local instance greenClassesScalarStarOrder : StarOrderedRing ℂ := CStarAlgebra.spectralOrderedRing _
local instance greenClassesRegular : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
local notation "R" => UniversalReducedHaarCrossedProduct β μ
local notation "R₀" => UniversalReducedHaarCrossedProduct τ μ
local notation "σ" => IsometricAction.trivial (𝕜 := ℂ) (G := Unit) (A := ℂ)
local notation "σR" => IsometricAction.trivial (𝕜 := ℂ) (G := Unit) (A := ↥R)
local instance greenClassesRStar : NonUnitalCStarAlgebra ↥R := universalReducedHaarCStarAlgebra β μ
local instance greenClassesR0Star : NonUnitalCStarAlgebra ↥R₀ := universalReducedHaarCStarAlgebra τ μ
local instance greenClassesRFact : Fact (IsCStar ℂ ↥R) := ⟨cstar_isCStar_generic _⟩
local instance greenClassesBFact : Fact (IsCStar ℂ B) := ⟨cstar_isCStar_generic _⟩
local instance greenClassesTrivialPUnitSC : IsometricAction.StronglyContinuous σ := ⟨fun _ => continuous_const⟩
local instance greenClassesOrdinarySC : IsometricAction.StronglyContinuous σR := ⟨fun _ => continuous_const⟩

local instance greenClassesBPathOrder : PartialOrder C(I,B) := CStarAlgebra.spectralOrder _
local instance greenClassesBPathStarOrder : StarOrderedRing C(I,B) := CStarAlgebra.spectralOrderedRing _
local instance greenClassesROrder : PartialOrder ↥R := CStarAlgebra.spectralOrder _
local instance greenClassesRStarOrder : StarOrderedRing ↥R := CStarAlgebra.spectralOrderedRing _
local instance greenClassesRPathOrder : PartialOrder C(I,↥R) := CStarAlgebra.spectralOrder _
local instance greenClassesRPathStarOrder : StarOrderedRing C(I,↥R) := CStarAlgebra.spectralOrderedRing _
local instance greenClassesRSeparable : SeparableSpace ↥R := by
  let : SecondCountableTopology B := UniformSpace.secondCountable_of_separable _
  let f := fun b : C(G,B) => universalRegularHaarComparison β μ (compactHaarClass β μ b)
  have h₁ : DenseRange (compactHaarClass β μ) :=
    ContinuousMap.toLp_denseRange (p := 1) B μ ℂ (by norm_num)
  have hc : Continuous (universalRegularHaarComparison β μ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 (fun b => (norm_universalRegularHaarComparison_le β μ b).trans_eq (one_mul _).symm)
  have h : DenseRange f := (denseRange_universalRegularHaarComparison β μ).comp h₁ hc
  exact h.separableSpace (hc.comp (ContinuousMap.toLp 1 μ ℂ).continuous)
local instance greenClassesOrdinaryStar : IsometricAction.PreservesStar σR := ⟨fun _ _ => rfl⟩


def greenReducedAssemblyCycle (c : ContinuousKasparovCycle τ β) :
    ContinuousKasparovCycle σ σR :=
  (ordinaryContinuous (c.haarUniversalRegularDescendedCycle μ)).pullbackCoefficients
    (greenCutoffHom μ) (greenCutoffHom_norm μ) (fun _ _ => rfl)

def greenReducedAssemblyHomotopy {c d : ContinuousKasparovCycle τ β}
    (h : ContinuousKasparovHomotopy c d) :
    ContinuousKasparovHomotopy (greenReducedAssemblyCycle μ c) (greenReducedAssemblyCycle μ d) := by
  let H := h.haarUniversalRegularDescendedHomotopy μ
  let H' : ContinuousKasparovHomotopy (ordinaryContinuous (c.haarUniversalRegularDescendedCycle μ))
      (ordinaryContinuous (d.haarUniversalRegularDescendedCycle μ)) :=
    ⟨ordinaryContinuous H.pathCycle,H.start,H.finish⟩
  exact H'.pullbackCoefficients (greenCutoffHom μ) (greenCutoffHom_norm μ) (fun _ _ => rfl)

def greenReducedAssemblyClass : ContinuousKasparovHomotopyClasses τ β → ContinuousKasparovHomotopyClasses σ σR :=
  Quotient.map' (greenReducedAssemblyCycle μ) (by
    intro c d h
    change Relation.EqvGen (fun x y => Nonempty (ContinuousKasparovHomotopy x y)) c d at h
    change Relation.EqvGen (fun x y => Nonempty (ContinuousKasparovHomotopy x y))
      (greenReducedAssemblyCycle μ c) (greenReducedAssemblyCycle μ d)
    induction h with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ ⟨greenReducedAssemblyHomotopy μ h.some⟩
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih')

theorem greenReducedAssemblyClass_mk (c : ContinuousKasparovCycle τ β) :
    greenReducedAssemblyClass μ (Quotient.mk _ c) = Quotient.mk _ (greenReducedAssemblyCycle μ c) := rfl

variable (c : ContinuousKasparovCycle (IsometricAction.trivial (𝕜 := ℂ) (G := G) (A := ℂ)) β)

local instance greenClassesModuleSC : c.E.StronglyContinuous := c.continuous_module
local instance greenClassesModuleReal : NormedSpace ℝ c.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ _
local instance greenClassesModuleTower : IsScalarTower ℝ ℂ c.E.hilbert.V :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

theorem greenSmoothedCycle_eq_of_fixed (hF : ∀ g, c.E.translate g c.operator=c.operator)
    (w : Lp ℝ 1 μ) (hw : (∫ g, w g ∂μ)=1) :
    c.haarSmoothedCycle μ w hw=c := by
  have hL : c.E.averageAdjointableL1 μ c.operator w=c.operator := by
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change c.E.averageOperatorL1 μ c.operator.val w x=c.operator.val x
    rw [EquivariantHilbertModule.averageOperatorL1,EquivariantHilbertModule.averageOperator_apply]
    have h (g : G) : c.E.translateMap g c.operator.val x=c.operator.val x :=
      DFunLike.congr_fun (congrArg Subtype.val (hF g)) x
    simp only [h,integral_smul_const,hw,one_smul]
  change KK.Uniqueness.withOperator c ⟨c.E.averageAdjointableL1 μ c.operator w,_⟩ _ = c
  exact KK.Uniqueness.withOperator_self c _ _ hL

private theorem greenCutoffPulledCycle_congr {c₀ c₁ : ContinuousKasparovCycle τ β}
    (h : c₀=c₁) (hf₀ : Continuous fun g : G => c₀.E.translate g c₀.operator)
    (hf₁ : Continuous fun g : G => c₁.E.translate g c₁.operator) :
    letI : c₀.E.StronglyContinuous := c₀.continuous_module
    letI : c₁.E.StronglyContinuous := c₁.continuous_module
    greenCutoffPulledCycle μ c₀ hf₀ = greenCutoffPulledCycle μ c₁ hf₁ := by
  subst c₁
  rfl

theorem greenReducedAssemblyCycle_eq_of_fixed (hF : ∀ g, c.E.translate g c.operator=c.operator)
    (hf : Continuous fun g : G => c.E.translate g c.operator) :
    greenReducedAssemblyCycle μ c =
      ordinaryContinuous (greenCutoffPulledCycle μ c hf) := by
  let w := (ContinuousKasparovCycle.canonicalNormalizedWeight μ).val
  let hw := (ContinuousKasparovCycle.canonicalNormalizedWeight μ).property
  let d := c.haarSmoothedCycle μ w hw
  have hd : Continuous fun g : G => d.E.translate g d.operator := c.continuous_haarSmoothedCycle_orbit μ w hw
  let : d.E.StronglyContinuous := d.continuous_module
  change ordinaryContinuous (greenCutoffPulledCycle μ d hd) = ordinaryContinuous (greenCutoffPulledCycle μ c hf)
  exact congrArg ordinaryContinuous (greenCutoffPulledCycle_congr μ (greenSmoothedCycle_eq_of_fixed μ c hF w hw) hd hf)


variable (hF : ∀ g, c.E.translate g c.operator=c.operator)
  (hπ : c.representation (1:ℂ)=1)
  (hf : Continuous fun g : G => c.E.translate g c.operator)

theorem greenReducedAssemblyClass_fixed :
    greenReducedAssemblyClass μ (Quotient.mk _ c) =
      Quotient.mk _ (greenFixedCycle μ c hf hπ hF) := by
  rw [greenReducedAssemblyClass_mk,greenReducedAssemblyCycle_eq_of_fixed μ c hF hf]
  let d := greenCutoffPulledCycle μ c hf
  let V := greenFixedSpan μ c.E
  let hV := greenFixedSpan_closed μ c.E
  let hr := greenFixedSpan_right μ c.E
  let he := greenCutoffPulledCycle_range μ c hf hπ
  have hc : Commute d.operator (scalarCycleProjection d) := by
    rw [show scalarCycleProjection d=greenFixedProjection μ c hf from greenCutoffPulledCycle_projection μ c hf]
    exact greenFixedOperator_commute μ c hf hπ hF
  have hEquiv := scalarCompressionEquiv d V hV hr he hc
  have hDeg := scalarComplement_degenerate d hc
  let : AddCommGroup (ContinuousKasparovHomotopyClasses σ σR) := KK.Group.instAddCommGroup σ σR
  have h₀ : (Quotient.mk _ (ordinaryContinuous (scalarComplementCycle d hc)) :
      ContinuousKasparovHomotopyClasses σ σR)=0 :=
    Quotient.sound (Relation.EqvGen.rel _ _ ⟨KK.Group.degenerateHomotopy _ hDeg⟩)
  have h₁ := KK.Group.CycleEquiv.mk_eq (c := KK.Group.sumCycleC
    (ordinaryContinuous (scalarRestrictedCycle d V hV hr he hc))
    (ordinaryContinuous (scalarComplementCycle d hc))) (d := ordinaryContinuous d) hEquiv
  change (Quotient.mk _ (greenFixedCycle μ c hf hπ hF) : ContinuousKasparovHomotopyClasses σ σR)+
    Quotient.mk _ (ordinaryContinuous (scalarComplementCycle d hc)) = Quotient.mk _ (ordinaryContinuous d) at h₁
  rw [h₀,add_zero] at h₁
  exact h₁.symm


theorem exists_greenEssentialRepresentative (c₁ : ContinuousKasparovCycle τ β) :
    ∃ d : ContinuousKasparovCycle τ β,
      (Quotient.mk _ d : ContinuousKasparovHomotopyClasses τ β)=Quotient.mk _ c₁ ∧
      star d.operator=d.operator ∧ d.representation 1=1 ∧ ∀ g, d.E.translate g d.operator=d.operator := by
  let cS := KK.Uniqueness.saCycle c₁
  let : cS.E.StronglyContinuous := cS.continuous_module
  let : NormedSpace ℝ cS.E.hilbert.V := NormedSpace.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ cS.E.hilbert.V := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let cA := greenAveragedCycle μ cS
  have hA (g : G) : cA.E.translate g cA.operator=cA.operator := greenAveragedCycle_fixed μ cS g
  have hS : star cS.operator=cS.operator := KK.Uniqueness.saCycle_isSA c₁
  let cB := greenBlockCycle cA hA
  let hB := greenBlockCycle_commute cA hA
  let hB' := greenBlockCycle_equivariant cA hA
  let cE := greenEssentialCycle cB hB hB'
  have h₀ : (Quotient.mk _ cS : ContinuousKasparovHomotopyClasses τ β)=Quotient.mk _ c₁ :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨KK.Uniqueness.saOperatorHomotopy c₁⟩))
  have h₁ : (Quotient.mk _ cA : ContinuousKasparovHomotopyClasses τ β)=Quotient.mk _ cS :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _
      ⟨cS.haarSmoothedHomotopy μ (greenAverageWeight μ) (greenAverageWeight_integral μ)⟩))
  have h₂ : (Quotient.mk _ cB : ContinuousKasparovHomotopyClasses τ β)=Quotient.mk _ cA :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨greenBlockHomotopy cA hA⟩))
  have h₃ : (Quotient.mk _ cE : ContinuousKasparovHomotopyClasses τ β)=Quotient.mk _ cB :=
    greenEssentialClass cB hB hB'
  have hAS : star cA.operator=cA.operator := greenAveragedCycle_star μ cS hS
  exact ⟨cE,h₃.trans (h₂.trans (h₁.trans h₀)),
    greenEssentialCycle_star cB hB hB' (greenBlockCycle_star cA hA hAS),
    greenEssentialCycle_unital cB hB hB',greenEssentialCycle_equivariant cB hB hB'⟩

theorem exists_greenOrdinaryEssentialRepresentative
    (d : ContinuousKasparovCycle σ σR) :
    ∃ e : ContinuousKasparovCycle σ σR,
      (Quotient.mk _ e : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ d ∧
      star e.operator=e.operator ∧ e.representation 1=1 := by
  let cS := KK.Uniqueness.saCycle d
  have hS : star cS.operator=cS.operator := KK.Uniqueness.saCycle_isSA d
  have hA (g : PUnit.{1}) : cS.E.translate g cS.operator=cS.operator := by
    have hg : g=1 := Subsingleton.elim _ _
    subst g
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro x
    change cS.E.act 1 (cS.operator.val (cS.E.act 1⁻¹ x))=cS.operator.val x
    rw [inv_one,cS.E.act_one,cS.E.act_one]
  let cB := greenBlockCycle cS hA
  let hB := greenBlockCycle_commute cS hA
  let hB' := greenBlockCycle_equivariant cS hA
  let cE := greenEssentialCycle cB hB hB'
  have h₀ : (Quotient.mk _ cS : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ d :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨KK.Uniqueness.saOperatorHomotopy d⟩))
  have h₁ : (Quotient.mk _ cB : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ cS :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨greenBlockHomotopy cS hA⟩))
  have h₂ : (Quotient.mk _ cE : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ cB :=
    greenEssentialClass cB hB hB'
  exact ⟨cE,h₂.trans (h₁.trans h₀),
    greenEssentialCycle_star cB hB hB' (greenBlockCycle_star cS hA hS),
    greenEssentialCycle_unital cB hB hB'⟩



private theorem greenInflatedClass_eq {d e : ContinuousKasparovCycle σ σR}
    (h : (Quotient.mk _ d : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ e) :
    (Quotient.mk _ (greenInflatedCycle μ d) : ContinuousKasparovHomotopyClasses τ
      (IsometricAction.trivial : IsometricAction ℂ G ↥R))=Quotient.mk _ (greenInflatedCycle μ e) := by
  have h' := Quotient.exact h
  apply Quotient.sound
  change Relation.EqvGen (fun x y => Nonempty (ContinuousKasparovHomotopy x y))
    (greenInflatedCycle μ d) (greenInflatedCycle μ e)
  induction h' with
  | rel x y H => exact Relation.EqvGen.rel _ _ ⟨H.some.pullbackGroup (1 : G →* PUnit.{1}) continuous_const⟩
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

theorem greenForwardClass_product {d e : ContinuousKasparovCycle σ σR}
    (h : (Quotient.mk _ d : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ e) :
    (Quotient.mk _ (greenForwardCycle μ (KK.Uniqueness.saCycle d)) : ContinuousKasparovHomotopyClasses τ β)=
      Quotient.mk _ (greenForwardCycle μ (KK.Uniqueness.saCycle e)) := by
  let C := greenCanonicalCorrespondence (β := β) μ
  have hD (z : ContinuousKasparovCycle σ σR) :
      (Quotient.mk _ (KK.Uniqueness.saCycle z) : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ z :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨KK.Uniqueness.saOperatorHomotopy z⟩))
  let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).StronglyContinuous := ⟨fun _ => continuous_const⟩
  let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).PreservesStar := ⟨fun _ _ => rfl⟩
  exact KK.Uniqueness.cl_eq_of_isKasparovProduct
    (greenInflatedClass_eq μ ((hD d).trans (h.trans (hD e).symm)))
    (rfl : KK.Uniqueness.cl C = KK.Uniqueness.cl C)
    (greenForwardProduct μ (KK.Uniqueness.saCycle d) (KK.Uniqueness.saCycle_isSA d))
    (greenForwardProduct μ (KK.Uniqueness.saCycle e) (KK.Uniqueness.saCycle_isSA e))

def greenForwardClass : ContinuousKasparovHomotopyClasses σ σR → ContinuousKasparovHomotopyClasses τ β :=
  Quotient.lift (fun d => Quotient.mk _ (greenForwardCycle μ (KK.Uniqueness.saCycle d)))
    (fun _ _ h => greenForwardClass_product μ (Quotient.sound h))

theorem greenForwardClass_mk (d : ContinuousKasparovCycle σ σR) (hS : star d.operator=d.operator) :
    greenForwardClass μ (Quotient.mk _ d) = Quotient.mk _ (greenForwardCycle μ d) := by
  let C := greenCanonicalCorrespondence (β := β) μ
  have hD : (Quotient.mk _ (KK.Uniqueness.saCycle d) : ContinuousKasparovHomotopyClasses σ σR)=Quotient.mk _ d :=
    Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨KK.Uniqueness.saOperatorHomotopy d⟩))
  let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).StronglyContinuous := ⟨fun _ => continuous_const⟩
  let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).PreservesStar := ⟨fun _ _ => rfl⟩
  exact KK.Uniqueness.cl_eq_of_isKasparovProduct (greenInflatedClass_eq μ hD)
    (rfl : KK.Uniqueness.cl C = KK.Uniqueness.cl C)
    (greenForwardProduct μ (KK.Uniqueness.saCycle d) (KK.Uniqueness.saCycle_isSA d))
    (greenForwardProduct μ d hS)

theorem greenForwardClass_leftInverse :
    Function.LeftInverse (greenForwardClass μ) (greenReducedAssemblyClass μ :
      ContinuousKasparovHomotopyClasses.{0,v,0,u,max u v} τ β →
      ContinuousKasparovHomotopyClasses.{0,0,0,max u v,max u v} σ σR) := by
  intro x
  induction x using Quotient.inductionOn with
  | _ c₁ =>
    obtain ⟨d,h,hs,hπ,hF⟩ := exists_greenEssentialRepresentative μ c₁
    have hf : Continuous fun g : G => d.E.translate g d.operator :=
      continuous_const.congr (fun g => (hF g).symm)
    let : d.E.StronglyContinuous := d.continuous_module
    let e := greenFixedCycle μ d hf hπ hF
    rw [← h,greenReducedAssemblyClass_fixed μ d hF hπ hf,
      greenForwardClass_mk μ e (greenFixedCycle_operator_star μ d hf hπ hF hs)]
    let C := greenCanonicalCorrespondence (β := β) μ
    let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).StronglyContinuous := ⟨fun _ => continuous_const⟩
    let : (IsometricAction.trivial : IsometricAction ℂ G ↥R).PreservesStar := ⟨fun _ _ => rfl⟩
    exact KK.Uniqueness.cl_eq_of_isKasparovProduct
      (rfl : KK.Uniqueness.cl (greenInflatedCycle μ e) = KK.Uniqueness.cl (greenInflatedCycle μ e))
      (rfl : KK.Uniqueness.cl C = KK.Uniqueness.cl C)
      (greenForwardProduct μ e (greenFixedCycle_operator_star μ d hf hπ hF hs))
      (greenInverseProduct μ d hf hπ hF hs)

theorem greenForwardClass_rightInverse :
    Function.RightInverse (greenForwardClass μ) (greenReducedAssemblyClass μ :
      ContinuousKasparovHomotopyClasses.{0,v,0,u,max u v} τ β →
      ContinuousKasparovHomotopyClasses.{0,0,0,max u v,max u v} σ σR) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ d =>
    obtain ⟨d₀,hd,hs,hπ⟩ := exists_greenOrdinaryEssentialRepresentative μ d
    let c := greenForwardCycle μ d₀
    let : c.E.StronglyContinuous := c.continuous_module
    rw [← hd,greenForwardClass_mk μ d₀ hs]
    have h := greenReducedAssemblyClass_fixed μ c (greenForwardCycle_fixed μ d₀)
      (greenForwardCycle_unital μ d₀ hπ) (greenForwardOrbit_continuous μ d₀)
    exact h.trans (KK.Group.CycleEquiv.mk_eq (greenForwardFixedCycleEquiv μ d₀ hπ))

theorem greenReducedAssemblyClass_bijective :
    Function.Bijective (greenReducedAssemblyClass μ :
      ContinuousKasparovHomotopyClasses.{0,v,0,u,max u v} τ β →
      ContinuousKasparovHomotopyClasses.{0,0,0,max u v,max u v} σ σR) :=
  ⟨(greenForwardClass_leftInverse μ).injective,(greenForwardClass_rightInverse μ).surjective⟩


end Bost.Criterion.Haar
