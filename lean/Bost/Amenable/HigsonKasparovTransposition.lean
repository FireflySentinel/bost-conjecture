module

public import Bost.Amenable.HigsonKasparovVacuumMain

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace BoundedContinuousFunction
open scoped ZeroAtInfty unitInterval

namespace Bost.Amenable.HigsonKasparov

open Bost.Analytic Bost.Statement Bost.KK Bost.Asymptotic Bost.Criterion.Universal
  ContinuousField FockSpace OAI.Pureness

universe u v

local instance vacuumFinalOpenTime : LocallyCompactSpace OpenTime :=
  isOpen_Ioo.locallyCompactSpace

local instance vacuumFinalDiracBase : LocallyCompactSpace DiracBase.{u} :=
  Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace

local instance vacuumFinalCube : LocallyCompactSpace (openCube 1) :=
  isOpen_openCube_one.locallyCompactSpace

local notation "T" => Set.Ici (1 : ℝ)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : AffineData H G) (hlinear : ∀ x, Continuous fun g => A.linear g x)
  (hcocycle : Continuous A.cocycle)

local notation "Ed" => diracBottTarget A hlinear hcocycle

local instance vacuumFinalAdjointable : CStarAlgebra (Ed).module.hilbert.adjointable :=
  have : Fact (IsCStar ℂ (diracCoefficient.{u,v} G).alg.carrier) :=
    ⟨(diracCoefficient.{u,v} G).admissible.2.1⟩
  Bost.Analytic.HilbertModule.complexAdjointable _

variable [LocallyCompactSpace G]

variable {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J] {F : J → Type*}
  [∀ i, NonUnitalCStarAlgebra (F i)]
  (ex : ∀ i, F i →⋆ₙₐ[ℂ] Sections (HilbertAlgebra H) (OperatorFiber H))
  (hc : ∀ i x t s, IsCompactOperator ((ex i x).2 t s)) (hσ : IsBasicFamily ex)
  (equivariant : ∀ g i x, ∃ j y,
    hilbertAlgebraAction A g (diracSections ex hc i x).1 = (diracSections ex hc j y).1 ∧
    Tendsto (fun t => ‖fiberAction A t g ((diracSections ex hc i x).2 t) -
      (diracSections ex hc j y).2 t‖) Deformation.zeroFilter (𝓝 0))

include ex hc hσ equivariant in
theorem eqvGen_vacuum_central_transposition (h₀ : ∀ g, A.cocycle g = 0)
    (v : QuasicentralUnit (Ed).compacts.alg.action (Ed).compactsInclusion
      (range (vacuumSectionOperator A hlinear hcocycle)))
    (φ : AsymptoticMorphism
      (suspensionAction (suspensionAction (dualUnit.{u,v} G).alg.action 1) 1)
      (Ed).compacts.alg.action)
    (hφ : letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (Ed).compacts.alg
      IsCentralMorphism (Ed).compactsInclusion v.unit
        (vacuumSectionOperator A hlinear hcocycle) φ) :
    Relation.EqvGen (fun x y => Nonempty (Bost.Asymptotic.Homotopy x y)) φ
      (transposition A hlinear hcocycle ex hc hσ equivariant h₀) := by
  obtain ⟨φ₀, hφ₀⟩ := exists_scalarCentral.{u,v} (G := G)
  let ψ := vacuumLift A hlinear hcocycle h₀ φ₀
  have hψ (t : T) (x) : ψ.map t x = vacuumIdealHom A hlinear hcocycle (φ₀.map t x) := rfl
  have h₁ := eqvGen_of_vacuumCentral A hlinear hcocycle h₀ v
    (vacuumUnit A hlinear hcocycle h₀ v) φ ψ hφ
    (isCentralMorphism_vacuumScalar A hlinear hcocycle h₀ v φ₀ hφ₀ ψ hψ)
  have h₂ := nonempty_homotopy_vacuumScalar A hlinear hcocycle h₀ φ₀ hφ₀ ψ hψ
  have h₃ := eqvGen_transposition_vacuumReparam A hlinear hcocycle ex hc hσ equivariant h₀
  exact eqvGen_of_two_homotopies h₁ h₂ h₃

end Bost.Amenable.HigsonKasparov
