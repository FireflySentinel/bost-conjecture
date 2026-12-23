module

public import Bost.Amenable.HigsonKasparovDualDiracPaths
public import Bost.Amenable.Asymptotic.CompHom
public import Bost.Amenable.Asymptotic.ConstantPath


@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Bost.Analytic Bost.KK Bost.Asymptotic Bost.Statement
open scoped ZeroAtInfty unitInterval

namespace Bost.Asymptotic

variable {G A A' B : Type*} [Group G] [TopologicalSpace G] [NonUnitalCStarAlgebra A]
  [NonUnitalCStarAlgebra A'] [NonUnitalCStarAlgebra B] {α : Bost.IsometricAction ℂ G A}
  {α' : Bost.IsometricAction ℂ G A'} {β : Bost.IsometricAction ℂ G B}

def AsymptoticMorphism.precompose (φ : AsymptoticMorphism α β) (ψ : A' →⋆ₙₐ[ℂ] A)
    (hψ : ∀ g a, ψ (α' g a) = α g (ψ a)) : AsymptoticMorphism α' β :=
  have hc : Continuous ψ := AddMonoidHomClass.continuous_of_bound ψ 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le ψ a).trans_eq (one_mul _).symm
  { map := fun t a => φ.map t (ψ a)
    bounded := fun a => φ.bounded (ψ a)
    continuous_time := fun a => φ.continuous_time (ψ a)
    equicontinuous_orbit := by
      rintro ⟨g₀,a₀⟩
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      have h := Metric.equicontinuousAt_iff_right.mp (φ.equicontinuous_orbit (g₀,ψ a₀)) ε hε
      have ht : Tendsto (fun p : G × A' => (p.1,ψ p.2)) (𝓝 (g₀,a₀)) (𝓝 (g₀,ψ a₀)) :=
        (continuous_fst.prodMk (hc.comp continuous_snd)).tendsto _
      filter_upwards [ht.eventually h] with p hp t
      exact hp t
    asymptotic_mul := fun a b => (φ.asymptotic_mul (ψ a) (ψ b)).congr fun t => by rw [map_mul]
    asymptotic_add := fun a b => (φ.asymptotic_add (ψ a) (ψ b)).congr fun t => by rw [map_add]
    asymptotic_smul := fun c a => (φ.asymptotic_smul c (ψ a)).congr fun t => by rw [map_smul]
    asymptotic_star := fun a => (φ.asymptotic_star (ψ a)).congr fun t => by rw [map_star]
    asymptotic_equivariant := fun g a => (φ.asymptotic_equivariant g (ψ a)).congr fun t => by
      rw [hψ] }

end Bost.Asymptotic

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

local instance factEndpoints : Fact (Bost.Statement.IsCStar ℂ (HilbertAlgebra H)) :=
  ⟨hilbertAlgebra_isCStar⟩

local instance EndpointsCStar : CStarAlgebra (M).adjointable :=
  Bost.Analytic.HilbertModule.complexAdjointable M

local instance EndpointsPreservesStar : (hilbertAlgebraAction A).PreservesStar :=
  hilbertAlgebraAction_preservesStar A

def dualDiracPrecomposed :
    AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (hilbertAlgebraAction A) :=
  (dualDiracAsymptotic A hcocycle).precompose (pullHom.comp downSections) fun g x =>
    congrArg (pullHom.comp downSections) (suspensionAction_dualUnit g x)

def dualDiracSuspension :
    AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (E).compacts.alg.action :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  (dualDiracPrecomposed A hcocycle).compHom (compactLeft A hlinear hcocycle)
    (compactLeft_equivariant A hlinear hcocycle)

def evaluationHom (r : I) : C(I,HilbertAlgebra H) →⋆ₙₐ[ℂ] HilbertAlgebra H where
  toFun f := f r
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [CompleteSpace H] in
theorem continuous_compactLeft : Continuous (compactLeft A hlinear hcocycle) :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  AddMonoidHomClass.continuous_of_bound (compactLeft A hlinear hcocycle) 1 fun a =>
    (NonUnitalStarAlgHom.norm_apply_le (compactLeft A hlinear hcocycle) a).trans_eq
      (one_mul _).symm

def compactSections : C(I,HilbertAlgebra H) →⋆ₙₐ[ℂ] C(I,(E).compacts.alg.carrier) :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  { toFun := fun f => ⟨fun r => compactLeft A hlinear hcocycle (f r),
      (continuous_compactLeft A hlinear hcocycle).comp f.continuous⟩
    map_smul' := fun z f => ContinuousMap.ext fun r =>
      map_smul (compactLeft A hlinear hcocycle) z (f r)
    map_zero' := ContinuousMap.ext fun _ => map_zero (compactLeft A hlinear hcocycle)
    map_add' := fun f f' => ContinuousMap.ext fun r =>
      map_add (compactLeft A hlinear hcocycle) (f r) (f' r)
    map_mul' := fun f f' => ContinuousMap.ext fun r =>
      map_mul (compactLeft A hlinear hcocycle) (f r) (f' r)
    map_star' := fun f => ContinuousMap.ext fun r =>
      map_star (compactLeft A hlinear hcocycle) (f r) }

def endpointMorphism (Θ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (Bost.Analytic.sectionAction (J:=I) (hilbertAlgebraAction A))) (r : I) :
    AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (E).compacts.alg.action :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  (Θ.compHom (evaluationHom r) fun _ _ => rfl).compHom (compactLeft A hlinear hcocycle)
    (compactLeft_equivariant A hlinear hcocycle)

omit [CompleteSpace H] in
theorem nonempty_homotopy_endpointMorphism
    (Θ : AsymptoticMorphism (suspensionAction (dualUnit.{u,v} G).alg.action 1)
      (Bost.Analytic.sectionAction (J:=I) (hilbertAlgebraAction A))) :
    Nonempty (Homotopy (endpointMorphism A hlinear hcocycle Θ 0)
      (endpointMorphism A hlinear hcocycle Θ 1)) :=
  letI := Bost.Statement.GAlgebra.toNonUnitalCStarAlgebra (E).compacts.alg
  ⟨{ path := Θ.compHom (compactSections A hlinear hcocycle) fun g f =>
        ContinuousMap.ext fun r => compactLeft_equivariant A hlinear hcocycle g (f r)
     start := fun _ _ => rfl
     finish := fun _ _ => rfl }⟩

end Bost.Amenable.HigsonKasparov
