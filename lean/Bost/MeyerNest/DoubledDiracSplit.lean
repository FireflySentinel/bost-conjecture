module

public import Bost.MeyerNest.CliffordOrdinaryProduct
public import Bost.KK.External.TensorObject
public import Bost.MeyerNest.DeRhamStabilizerClass
public import Bost.MeyerNest.DoubledCliffordTransport
public import Bost.MeyerNest.DoubledInducedCoefficient
public import Bost.MeyerNest.SymmetricCompactFixedPoint
public import Bost.MeyerNest.CompactStageResolution

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Bost.Lafforgue.SymGroup

open Bost.KK Bost.KK.ScalarIndex Bost.MeyerNest Bost.Analytic

variable {ι : Type} [Fintype ι] [DecidableEq ι] (S : SymGroup ι)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (q : G →* S.G) (hq : Continuous q)

local instance doubledDiracScalarCStar : Fact (Bost.Statement.IsCStar ℂ ℂ) :=
  ⟨Bost.Criterion.Haar.scalar_isCStar ℂ⟩

local notation "C" => S.doubled.chart
local notation "p" => S.doubledDiagonal.comp q
local notation "hp" => S.continuous_doubledDiagonal.comp hq
local notation "Γ" => doubledCliffordGradingOn S.doubledVectorIsometry
local notation "hΓ" => doubledCliffordGradingOn_star S.doubledVectorIsometry
local notation "hΓsq" => doubledCliffordGradingOn_square S.doubledVectorIsometry
local notation "hGrade" => doubledCliffordGradingOn_implements S.doubledVectorIsometry
local notation "hFix" => (fun g => S.doubled_cliffordTransport_grading (q g))
local notation "X₀" => trivialCoeffObj (𝕜:=ℂ) (G:=G) ℂ

private def scalarUnitIso : (X₀ : Obj.{0} ℂ G) ≅ Obj.unit := by
  let f : EquivHom (X₀ : Obj.{0} ℂ G) Obj.unit :=
    { toHom :=
        { toFun := ULift.up
          map_zero' := rfl
          map_add' := fun _ _ => rfl
          map_mul' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          map_star' := fun _ => rfl }
      equivariant := fun _ _ => rfl }
  exact KKCone.isoOfBijective f ULift.up_bijective

theorem exists_doubledDiracScalarFactorization :
    ∃ (x : Obj.unit ⟶ S.doubledCliffordObject q hq) (d : S.doubledCliffordObject q hq ⟶ Obj.unit),
      ∀ K : compactSubgroups G,
        (compactRestriction (𝕜:=ℂ) K).map x ≫ (compactRestriction (𝕜:=ℂ) K).map d =
          𝟙 ((compactRestriction (𝕜:=ℂ) K).obj Obj.unit) := by
  let : LocallyCompactSpace (Matrix (ι × Fin 2) (ι × Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (ι × Fin 2 → ι × Fin 2 → ℝ))
  let : LocallyCompactSpace S.doubled.G := S.doubled.isClosed_G.locallyCompactSpace
  obtain ⟨s,hs,he⟩ := (C).exists_cliffordOrdinaryFactorization p hp Γ hΓ hΓsq hGrade hFix
  let y := cls ((C).cliffordOrdinaryDirac p hp Γ hΓ hΓsq hGrade hFix hs)
  let x := cls ((C).cliffordOrdinaryEta p hp Γ hΓ hΓsq hGrade hFix)
  let j := scalarUnitIso (G:=G)
  refine ⟨j.inv ≫ x,y ≫ j.hom,fun K => ?_⟩
  let : LocallyCompactSpace K.1 := K.2.isClosed.locallyCompactSpace
  let r := compactRestriction (𝕜:=ℂ) K
  let a := (p).comp K.1.subtype
  have ha : Continuous a := (hp).comp continuous_subtype_val
  have hR : IsCompact ((K.1.map p : Subgroup S.doubled.G) : Set S.doubled.G) := K.2.image hp
  obtain ⟨v,hv⟩ := S.doubled.compactSubgroup_exists_fixedPoint (K.1.map p) hR
  have hfix (g : K.1) : a g • v = v := hv ⟨a g,⟨g,g.property,rfl⟩⟩
  have hphase : r.map (cls (X:=X₀) (Y:=X₀) (((C).deRhamOrdinaryPhaseCycle hs).pullbackGroup p hp)) =
      𝟙 (r.obj X₀) := by
    change cls (((C).deRhamOrdinaryPhaseCycle hs).pullbackGroup a ha) = 𝟙 (r.obj X₀)
    exact (C).deRhamOrdinaryPhaseClass_pullback_fixed hs a ha v hfix
  have hxy : r.map x ≫ r.map y = 𝟙 (r.obj X₀) := by
    rw [← r.map_comp]
    exact (congrArg r.map he).trans hphase
  change r.map (j.inv ≫ x) ≫ r.map (y ≫ j.hom) = 𝟙 (r.obj Obj.unit)
  simp only [r.map_comp,Category.assoc]
  rw [← Category.assoc (r.map x),hxy,Category.id_comp,← r.map_comp,j.inv_hom_id,r.map_id]

theorem exists_doubledDiracScalarSplit :
    ∃ d : S.doubledCliffordObject q hq ⟶ Obj.unit,
      ∀ K : compactSubgroups G, IsSplitEpi ((compactRestriction (𝕜:=ℂ) K).map d) := by
  obtain ⟨x,d,h⟩ := S.exists_doubledDiracScalarFactorization q hq
  exact ⟨d,fun K => ⟨⟨⟨(compactRestriction (𝕜:=ℂ) K).map x,h K⟩⟩⟩⟩

end Bost.Lafforgue.SymGroup
