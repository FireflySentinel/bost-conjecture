module

public import Bost.LocallyCompact.HaarProjectedFrameState
public import Bost.LocallyCompact.HaarScalarTestAlgebra
public import Bost.LocallyCompact.HaarCenteredWord

@[expose] public section

noncomputable section
open Function MeasureTheory MeasureTheory.Measure Bost.Analytic

namespace Bost.LocallyCompact.HaarWords

open Bost.An Bost.An.Ops Bost.An.Kernel Bost.LocallyCompact.haarPathSpace

variable {𝕜 A V : Type*} {G X : Type} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [NormedSpace ℝ A] [IsScalarTower ℝ 𝕜 A]
  [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A]
  [IsScalarTower 𝕜 A A] [SMulCommClass 𝕜 A A]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V] [CompleteSpace V]
  [TopologicalSpace X] [DiscreteTopology X] [MulAction G X] [ContinuousSMul G X]
  (α : IsometricAction 𝕜 G A) [α.StronglyContinuous] {μ : Measure G} [SigmaFinite μ] [IsMulLeftInvariant μ]
  (P : CovariantRepresentation (unitizationAction α) V) [P.StronglyContinuous]

local notation "B" => BanachUnitization 𝕜 (HaarCrossedProduct α μ)
local notation "D" => TrivSqZeroExt ℝ V
local notation "ν" => HaarLabel.measure μ
local notation "W" p => (HaarFamilyWeight.act (frameStateFamilyWeight α P p))

variable {C : Conn G} {o : X} (hC : C.RespectsCosetLabels o) (hfinite : C.FinitePatterns)
  (p : (BanachUnitization 𝕜 (HaarCrossedProduct α μ))) (hp : p*p = p) (F : State G ℝ) (hF : ScalarChartTest F) (e : V)

def projectedScalarInput : relative C ν nextFrame (W p) :=
  let Q := projectedScalarState α P p F e
  let hQ := projectedScalarState_admissible α P p hp F e hF.smooth hF.supported hF.faces hF.continuous
  eval C ν nextFrame (W p) ⟨Q.restart.read,hQ.restart.stable hC hfinite hp (restart_top Q)⟩

theorem projectedScalarInput_read_zero (j : Row G) (hj : j.v 0 = 0) (hi : 0 ∉ j.I) :
    (projectedScalarInput α P hC hfinite p hp F hF e).val.val j =
      (projectedScalarState α P p F e).read j := by
  let Q := projectedScalarState α P p F e
  let hQ := projectedScalarState_admissible α P p hp F e hF.smooth hF.supported hF.faces hF.continuous
  let a : haarPathSpace C ν nextFrame (W p) := ⟨Q.restart.read,hQ.restart.stable hC hfinite hp (restart_top Q)⟩
  change (haarPathSpace.P a).val j = Q.read j
  exact ((reset_eq a).restrict j hj hi).symm.trans ((hQ.supported.reset).restrict j hj hi).symm

theorem projectedScalarInput_nodeColumn (x : Node G) (J : Column) :
    (nodeColumn x (projectedScalarInput α P hC hfinite p hp F hF e) J).snd =
      let j := space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J
      ∫ a, P.homogeneous (HaarLabel.groupValue a) (taggedCoefficient α p a)
        (F j.x (nextFrame j.c a) j.v j.I • e) ∂ν := by
  let j := space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J
  have hj : j.v 0 = 0 := by simp [j,space.colRow,Row.atZero,centreTime]
  have hi : 0 ∉ j.I := fun h => lt_irrefl _ (J.property _ h)
  change ((projectedScalarInput α P hC hfinite p hp F hF e).val.val j).snd = _
  rw [projectedScalarInput_read_zero α P hC hfinite p hp F hF e j hj hi]
  rfl

theorem projectedScalarInput_oldColumn (hRecent : RecentScalarTest F) (x : Node G)
    (J : Column) (i : ℤ) (hi : i ∈ J.val) (hv : x.v (i+x.l) ≤ x.v x.l-1) :
    nodeColumn x (projectedScalarInput α P hC hfinite p hp F hF e) J = 0 := by
  let j := space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J
  have h0 : j.v 0 = 0 := by simp [j,space.colRow,Row.atZero,centreTime]
  have hI : 0 ∉ j.I := fun h => lt_irrefl _ (J.property _ h)
  have hjv : j.v i ≤ j.v 0-1 := by
    change x.v (i+x.l)-x.v x.l ≤ _
    linarith
  change (projectedScalarInput α P hC hfinite p hp F hF e).val.val j = 0
  rw [projectedScalarInput_read_zero α P hC hfinite p hp F hF e j h0 hI]
  simp only [State.read,projectedScalarState,projectedFrameState,Gr.mk_apply,frameProjection,
    hRecent j.x _ j.v j.I i hi hjv,zero_smul,map_zero,integral_zero]

theorem projectedScalarInput_entry (hRecent : RecentScalarTest F) (x : Node G) {m : ℕ} (hl : x.l = m)
    (hm : x.v 0+1 ≤ x.v x.l) (I : Finset ℤ) (hI : ∀ i ∈ I, i < 0) (a : Gr ℝ) :
    let u := projectedScalarInput α P hC hfinite p hp F hF e
    (((-1 : ℝ)^(m*I.card) • ((Gr.mapHom (algebraMap ℝ D) a * nodeCenter x u) (I ∪ future m))) : D).snd =
      ∑ J ∈ Column.window m, entry a m I (J.move m) •
        (let j := space.colRow x.b x.tame x.v x.l (x.cuts.before x.hl) x.c J
         ∫ z, P.homogeneous (HaarLabel.groupValue z) (taggedCoefficient α p z)
           (F j.x (nextFrame j.c z) j.v j.I • e) ∂ν) := by
  let u := projectedScalarInput α P hC hfinite p hp F hF e
  have h := nodeEntry_window x u hl hm I hI a (projectedScalarInput_oldColumn α P hC hfinite p hp F hF e hRecent x)
  have he := congrArg (TrivSqZeroExt.sndHom (R := ℝ) (M := V)) h.symm
  rw [map_sum] at he
  simpa only [LinearMap.map_smul,TrivSqZeroExt.sndHom_apply,projectedScalarInput_nodeColumn] using he

end Bost.LocallyCompact.HaarWords
