module

public import Bost.Analytic.InternalTensorAction
public import Bost.LocallyCompact.KasparovCycle

@[expose] public section

noncomputable section
open Set Filter UniformSpace Completion
open OAI.LittleFinitistic
open scoped Topology

namespace Bost.Analytic.KasparovCycle

variable {G B C : Type*} [Group G] [TopologicalSpace G]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]
    {β : IsometricAction ℂ G B} {γ : IsometricAction ℂ G C} (c : KasparovCycle β γ)
    (hunit : c.representation 1 = 1) (E : EquivariantHilbertModule β)
    [E.StronglyContinuous] [c.E.StronglyContinuous]

local notation "M" => E.hilbert
local notation "T" => c.completedTensor hunit E.hilbert
local notation "X" => c.balancedTensor hunit E.hilbert
local notation "F" => c.equivariantInternalTensor hunit E


private def creationCLM : (M).V →L[ℂ] (c.E.hilbert.V →L[ℂ] T) :=
  ({ toFun := c.tensorCreation hunit (M)
     map_add' x y := by
       ext z
       exact map_add (c.tensorCreationLeft hunit (M) z) x y
     map_smul' r x := by
       ext z
       exact map_smul (c.tensorCreationLeft hunit (M) z) r x } : (M).V →ₗ[ℂ] (c.E.hilbert.V →L[ℂ] T)).mkContinuous
    1 (fun x => (c.norm_tensorCreation_le hunit (M) x).trans_eq (one_mul _).symm)

private theorem orbit_continuous_tmul (x : (M).V) (y : c.E.hilbert.V) :
    Continuous fun g : G => (F).act g (c.tensorCreation hunit (M) x y) := by
  have h₁ : Continuous fun g : G => E.act g x :=
    EquivariantHilbertModule.StronglyContinuous.continuous_orbit x
  have h₂ : Continuous fun g : G => c.E.act g y :=
    EquivariantHilbertModule.StronglyContinuous.continuous_orbit y
  refine ((c.creationCLM hunit E).continuous.comp h₁ |>.clm_apply h₂).congr (fun g => ?_)
  exact (c.completedTensorAction_creation hunit E g x y).symm

private theorem orbit_continuous_separated (z : c.separatedTensor hunit (M)) :
    Continuous fun g : G => (F).act g (c.tensorInclusion hunit (M) z) := by
  induction z using Submodule.Quotient.induction_on with | _ z =>
  letI := (M).rightCoefficientModule
  letI := c.leftCoefficientModule hunit
  let D : X →ₗ[ℂ] T := (c.tensorInclusion hunit (M)).toLinearMap.comp (c.tensorRadical hunit (M)).mkQ
  change Continuous fun g : G => (F).act g (D z)
  induction z using BalancedTensor.induction_on with
  | hz =>
      simp only [map_zero]
      exact (show Continuous (fun _ : G => (0 : T)) from continuous_const).congr
        (fun g => (map_zero ((F).act g)).symm)
  | ht x y => exact c.orbit_continuous_tmul hunit E x y
  | ha x y hx hy =>
      simp only [map_add]
      exact (hx.add hy).congr fun g => (map_add ((F).act g) (D x) (D y)).symm

theorem equivariantInternalTensor_stronglyContinuous : (F).StronglyContinuous := by
  constructor
  intro x
  apply continuous_iff_continuousAt.mpr
  intro g
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨_,⟨z,rfl⟩,hz⟩ :=
    Metric.mem_closure_iff.mp (c.dense_tensorInclusion hunit (M) x) (ε/4) hε'
  let y : (F).hilbert.V := c.tensorInclusion hunit (M) z
  have h : ∀ᶠ t in 𝓝 g, dist ((F).act t y) ((F).act g y) < ε/4 :=
    Metric.tendsto_nhds.mp (c.orbit_continuous_separated hunit E z).continuousAt _ hε'
  filter_upwards [h] with t ht
  have hdist := dist_triangle4 ((F).act t x) ((F).act t y) ((F).act g y) ((F).act g x)
  have hz' : dist x y < ε/4 := hz
  have hz'' : dist y x < ε/4 := (dist_comm y x).trans_lt hz'
  have ht' := ((F).act t).isometry.dist_eq x y
  have hg' := ((F).act g).isometry.dist_eq y x
  exact hdist.trans_lt (by linarith [ht', hg'])

end Bost.Analytic.KasparovCycle
