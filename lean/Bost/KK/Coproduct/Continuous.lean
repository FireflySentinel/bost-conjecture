module

public import Bost.KK.Coproduct.Action
public import Bost.LocallyCompact.KasparovCycle

@[expose] public noncomputable section

open scoped Classical
namespace Bost.KK.Coproduct

open Analytic RealCStar Statement

universe u v w w'


variable {𝕜 : Type} [RCLike 𝕜] {B : Type u} [NonUnitalNormedRing B] [StarRing B] [CStarRing B]
  [NormedSpace 𝕜 B] [StarModule 𝕜 B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B]
  [CompleteSpace B] {ι : Type}

  [Fact (IsCStar 𝕜 B)] {G : Type v} [Group G] {β : IsometricAction 𝕜 G B}
  (D : ι → EquivariantHilbertModule.{w} β)

local notation "M" => fun i => EquivariantHilbertModule.hilbert (D i)
local notation "H" => moduleSum M

theorem closed_continuous {X Y Z : Type*} [TopologicalSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y → Z) (K : ℝ) (hk : 0 < K)
    (h : ∀ t a b, dist (f t a) (f t b) ≤ K * dist a b) :
    IsClosed {a | Continuous fun t => f t a} := by
  rw [← closure_subset_iff_isClosed]
  intro a ha
  rw [Set.mem_ofPred_eq, continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨b, hb, hab⟩ := Metric.mem_closure_iff.mp ha (ε / 3 / K) (by positivity)
  have hw : K * dist a b < ε / 3 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hk).mp hab
  have hbt := Metric.continuousAt_iff'.mp (Continuous.continuousAt hb (x := t))
    (ε/3) (by positivity)
  filter_upwards [hbt] with s hs
  have h₁ := (h s a b).trans_lt hw
  have h₂ := (h t a b).trans_lt hw
  change dist (f s b) (f t b) < ε / 3 at hs
  have hl := dist_triangle (f s a) (f s b) (f t a)
  have hr := dist_triangle (f s b) (f t b) (f t a)
  rw [dist_comm (f t b) (f t a)] at hr
  change dist (f s a) (f t a) < ε
  linarith

variable [TopologicalSpace G] [∀ i, (D i).StronglyContinuous]

instance stronglyContinuous : (equivariant D).StronglyContinuous where
  continuous_orbit := by
    refine induction M (Q := fun x => Continuous fun g => (equivariant D).act g x)
      (closed_continuous (fun g x => (equivariant D).act g x) 1 one_pos ?_) ?_ ?_ ?_
    · intro g a b
      rw [((equivariant D).act g).isometry.dist_eq, one_mul]
    · simp only [map_zero]
      exact continuous_const
    · intro a b ha hb
      simp only [map_add]
      exact ha.add hb
    · intro i x
      rw [show (fun g => (equivariant D).act g (inj M i x)) =
          (fun g => inj M i ((D i).act g x)) from funext fun g => act_inj D g i x]
      exact (inj M i).continuous.comp
        (EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := D i) x)

end Bost.KK.Coproduct
