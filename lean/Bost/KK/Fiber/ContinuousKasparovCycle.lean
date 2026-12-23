module

public import Bost.KK.Fiber.KasparovCycle

@[expose] public noncomputable section
open ContinuousLinearMap
open scoped unitInterval

namespace Bost.KK.Fiber


open Analytic Statement RealCStar

universe w
variable {𝕜 : Type} [RCLike 𝕜] {G : Type*} [Group G] [TopologicalSpace G]
  {A B : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] [NormedSpace 𝕜 A]
  [NonUnitalNormedRing B] [StarRing B] [CStarRing B] [NormedSpace 𝕜 B] [StarModule 𝕜 B]
  [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [CompleteSpace B] [Fact (IsCStar 𝕜 B)]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B}

variable (Q : ContinuousKasparovCycle.{_, _, _, _, w} α (sectionAction (J := I) β))

private theorem continuous_orbits_of_dense {H V : Type*} [TopologicalSpace H] [NormedAddCommGroup V]
    (U : H → V → V) (hi : ∀ g, Isometry (U g)) {s : Set V} (hd : Dense s)
    (hc : ∀ x ∈ s, Continuous fun g => U g x) (v : V) : Continuous fun g => U g v := by
  have h := continuous_prod_of_dense_continuous_lipschitzWith'
    (fun p : H × V => U p.1 p.2) 1 hd (fun g => (hi g).lipschitzWith) hc
  exact h.comp (continuous_id.prodMk continuous_const)

omit [CStarRing A] in
theorem fiberContinuousModule (t : I) : (fiberEquivariant Q.E t).StronglyContinuous := by
  refine ⟨fun v => ?_⟩
  refine continuous_orbits_of_dense (fun g : G => (fiberAct Q.E t g : (fiberModule Q.E.hilbert t).V → _))
    (fun g => (fiberAct Q.E t g).isometry) (dense_evaluation Q.E.hilbert t) ?_ v
  rintro _ ⟨x, rfl⟩
  simp only [fiberAct_eval]
  exact (evaluation Q.E.hilbert t).continuous.comp (Q.continuous_module.continuous_orbit x)

omit [CStarRing A] in
theorem fiberContinuousDefect (t : I) (a : A) :
    Continuous fun g : G =>
      ((fiberEquivariant Q.E t).translateMap g (fiberOperatorHom Q.E.hilbert t Q.operator).val -
        (fiberOperatorHom Q.E.hilbert t Q.operator).val) * fiberRepresentation t Q.toKasparovCycle a := by
  let T (g : G) : Q.E.hilbert.adjointable :=
    (Q.E.translate g Q.operator - Q.operator) * repAdjHom Q.toKasparovCycle a
  have hT : Continuous T := (Q.continuous_equivariance_defect a).subtype_mk _
  have h := (fiberOperatorCLM Q.E.hilbert t).continuous.comp hT
  have he : (fun g : G => ((fiberEquivariant Q.E t).translateMap g
      (fiberOperatorHom Q.E.hilbert t Q.operator).val -
        (fiberOperatorHom Q.E.hilbert t Q.operator).val) * fiberRepresentation t Q.toKasparovCycle a) =
      fun g : G => fiberOperatorCLM Q.E.hilbert t (T g) := by
    funext g
    exact congrArg Subtype.val (fiberEquivariance_formula t Q.toKasparovCycle g a)
  exact he.symm ▸ h

def fiberCycle (t : I) : ContinuousKasparovCycle.{_, _, _, _, w} α β where
  toKasparovCycle := fiberKasparovCycle t Q.toKasparovCycle
  continuous_domain := Q.continuous_domain
  continuous_codomain := ⟨fun b =>
    (ContinuousMap.evalCLM 𝕜 t).continuous.comp
      (Q.continuous_codomain.continuous_orbit (ContinuousMap.const I b))⟩
  continuous_module := fiberContinuousModule Q t
  continuous_equivariance_defect := fiberContinuousDefect Q t

def fiberEvaluation (t : I) : KasparovFiberEvaluation Q.toKasparovCycle t (fiberCycle Q t).toKasparovCycle :=
  kasparovEvaluation t Q.toKasparovCycle

omit [CStarRing A] in
theorem fiberSA (t : I) (hQ : star Q.operator = Q.operator) : star (fiberCycle Q t).operator = (fiberCycle Q t).operator := by
  let f := fiberOperatorHom Q.E.hilbert t
  change star (f Q.operator) = f Q.operator
  exact (map_star f Q.operator).symm.trans (congrArg f hQ)

end Bost.KK.Fiber
