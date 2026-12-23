module

public import Bost.Criterion.Gamma.GenericNatural
public import Bost.KK.BottNaturalityBridge
public import Bost.KK.Descent.SourceClass

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace ContinuousLinearMap

namespace Bost.Criterion.Gamma.Regular

open Analytic Statement KK KK.External

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem cls_push_of_images {X D D' : Obj.{max u v} ℂ G} (g : EquivHom D D') (c : X.Cycle D)
    (e : X.Cycle D') (hess : Essential c) (hc0 : c.operator = 0) (he0 : e.operator = 0)
    (hcg : c.grading = 1) (heg : e.grading = 1)
    (T₀ : c.E.hilbert.V →L[ℂ] e.E.hilbert.V)
    (hinner : ∀ x y, e.E.hilbert.inner (T₀ x) (T₀ y) = g.toHom (c.E.hilbert.inner x y))
    (hact : ∀ k x, e.E.act k (T₀ x) = T₀ (c.E.act k x))
    (hrep : ∀ a x b, e.representation a (e.E.hilbert.right b (T₀ x)) =
      e.E.hilbert.right b (T₀ (c.representation a x)))
    (hmem : ∀ a y, e.representation a y ∈ imageSpan D D' c.E.hilbert e.E.hilbert T₀) :
    cls c ≫ ofHom g = cls e := by
  let T : c.E.hilbert.V →L[ℂ] (D'.alg.carrier →L[ℂ] e.E.hilbert.V) :=
    e.E.hilbert.right.flip.comp T₀
  have hsa : star c.operator = c.operator := by rw [hc0, star_zero]
  have hea : star e.operator = e.operator := by rw [he0, star_zero]
  let P : PushComparison c e g :=
    { T := T
      inner := fun x y b b' => by
        change e.E.hilbert.inner (e.E.hilbert.right b (T₀ x)) (e.E.hilbert.right b' (T₀ y)) = _
        rw [e.E.hilbert.inner_right, ← e.E.hilbert.inner_star (T₀ y),
          e.E.hilbert.inner_right, star_mul, e.E.hilbert.inner_star, hinner, mul_assoc]
      rep := fun a x b => hrep a x b
      grading := fun x b => by
        change e.grading.val (e.E.hilbert.right b (T₀ x)) =
          e.E.hilbert.right b (T₀ (c.grading.val x))
        rw [hcg, heg]
        rfl
      act := fun k x b => by
        change e.E.act k (e.E.hilbert.right b (T₀ x)) =
          e.E.hilbert.right (D'.alg.action k b) (T₀ (c.E.act k x))
        rw [e.E.act_right, hact]
      operator := fun x b => by
        change e.operator.val (e.E.hilbert.right b (T₀ x)) =
          e.E.hilbert.right b (T₀ (c.operator.val x))
        rw [hc0, he0]
        change (0 : e.E.hilbert.V) = e.E.hilbert.right b (T₀ 0)
        rw [map_zero, map_zero]
      rep_mem := fun a y => by
        have h : Set.range (fun p : c.E.hilbert.V × D'.alg.carrier => T p.1 p.2) =
            Set.range (fun p : c.E.hilbert.V × D'.alg.carrier =>
              e.E.hilbert.right p.2 (T₀ p.1)) := rfl
        rw [h]
        exact hmem a y }
  obtain ⟨d, hd, ⟨w⟩⟩ := exists_push c hsa g
  rw [← hd]
  refine (P.class_eq w hess hsa hea fun a => ?_).symm
  rw [he0]
  change (0 : e.E.hilbert.V →L[ℂ] e.E.hilbert.V) * e.representation a =
    e.representation a * 0
  rw [zero_mul, mul_zero]

end Bost.Criterion.Gamma.Regular
