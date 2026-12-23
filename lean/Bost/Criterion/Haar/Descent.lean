module

public import Bost.Criterion.Haar.LiftObj
public import Bost.Statement.Assembly

@[expose] public noncomputable section
attribute [local irreducible] HomotopyGroup.commGroup Bost.Analytic.nonUnitalKComparisonMap
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w


variable {𝕜 : Type} [RCLike 𝕜] [BottData 𝕜] [NeZero (BottData.d 𝕜)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsMulLeftInvariant μ] [SFinite μ]
  [LocallyCompactSpace G] [T2Space G]


variable [NeZero (BottData.c 𝕜)]

variable {X Y Z : Obj.{u} 𝕜 G}

def descend (x : X ⟶ Y) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ X.alg) 0 →+
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ Y.alg) 0 :=
  liftK μ 0 x

theorem descend_comp (x : X ⟶ Y) (y : Y ⟶ Z) :
    descend μ (x ≫ y) = (descend μ y).comp (descend μ x) :=
  liftK_comp μ 0 x y

theorem descend_hom (f : EquivHom X Y) :
    descend μ (ofHom f) = crossedComparison μ X.alg Y.alg f.toHom (continuous f)
      f.equivariant (continuous_crossed μ f) :=
  liftK_ofHom μ 0 f

def value (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous] [B.action.StronglyContinuous]
    (x : GAlgebra.KK.{u,v,u} A B) (h : A.Admissible ∧ B.Admissible) :
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ A) 0 →+
    NonUnitalK.{max u v} 𝕜 (I := GAlgebra.Crossed μ B) 0 := by
  exact liftKAlg μ 0 A B h.1 h.2 x

def descent : Descent.{u,v} 𝕜 μ :=
  fun A B _ _ x => dite (A.Admissible ∧ B.Admissible) (value μ A B x) fun _ => 0

theorem descent_eq (x : X ⟶ Y) : descent μ X.alg Y.alg x = descend μ x := by
  have h : X.alg.Admissible ∧ Y.alg.Admissible := ⟨X.admissible,Y.admissible⟩
  have hv := dite_eq_left (h := inferInstanceAs (Decidable (X.alg.Admissible ∧ Y.alg.Admissible))) (t := value μ X.alg Y.alg x) (e := fun _ => 0) h
  exact hv

theorem descent_eq_alg (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (x : Obj.mk A hA ⟶ Obj.mk B hB) : descent μ A B x = liftKAlg μ 0 A B hA hB x := by
  have h : A.Admissible ∧ B.Admissible := ⟨hA,hB⟩
  have hv := dite_eq_left (h := inferInstanceAs (Decidable (A.Admissible ∧ B.Admissible)))
    (t := value μ A B x) (e := fun _ => 0) h
  exact hv

theorem descent_hom (A B : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] (hA : A.Admissible) (hB : B.Admissible)
    (f : EquivHom (Obj.mk A hA) (Obj.mk B hB)) (c : (Obj.mk A hA).Cycle (Obj.mk B hB))
    (hc : KasparovCycle.IsHomomorphismCycle f.toHom c.toKasparovCycle)
    (φ : GAlgebra.Crossed μ A →ₙₐ[𝕜] GAlgebra.Crossed μ B) (hφ : Continuous φ)
    (e : ∀ x, toCrossed μ B hB ((algebraMap μ f).hom (fromCrossed μ A hA x)) = φ x) :
    descent μ A B (cls c) = nonUnitalKComparisonMap φ hφ 0 :=
  (descent_eq_alg μ A B hA hB (cls c)).trans
    ((congrArg (liftKAlg μ 0 A B hA hB)
        (ofHom_eq_of_isHomomorphismCycle f c hc).symm).trans
      (liftKAlg_ofHom μ 0 A B hA hB f φ hφ e))

theorem descent_product (A B C : GAlgebra.{u} 𝕜 G) [A.action.StronglyContinuous]
    [B.action.StronglyContinuous] [C.action.StronglyContinuous] (hA : A.Admissible)
    (hB : B.Admissible) (hC : C.Admissible) (x : (Obj.mk A hA).Cycle (Obj.mk B hB))
    (y : (Obj.mk B hB).Cycle (Obj.mk C hC)) (z : (Obj.mk A hA).Cycle (Obj.mk C hC))
    (hx : KasparovCycle.IsKasparovProduct x.toKasparovCycle y.toKasparovCycle z.toKasparovCycle) :
    descent μ A C (cls z) = (descent μ B C (cls y)).comp (descent μ A B (cls x)) := by
  rw [descent_eq_alg μ A C hA hC, descent_eq_alg μ B C hB hC, descent_eq_alg μ A B hA hB,
    ← comp_eq_of_isKasparovProduct x y z hx]
  exact liftKAlg_comp μ 0 A B C hA hB hC _ _

theorem isDescent : IsDescent μ (descent.{u,v} (𝕜 := 𝕜) μ) := by
  constructor
  · intro A B ha hb hA hB φ hφ he hc x hx
    exact descent_hom μ A B hA hB ⟨φ,he⟩ x hx _ _ fun _ => rfl
  · intro A B C ha hb hc hA hB hC x y z hx
    exact descent_product μ A B C hA hB hC x y z hx

end Bost.Criterion.Haar
