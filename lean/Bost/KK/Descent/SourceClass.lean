module

public import Bost.KK.Descent.Source
public import Bost.KK.Uniqueness
public import Bost.KK.Category

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace

namespace Bost.KK

open Analytic Statement

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]

def selfHomCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) : X.Cycle Y :=
  continuousSelfHomomorphismCycle Y.alg.action f.toHom f.norm_le f.equivariant
    (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1)

def Essential {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) : Prop :=
  Dense (Submodule.span 𝕜
    (Set.range fun p : X.alg.carrier × c.E.hilbert.V => c.representation p.1 p.2) :
      Set c.E.hilbert.V)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

theorem ofHom_eq_cls_selfHomCycle {X Y : Obj.{u} 𝕜 G} (f : EquivHom X Y) :
    ofHom f = cls (selfHomCycle f) :=
  ofHom_eq_of_isHomomorphismCycle f _
    (selfHomomorphismCycle_isHomomorphismCycle Y.alg.action f.toHom f.norm_le f.equivariant
      (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1))

theorem exists_essential {Y Z : Obj.{u} 𝕜 G} (d : Y.Cycle Z) (hd : star d.operator = d.operator) :
    ∃ z : Y.Cycle Z, cls z = cls d ∧ star z.operator = z.operator ∧ Essential z := by
  have : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
  have : Fact (IsCStar 𝕜 Z.alg.carrier) := ⟨Z.admissible.2.1⟩
  have hB := RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1
  obtain ⟨z, hz⟩ := Uniqueness.exists_isKasparovProduct_cycle (selfHomCycle (EquivHom.id Y)) d
    (star_zero _) hd
  refine ⟨z, ?_, hz.2.2.1, ?_⟩
  · rw [← comp_eq_of_isKasparovProduct _ _ _ hz, ← ofHom_eq_cls_selfHomCycle, ofHom_id, Category.id_comp]
  · obtain ⟨-, -, -, T, -, hdense, hrep, -⟩ := hz
    let S := (Submodule.span 𝕜
      (Set.range fun p : Y.alg.carrier × z.E.hilbert.V => z.representation p.1 p.2)).topologicalClosure
    have hT : ∀ (e : Y.alg.carrier) (η : d.E.hilbert.V), T e η ∈ S := by
      intro e η
      let L : Y.alg.carrier →L[𝕜] z.E.hilbert.V := T.flip η
      have hgen : Submodule.span 𝕜 (Set.range fun p : Y.alg.carrier × Y.alg.carrier => p.1 * star p.2) ≤
          S.comap L.toLinearMap := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        change Y.alg.carrier at x y
        change T (x * star y) η ∈ S
        have h := hrep x (star y : Y.alg.carrier) η
        change z.representation x (T (star y : Y.alg.carrier) η) = T (x * star y) η at h
        rw [← h]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, T (star y : Y.alg.carrier) η), rfl⟩)
      have hc : IsClosed ((S.comap L.toLinearMap : Submodule 𝕜 Y.alg.carrier) : Set Y.alg.carrier) :=
        (Submodule.isClosed_topologicalClosure _).preimage L.continuous
      exact closure_minimal (SetLike.coe_subset_coe.mpr hgen) hc (hB e)
    have hle : Submodule.span 𝕜 (Set.range fun p : Y.alg.carrier × d.E.hilbert.V => T p.1 p.2) ≤ S :=
      Submodule.span_le.mpr (by rintro _ ⟨⟨e, η⟩, rfl⟩; exact hT e η)
    have hS : Dense (S : Set z.E.hilbert.V) := hdense.mono (SetLike.coe_subset_coe.mpr hle)
    rw [Submodule.topologicalClosure_coe] at hS
    exact dense_closure.mp hS

theorem ofHom_comp_cls_pullback {X Y Z : Obj.{u} 𝕜 G} (f : EquivHom X Y) (c : Y.Cycle Z)
    (hc : star c.operator = c.operator) (hess : Essential c) :
    ofHom f ≫ cls c = cls (c.homPullback f.toHom f.norm_le f.equivariant) := by
  rw [ofHom_eq_cls_selfHomCycle]
  exact comp_eq_of_isKasparovProduct _ _ _
    (KasparovCycle.isKasparovProduct_selfHomomorphismCycle_pullback Y.alg.action f.toHom f.norm_le
      f.equivariant (RealCStar.mem_closure_span_mul_star_rclike Y.admissible.2.1) c.toKasparovCycle
      hc hess)

end Bost.KK
