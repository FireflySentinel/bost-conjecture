module

public import Bost.Criterion.Haar.Stages
public import Bost.Criterion.Haar.PushClass
public import Bost.LocallyCompact.KasparovRestrictPush
public import Bost.LocallyCompact.KasparovEventualEquality

@[expose] public noncomputable section
open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped Classical

namespace Bost.Criterion.Haar

open KK Statement Analytic LocallyCompact LocallyCompact.HaarCrossedProduct

universe u v w

open TopologicalSpace Topology Filter Set
open scoped ZeroAtInfty


variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] {A : GAlgebra.{u} 𝕜 G}
  [A.action.StronglyContinuous] [A.action.PreservesStar] [Fact (IsCStar 𝕜 A.carrier)]

namespace Stages


variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
   {X Y Z : Obj.{u} 𝕜 G}

structure Arrow (Y : Obj.{u} 𝕜 G) (A : GAlgebra.{u} 𝕜 G) where
  hom : Y.alg.carrier →⋆ₙₐ[𝕜] A.carrier
  eqv : ∀ g b, hom (Y.alg.action g b) = A.action g (hom b)

namespace Arrow

variable (f : Arrow Y A) (g : Arrow Z A) (D : SeparableCoefficientStage A.action)

omit [SecondCountableTopology G] [A.action.StronglyContinuous] [A.action.PreservesStar]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem norm_le (b : Y.alg.carrier) : ‖f.hom b‖ ≤ ‖b‖ :=
  RealCStar.norm_map_le Fact.out f.hom b

omit [SecondCountableTopology G] [A.action.StronglyContinuous] [A.action.PreservesStar]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem continuous : Continuous f.hom :=
  AddMonoidHomClass.continuous_of_bound f.hom 1 fun b => by rw [one_mul]; exact f.norm_le b

omit [SecondCountableTopology G] [A.action.StronglyContinuous] [A.action.PreservesStar]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem separable : IsSeparable (range f.hom) := isSeparable_range f.continuous

def factor (h : range f.hom ⊆ (D.algebra : Set A.carrier)) : EquivHom Y (obj D) where
  toHom := SeparablePush.liftHom f.hom h
  equivariant g b := Subtype.ext (f.eqv g b)

omit [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem factor_incl (h : range f.hom ⊆ (D.algebra : Set A.carrier)) (x : Y.alg.carrier) :
    incl D ((f.factor D h).toHom x) = f.hom x := rfl

end Arrow

def inclusion (D : SeparableCoefficientStage A.action) : Arrow (obj D) A :=
  ⟨incl D,incl_act D⟩

def step {D E : SeparableCoefficientStage A.action} (h : D ≤ E) : EquivHom (obj D) (obj E) :=
  (inclusion D).factor E (by rintro _ ⟨x,rfl⟩; exact h x.property)

omit [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem step_comp {D E F : SeparableCoefficientStage A.action} (h : D ≤ E) (k : E ≤ F) :
    (step h).comp (step k) = step (h.trans k) := EquivHom.ext fun _ => rfl

omit [SecondCountableTopology G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
theorem step_self (D : SeparableCoefficientStage A.action) :
    step (le_refl D) = EquivHom.id (obj D) := EquivHom.ext fun _ => rfl

namespace Arrow

variable {x : X.Cycle Y} {z : X.Cycle Z} {a b : GAlgebra.Cycle.{u,v,u} X.alg A}
  {f : Arrow Y A} {g : Arrow Z A}

def Push (x : X.Cycle Y) (f : Arrow Y A) (a : GAlgebra.Cycle.{u,v,u} X.alg A) :=
  KasparovCycle.PushWitness x.toKasparovCycle f.hom a.toKasparovCycle

theorem Push.eventual (w : Push x f a) :
    ∃ S : Set A.carrier, IsSeparable S ∧ range f.hom ⊆ S ∧ a.generators.values ⊆ S ∧
      ∀ (D : SeparableCoefficientStage A.action) (_ : S ⊆ (D.algebra : Set A.carrier))
        (hf : range f.hom ⊆ (D.algebra : Set A.carrier)) (r : a.generators.Restriction D.algebra),
        cls x ≫ ofHom (f.factor D hf) =
          cls (X := X) (Y := obj D) (r.cycle (δ := restrictCoefficients A.action D.invariant) (fun _ _ => rfl)) := by
  obtain ⟨S,hS,hs,h⟩ := SeparablePush.exists_span_eq (c := a) (y := x) w Y.admissible.2.1
    f.continuous a.generators.countable a.generators.dense
  refine ⟨S ∪ a.generators.values,hS.union a.generators.countable_values.isSeparable,
    hs.trans subset_union_left,subset_union_right,?_⟩
  intro D hD hf r
  apply push_cls
  exact SeparablePush.witness (c := a) (y := x) (δ := restrictCoefficients A.action D.invariant) w
    (fun _ _ => rfl) r.data r.countable (r.span_eq.trans (h D.algebra (subset_union_left.trans hD))) hf

theorem eventual_eq (w : Push x f a) (w' : Push z g b)
    (h : (Quotient.mk _ a : GAlgebra.KK.{u,v,u} X.alg A) = Quotient.mk _ b) :
    ∃ S : Set A.carrier, IsSeparable S ∧ range f.hom ⊆ S ∧ range g.hom ⊆ S ∧
      ∀ (D : SeparableCoefficientStage A.action) (_ : S ⊆ (D.algebra : Set A.carrier))
        (hf : range f.hom ⊆ (D.algebra : Set A.carrier)) (hg : range g.hom ⊆ (D.algebra : Set A.carrier)),
        cls x ≫ ofHom (f.factor D hf) = cls z ≫ ofHom (g.factor D hg) := by
  obtain ⟨S,hS,hf,ha,hx⟩ := w.eventual
  obtain ⟨T,hT,hg,hb,hz⟩ := w'.eventual
  obtain ⟨U,hU,hu⟩ := ContinuousKasparovCycle.agree_of_eq h
  refine ⟨(S ∪ T) ∪ U,(hS.union hT).union hU,hf.trans (subset_union_left.trans subset_union_left),
    hg.trans (subset_union_right.trans subset_union_left),?_⟩
  intro D hD h₁ h₂
  have hs := subset_union_left.trans (subset_union_left.trans hD)
  have ht := subset_union_right.trans (subset_union_left.trans hD)
  obtain ⟨r⟩ := a.generators.exists_restriction D.algebra D.closed D.invariant (ha.trans hs)
  obtain ⟨s⟩ := b.generators.exists_restriction D.algebra D.closed D.invariant (hb.trans ht)
  rw [hx D hs h₁ r,hz D ht h₂ s]
  exact hu D.algebra (subset_union_right.trans hD) D.closed
    (restrictCoefficients A.action D.invariant) (fun _ _ => rfl) r s

end Arrow

end Stages

end Bost.Criterion.Haar
