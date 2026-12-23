module

public import Bost.LocallyCompact.KasparovStage
public import Bost.KK.RealCStar.ClosedSubalgebra
public import Bost.LocallyCompact.SeparableHilbertStage
public import Bost.Analytic.CompactApproximationVectors

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace Topology
open scoped Matrix CStarAlgebra

namespace Bost.Analytic.ContinuousKasparovCycle

variable {𝕜 : Type} {G A B : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [NonUnitalNormedRing B] [NormedSpace 𝕜 B] [StarRing B] [CStarRing B] [StarModule 𝕜 B]
  [NonUnitalNormedRing A] [NormedSpace 𝕜 A] [StarRing A] [CStarRing A]
  {α : IsometricAction 𝕜 G A} {β : IsometricAction 𝕜 G B} (c : ContinuousKasparovCycle α β)

local notation "M" => c.E.hilbert

private def algebraDefect (a : A) : Fin 3 → c.E.hilbert.V →L[𝕜] c.E.hilbert.V :=
  ![c.operator.val * c.representation a - c.representation a * c.operator.val,
    (c.operator.val * c.operator.val - 1) * c.representation a,
    (c.operator.val - (star c.operator).val) * c.representation a]

private def groupDefect (g : G) (a : A) : c.E.hilbert.V →L[𝕜] c.E.hilbert.V :=
  (c.E.translateMap g c.operator.val - c.operator.val) * c.representation a

omit [CStarRing A] in
private theorem algebraDefect_compact (a : A) (i : Fin 3) :
    c.algebraDefect a i ∈ c.E.hilbert.compactOperators := by
  fin_cases i
  · exact c.compact_commutator a
  · exact c.compact_square a
  · exact c.compact_adjoint a

omit [CStarRing A] in
private theorem continuous_representation : Continuous c.representation := by
  let f : A →ₗ[𝕜] (c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :=
    { toFun := c.representation
      map_add' := map_add c.representation
      map_smul' := map_smul c.representation }
  have h (a : A) : ‖f a‖ ≤ 1 * ‖a‖ := by
    rw [one_mul]
    exact c.representation_bound a
  exact (f.mkContinuous 1 h).continuous

omit [CStarRing A] in
private theorem continuous_algebraDefect (i : Fin 3) :
    Continuous (fun a => c.algebraDefect a i) := by
  fin_cases i
  · exact (continuous_const.mul c.continuous_representation).sub
      (c.continuous_representation.mul continuous_const)
  · exact continuous_const.mul c.continuous_representation
  · exact continuous_const.mul c.continuous_representation

omit [CStarRing A] in
private theorem continuous_groupDefect (g : G) : Continuous (c.groupDefect g) :=
  continuous_const.mul c.continuous_representation

variable [SeparableSpace 𝕜] [SeparableSpace A] [SecondCountableTopology G]
  [CompleteSpace B] [IsScalarTower 𝕜 B B] [SMulCommClass 𝕜 B B] [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B]
  [IsScalarTower ℝ B B] [SMulCommClass ℝ B B] [StarModule ℝ B]
  [Fact (Bost.Statement.IsCStar 𝕜 B)]

omit [CStarRing A] in
omit [SeparableSpace 𝕜] in
theorem exists_generating_set :
    ∃ (v : ℕ → (M).V) (W : Set (M).V), W.Countable ∧ range v ⊆ W ∧
      Dense (Submodule.span 𝕜 {z : (M).V | ∃ n b, (M).right b (v n) = z} : Set (M).V) ∧
      ∀ D : NonUnitalStarSubalgebra 𝕜 B, IsClosed (D : Set B) →
        (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) →
        (∀ x ∈ W, ∀ y ∈ W, (M).inner x y ∈ D) →
        ∃ d : c.toKasparovCycle.RestrictionData D,
          d.V = (M).closedVectorSpan ((M).coefficientVectors D W) ∧ ∀ n, v n ∈ d.V := by
  let := c.continuous_module
  let := c.continuous_codomain
  obtain ⟨v,hv⟩ := c.countablyGenerated
  obtain ⟨A₀,hAc,hAd⟩ := exists_countable_dense A
  obtain ⟨G₀,hGc,hGd⟩ := exists_countable_dense G
  let : Countable A₀ := hAc.to_subtype
  let : Countable G₀ := hGc.to_subtype
  let C : (A₀ × Fin 3) ⊕ (G₀ × A₀) → (c.E.hilbert.V →L[𝕜] c.E.hilbert.V) :=
    Sum.elim (fun p => c.algebraDefect p.1.val p.2) (fun p => c.groupDefect p.1.val p.2.val)
  have hC (j) : C j ∈ c.E.hilbert.compactOperators := by
    rcases j with p | p
    · exact c.algebraDefect_compact p.1.val p.2
    · exact c.compact_equivariance p.1.val p.2.val
  obtain ⟨U,hUc,hU⟩ := c.E.hilbert.exists_countable_compact_vectors C hC
  let T : (G₀ ⊕ A₀) ⊕ Fin 3 → (c.E.hilbert.V → c.E.hilbert.V) :=
    Sum.elim (Sum.elim (fun g => c.E.act g.val) (fun a => c.representation a.val))
      (fun i => ![c.grading.val,c.operator.val,(star c.operator).val] i)
  obtain ⟨W,hW,hWU,hWT⟩ := exists_countable_invariant_hull T
    (hUc.union (countable_range v) : (U ∪ range v).Countable)
  refine ⟨v,W,hW,subset_union_right.trans hWU,hv,?_⟩
  intro D hDc hDb hin
  let V := c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W)
  have hV : IsClosed (V : Set c.E.hilbert.V) := Submodule.isClosed_topologicalClosure _
  have hWV : W ⊆ V := ((M).subset_coefficientVectors D W).trans ((M).subset_closedVectorSpan _)
  have hRight := (M).right_closedCoefficientSpan D W
  have hInner (x y : V) : (M).inner x.val y.val ∈ D :=
    (M).inner_closedCoefficientSpan D W hDc hin x.property y.property
  have hPos (x : V) : ∃ b : D, c.E.hilbert.inner x.val x.val = star b.val * b.val :=
    by
      obtain ⟨t,ht⟩ := Bost.KK.RealCStar.closed_isPos D hDc Fact.out
        ⟨(M).inner x.val x.val,hInner x x⟩ ((M).inner_positive x.val)
      exact ⟨t,congrArg Subtype.val ht⟩
  have hrep₀ (a : A₀) : MapsTo (c.representation a.val) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.mapsTo_closedCoefficientSpan D W (c.representation a.val) id (hWT (.inl (.inr a)))
      (fun b x => (c.representation_star a.val).rightLinear x b.val)
  have hact₀ (g : G₀) : MapsTo (c.E.act g.val) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.mapsTo_closedCoefficientSpan D W (c.E.act g.val).toLinearIsometry.toContinuousLinearMap
      (fun b => ⟨β g.val b.val,hDb g.val b.property⟩) (hWT (.inl (.inl g)))
      (fun b x => c.E.act_right g.val x b.val)
  have hrep : ∀ a, MapsTo (c.representation a) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.preserves_of_dense_family V hAd hV (fun a x => c.representation a x)
      (fun x => (ContinuousLinearMap.apply 𝕜 _ x).continuous.comp c.continuous_representation)
      (fun a ha => hrep₀ ⟨a,ha⟩)
  have hact : ∀ g, MapsTo (c.E.act g) (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.preserves_of_dense_family V hGd hV (fun g x => c.E.act g x)
      (fun x => EquivariantHilbertModule.StronglyContinuous.continuous_orbit (E := c.E) x)
      (fun g hg => hact₀ ⟨g,hg⟩)
  have hg : MapsTo c.grading.val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.mapsTo_closedCoefficientSpan D W c.grading.val id (hWT (.inr 0))
      (fun b x => (c.E.hilbert.isAdjoint_star c.grading).rightLinear x b.val)
  have ho : MapsTo c.operator.val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.mapsTo_closedCoefficientSpan D W c.operator.val id (hWT (.inr 1))
      (fun b x => (c.E.hilbert.isAdjoint_star c.operator).rightLinear x b.val)
  have hos : MapsTo (star c.operator).val (V : Set c.E.hilbert.V) (V : Set c.E.hilbert.V) :=
    c.E.hilbert.mapsTo_closedCoefficientSpan D W (star c.operator).val id (hWT (.inr 2))
      (fun b x => (c.E.hilbert.isAdjoint_star (star c.operator)).rightLinear x b.val)
  let L := c.toKasparovCycle.restrictedRankClosure V
  have hL : IsClosed (L : Set (c.E.hilbert.V →L[𝕜] c.E.hilbert.V)) := Submodule.isClosed_topologicalClosure _
  have hUcV : U ⊆ V := fun x hx => hWV (hWU (Or.inl hx))
  have hAlgebra (i : Fin 3) (a : A) : c.algebraDefect a i ∈ L :=
    closure_minimal (fun b hb => hU V hUcV (.inl (⟨b,hb⟩,i)))
      (hL.preimage (c.continuous_algebraDefect i)) (hAd a)
  have hGroup₀ (a : A₀) (g : G) : c.groupDefect g a.val ∈ L :=
    closure_minimal (fun k hk => hU V hUcV (.inr (⟨k,hk⟩,a)))
      (hL.preimage (c.continuous_equivariance_defect a.val)) (hGd g)
  have hGroup (g : G) (a : A) : c.groupDefect g a ∈ L :=
    closure_minimal (fun b hb => hGroup₀ ⟨b,hb⟩ g)
      (hL.preimage (c.continuous_groupDefect g)) (hAd a)
  let d : c.toKasparovCycle.RestrictionData D :=
    ⟨V,hV,(fun b x => hRight b x.property),hInner,hPos,hact,hrep,hg,ho,hos,
      fun a => hAlgebra 0 a,fun a => hAlgebra 1 a,fun a => hAlgebra 2 a,hGroup⟩
  exact ⟨d,rfl,fun n => hWV (hWU (Or.inr (mem_range_self n)))⟩

omit [CStarRing A] in
omit [SeparableSpace 𝕜] in
theorem exists_restrictionData_of_coefficient_choice
    {Q : Set (M).V → NonUnitalStarSubalgebra 𝕜 B → Prop}
    (select : ∀ (v : ℕ → (M).V) (W : Set (M).V), W.Countable → range v ⊆ W →
      Dense (Submodule.span 𝕜 {z : (M).V | ∃ n b, (M).right b (v n) = z} : Set (M).V) →
      ∃ D : NonUnitalStarSubalgebra 𝕜 B, IsClosed (D : Set B) ∧
        (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) ∧
        (∀ x ∈ W, ∀ y ∈ W, (M).inner x y ∈ D) ∧ Q W D) :
    ∃ (D : NonUnitalStarSubalgebra 𝕜 B) (d : c.toKasparovCycle.RestrictionData D),
      IsClosed (D : Set B) ∧ (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) ∧
      ∃ (W : Set c.E.hilbert.V), W.Countable ∧ Q W D ∧
      d.V = c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W) ∧
      ∃ v : ℕ → c.E.hilbert.V, (∀ n, v n ∈ d.V) ∧ Dense
        (Submodule.span 𝕜 {z : c.E.hilbert.V | ∃ n b, c.E.hilbert.right b (v n) = z} : Set c.E.hilbert.V) := by
  obtain ⟨v,W,hW,hv,hd,hr⟩ := c.exists_generating_set
  obtain ⟨D,hDc,hDb,hin,hQ⟩ := select v W hW hv hd
  obtain ⟨d,hV,hv'⟩ := hr D hDc hDb hin
  exact ⟨D,d,hDc,hDb,W,hW,hQ,hV,v,hv',hd⟩

omit [CStarRing A] in
theorem exists_separable_restrictionData :
    ∃ (D : NonUnitalStarSubalgebra 𝕜 B) (d : c.toKasparovCycle.RestrictionData D),
      IsClosed (D : Set B) ∧ IsSeparable (D : Set B) ∧
      (∀ g : G, MapsTo (β g) (D : Set B) (D : Set B)) ∧
      ∃ (W : Set c.E.hilbert.V), W.Countable ∧ d.V = c.E.hilbert.closedVectorSpan (c.E.hilbert.coefficientVectors D W) ∧
      ∃ v : ℕ → c.E.hilbert.V, (∀ n, v n ∈ d.V) ∧ Dense
        (Submodule.span 𝕜 {z : c.E.hilbert.V | ∃ n b, c.E.hilbert.right b (v n) = z} : Set c.E.hilbert.V) := by
  obtain ⟨D,d,hDc,hDb,W,hW,hDs,hV,v,hv,hDense⟩ := c.exists_restrictionData_of_coefficient_choice
    (Q := fun _ D => IsSeparable (D : Set B)) (fun _ W hW _ _ => by
      let S := (fun z : (M).V × (M).V => (M).inner z.1 z.2) '' (W ×ˢ W)
      have hS : S.Countable := (hW.prod hW).image _
      let := c.continuous_codomain
      obtain ⟨D,hSD,hDc,hDs,hDb⟩ := Bost.LocallyCompact.exists_separable_invariant_coefficients β hS.isSeparable
      exact ⟨D,hDc,hDb,fun x hx y hy => hSD ⟨(x,y),⟨hx,hy⟩,rfl⟩,hDs⟩)
  exact ⟨D,d,hDc,hDs,hDb,W,hW,hV,v,hv,hDense⟩

end Bost.Analytic.ContinuousKasparovCycle
