module

public import Bost.Criterion.Simplicial.Skeleton
public import Bost.Criterion.Simplicial.SplitCells

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

section Theory

variable (B : Obj.{u} ℂ G) (hex : PairExcision.{u,v} G)

def coefficientShift (j : ℤ) :
    coefficient B (j+1) ≅ (coefficient B j)⟦(1 : ℤ)⟧ :=
  (shiftFunctorAdd' (Stabilized.{u,v} (G := G)) j 1 (j+1) rfl).app (stab.obj B)

def boundaryMap (W : Stratum G V) (j : ℤ) :
    (system E (S := S) W.top).Colim (coefficient B j) →+
      (system E (S := S) W.small).Colim (coefficient B (j+1)) :=
  ((system E (S := S) W.small).postIso (coefficientShift B j)).symm.toAddMonoidHom.comp
    ((skeletonTriangles E W hex).boundary (coefficient B j))

omit [ProperSMul G S] in
theorem empty_zero (Φ : CellType G V) (j : ℤ) (h : Φ.set = ∅) :
    Subsingleton ((system E (S := S) Φ).Colim (coefficient B j)) := by
  have z (X : Total E (S := S)) (a : (system E (S := S) Φ).obj X ⟶ coefficient B j) : a = 0 := by
    have e : IsEmpty (piece E X Φ) := ⟨fun y => by
      have k : support E y.val.val.2 ∈ Φ.set := y.prop
      rw [h] at k
      exact k⟩
    have k : 𝟙 (obj E X Φ) = 0 := by
      have l : EquivHom.id (obj E X Φ) = EquivHom.zero _ _ :=
        EquivHom.ext fun _ => value_injective (ZeroAtInftyContinuousMap.ext fun y => e.elim y)
      rw [← ofHom_id,l,ofHom_zero]
    have m : 𝟙 ((system E (S := S) Φ).obj X) = 0 := by
      change 𝟙 (stab.obj (obj E X Φ)) = 0
      exact (stab.map_id _).symm.trans ((congrArg stab.map k).trans (stab.map_zero _ _))
    rw [← Category.id_comp a,m,zero_comp]
  have w (x : (system E (S := S) Φ).Colim (coefficient B j)) : x = 0 := by
    induction x using AddCommGroup.DirectLimit.induction_on with
    | ih X a => rw [z X a,map_zero]
  exact ⟨fun a b => (w a).trans (w b).symm⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [MulAction G S] [ContinuousSMul G S] [ProperSMul G S] [TopologicalSpace S] in
theorem coreType_empty : (coreType (G := G) (∅ : Set (Finset V))).set = ∅ :=
  eq_empty_of_forall_notMem fun _ hs => hs.1 (1 : G)

omit [TopologicalSpace V] [DiscreteTopology V] [Countable V] [ContinuousSMul G V] [T2Space S]
  [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] [ProperSMul G S] in
theorem second_post {J A : InverseSystem (Total (G := G) E (S := S)) (Stabilized.{u,v} (G := G))}
    (a : InverseSystem.Hom J A) {M M' : Stabilized.{u,v} (G := G)} (f : M ⟶ M')
    (x : A.Colim M) : a.colim M' (A.post f x) = J.post f (a.colim M x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X y =>
    rw [InverseSystem.post_of,InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,
      InverseSystem.post_of,Category.assoc]

theorem boundary_exact (W : Stratum G V) (j : ℤ) :
    Function.Exact (boundaryMap E (S := S) B hex W j)
      ((restriction E W.small_sub (quotient_closed E W)).colim (coefficient B (j+1))) := by
  intro y
  let Q := system E (S := S) W.small
  let A := system E (S := S) W.big
  let T := skeletonTriangles E (S := S) W hex
  have h := T.exact_boundary_second (coefficient B j) (Q.postIso (coefficientShift B j) y)
  have k : T.second.colim ((coefficient B j)⟦(1 : ℤ)⟧) (Q.postIso (coefficientShift B j) y) =
      A.postIso (coefficientShift B j) (T.second.colim (coefficient B (j+1)) y) :=
    second_post E T.second _ y
  rw [k,AddEquiv.map_eq_zero_iff] at h
  refine h.trans ⟨fun ⟨x,hx⟩ => ⟨x,?_⟩,fun ⟨x,hx⟩ => ⟨x,?_⟩⟩
  · change (Q.postIso (coefficientShift B j)).symm (T.boundary (coefficient B j) x) = y
    rw [hx,AddEquiv.symm_apply_apply]
  · change (Q.postIso (coefficientShift B j)).symm (T.boundary (coefficient B j) x) = y at hx
    rw [← hx,AddEquiv.apply_symm_apply]

theorem restriction_exact (W : Stratum G V) (j : ℤ) :
    Function.Exact ((extension E W.top_sub (cells_open E W)).colim (coefficient B j))
      (boundaryMap E (S := S) B hex W j) := by
  intro y
  have h := (skeletonTriangles E (S := S) W hex).exact_first_boundary (coefficient B j) y
  have k : boundaryMap E (S := S) B hex W j y = 0 ↔
      (skeletonTriangles E (S := S) W hex).boundary (coefficient B j) y = 0 :=
    ((system E (S := S) W.small).postIso (coefficientShift B j)).symm.map_eq_zero_iff
  exact k.trans h

def theory : SkeletalTheory.{v} G V where
  total K j := totalGroup E (S := S) B K j
  cells P j := cellGroup E (S := S) B P j
  totalGroup _ _ := inferInstance
  cellsGroup _ _ := inferInstance
  incl K n j := (restriction E (Stratum.ofComplex K n).small_sub
    (quotient_closed E (Stratum.ofComplex K n))).colim (coefficient B j)
  res K n j := (extension E (Stratum.ofComplex K n).top_sub
    (cells_open E (Stratum.ofComplex K n))).colim (coefficient B j)
  bd K n j := boundaryMap E B hex (Stratum.ofComplex K n) j
  exact_incl K n j := boundary_exact E B hex (Stratum.ofComplex K n) j
  exact_res K n j :=
    (skeletonTriangles E (S := S) (Stratum.ofComplex K n) hex).exact_second_first (coefficient B j)
  exact_bd K n j := restriction_exact E B hex (Stratum.ofComplex K n) j
  total_empty K j h := empty_zero E B (faceType K) j h
  cells_empty j := empty_zero E B (coreType ∅) j coreType_empty
  split n P Q cP cQ hd hP hQ j := splitCells E B n P Q cP cQ hd hP hQ j

end Theory

end Bost.Simplicial
