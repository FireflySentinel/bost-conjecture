module

public import Bost.Criterion.Simplicial.Theory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Filter
open scoped Classical ZeroAtInfty DirectSum

namespace Bost.Simplicial

open KK Analytic Statement LocallyCompact MeyerNest

universe u v

variable {G : Type v} [Group G] {V : Type} [MulAction G V] (E : Ambient G V)
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V]
  {S : Type u} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MulAction G S] [ContinuousSMul G S] [ProperSMul G S]

omit [ProperSMul G S] [T2Space S] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] in
theorem post_comm {J A : InverseSystem (Total (G := G) E (S := S)) (Stabilized.{u,v} (G := G))}
    (a : InverseSystem.Hom J A) {M M' : Stabilized.{u,v} (G := G)} (f : M ⟶ M')
    (x : A.Colim M) : a.colim M' (A.post f x) = J.post f (a.colim M x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X y =>
    rw [InverseSystem.post_of,InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,
      InverseSystem.post_of,Category.assoc]

variable {B B' : Obj.{u} ℂ G} (α : B ⟶ B') (hex : PairExcision.{u,v} G)

def coefficientMap (j : ℤ) : coefficient B j ⟶ coefficient B' j := (stab.map α)⟦j⟧'

theorem coefficientShift_natural (j : ℤ) :
    coefficientMap α (j+1) ≫ (coefficientShift B' j).hom =
      (coefficientShift B j).hom ≫ (coefficientMap α j)⟦(1 : ℤ)⟧' :=
  (shiftFunctorAdd' (Stabilized.{u,v} (G := G)) j 1 (j+1) rfl).hom.naturality (stab.map α)

omit [ProperSMul G S] [TopologicalSpace V] [DiscreteTopology V] [Countable V] [ContinuousSMul G V]
  [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [ContinuousSMul G S] in
theorem boundary_post {J A Q : InverseSystem (Total (G := G) E (S := S))
    (Stabilized.{u,v} (G := G))} (T : TriangleSystem J A Q)
    {M M' : Stabilized.{u,v} (G := G)} (f : M ⟶ M') (x : J.Colim M) :
    T.boundary M' (J.post f x) = Q.post (f⟦(1 : ℤ)⟧') (T.boundary M x) := by
  induction x using AddCommGroup.DirectLimit.induction_on with
  | ih X y =>
    have h (N : Stabilized.{u,v} (G := G)) (z : J.obj X ⟶ N) :
        T.boundary N (AddCommGroup.DirectLimit.of (fun l => (J.obj l ⟶ N)) (J.precompose N) X z) =
          AddCommGroup.DirectLimit.of (fun l => (Q.obj l ⟶ N⟦(1 : ℤ)⟧))
            (Q.precompose (N⟦(1 : ℤ)⟧)) X (T.third X ≫ z⟦(1 : ℤ)⟧') :=
      AddCommGroup.DirectLimit.map_apply_of _ _ _
    rw [InverseSystem.post_of,h,h,InverseSystem.post_of,Functor.map_comp,Category.assoc]

theorem boundaryMap_natural (W : Stratum G V) (j : ℤ)
    (x : (system E (S := S) W.top).Colim (coefficient B j)) :
    boundaryMap E B' hex W j ((system E W.top).post (coefficientMap α j) x) =
      (system E W.small).post (coefficientMap α (j+1)) (boundaryMap E B hex W j x) := by
  let Q := system E (S := S) W.small
  let T := skeletonTriangles E (S := S) W hex
  refine (Q.postIso (coefficientShift B' j)).injective ?_
  have h₁ : Q.postIso (coefficientShift B' j) (boundaryMap E B' hex W j
      ((system E W.top).post (coefficientMap α j) x)) =
      T.boundary (coefficient B' j) ((system E W.top).post (coefficientMap α j) x) :=
    AddEquiv.apply_symm_apply _ _
  have h₂ : Q.post (coefficientShift B j).hom (boundaryMap E B hex W j x) =
      T.boundary (coefficient B j) x :=
    (Q.postIso (coefficientShift B j)).apply_symm_apply _
  rw [h₁,boundary_post]
  change Q.post _ _ = Q.post (coefficientShift B' j).hom (Q.post (coefficientMap α (j+1)) _)
  rw [InverseSystem.post_post,coefficientShift_natural,← InverseSystem.post_post,h₂]

def theoryMap : SkeletalTransformation (theory E (S := S) B hex) (theory E (S := S) B' hex) where
  total K j := (system E (faceType K)).post (coefficientMap α j)
  cells P j := (system E (coreType P)).post (coefficientMap α j)
  incl_comm K n j x := (post_comm E (restriction E (Stratum.ofComplex K n).small_sub
    (quotient_closed E (Stratum.ofComplex K n))) (coefficientMap α j) x).symm
  res_comm K n j x := (post_comm E (extension E (Stratum.ofComplex K n).top_sub
    (cells_open E (Stratum.ofComplex K n))) (coefficientMap α j) x).symm
  bd_comm K n j x := (boundaryMap_natural E α hex (Stratum.ofComplex K n) j x).symm
  split_comm n P Q cP cQ hd hP hQ j x := by
    refine Prod.ext ?_ ?_
    · exact post_comm E _ (coefficientMap α j) x
    · exact post_comm E _ (coefficientMap α j) x

end Bost.Simplicial
