module

public import Bost.Criterion.Simplicial.Pieces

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

section Split

variable {P Q : Set (Finset V)} (hP : InvariantCells G P) (hQ : InvariantCells G Q) (n : ℕ)
  (cP : ∀ s ∈ P, s.card = n + 1) (cQ : ∀ s ∈ Q, s.card = n + 1)

include hP hQ cP cQ in
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem core_union : (coreType (G := G) (P ∪ Q)).set = P ∪ Q :=
  coreType_set (fun g s h => h.imp (hP g s) (hQ g s)) n fun s h => h.elim (cP s) (cQ s)

include hP hQ cP cQ in
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem core_left : (coreType (G := G) P).set ⊆ (coreType (G := G) (P ∪ Q)).set := by
  rw [coreType_set hP n cP,core_union hP hQ n cP cQ]
  exact subset_union_left

include hP hQ cP cQ in
omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] in
theorem core_right : (coreType (G := G) Q).set ⊆ (coreType (G := G) (P ∪ Q)).set := by
  rw [coreType_set hQ n cQ,core_union hP hQ n cP cQ]
  exact subset_union_right

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem open_part {Φ Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set) (cΦ : ∀ s ∈ Φ.set, s.card = n + 1)
    (cΨ : ∀ s ∈ Ψ.set, s.card = n + 1) (X : Total E (S := S)) :
    IsOpenEmbedding (cellMap E X h) := by
  refine ⟨cellMap_embedding E X h,?_⟩
  have he : range (cellMap E X h) =
      ⋃ u ∈ Φ.set, ⋂ v ∈ u, {z : piece E X Ψ | 0 < z.val.val.2.val v} := by
    rw [cellMap_range]
    ext z
    constructor
    · intro hz
      exact mem_biUnion hz (mem_iInter₂.mpr fun v hv =>
        lt_of_le_of_ne (z.val.val.2.prop.1 v) (Ne.symm ((mem_support E _ v).mp hv)))
    · intro hz
      obtain ⟨u,hu,hz⟩ := mem_iUnion₂.mp hz
      have k : u ⊆ support E z.val.val.2 := fun v hv =>
        (mem_support E _ v).mpr (ne_of_gt (mem_iInter₂.mp hz v hv))
      have e := Finset.eq_of_subset_of_card_le k
        ((cΨ _ z.prop).trans (cΦ u hu).symm).le
      change support E z.val.val.2 ∈ Φ.set
      rw [← e]
      exact hu
  rw [he]
  refine isOpen_biUnion fun u _ => isOpen_biInter_finset fun v _ =>
    isOpen_lt continuous_const ?_
  exact (E.continuous_coordinate v).comp
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [TopologicalSpace V] [DiscreteTopology V] [Countable V]
  [ContinuousSMul G V] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S]
  [ContinuousSMul G S] [ProperSMul G S] in
theorem closed_part {Φ Φ' Ψ : CellType G V} (h : Φ.set ⊆ Ψ.set) (h' : Φ'.set ⊆ Ψ.set)
    (hd : Disjoint Φ.set Φ'.set) (hu : Ψ.set ⊆ Φ.set ∪ Φ'.set) (X : Total E (S := S))
    (ho : IsOpenEmbedding (cellMap E X h')) : IsClosedEmbedding (cellMap E X h) := by
  refine ⟨cellMap_embedding E X h,?_⟩
  have he : range (cellMap E X h) = (range (cellMap E X h'))ᶜ := by
    rw [cellMap_range,cellMap_range]
    ext z
    constructor
    · exact fun hz hz' => disjoint_left.mp hd hz hz'
    · exact fun hz => (hu z.prop).resolve_right hz
  rw [he]
  exact ho.isOpen_range.isClosed_compl

end Split

section Theory

variable (B : Obj.{u} ℂ G)

abbrev coefficient (j : ℤ) : Stabilized.{u,v} (G := G) := (stab.obj B)⟦j⟧

abbrev totalGroup (K : Complex G V) (j : ℤ) :=
  (system E (S := S) (faceType K)).Colim (coefficient B j)

abbrev cellGroup (P : Set (Finset V)) (j : ℤ) :=
  (system E (S := S) (coreType P)).Colim (coefficient B j)

def splitCells (n : ℕ) (P Q : Set (Finset V)) (cP : ∀ s ∈ P, s.card = n + 1)
    (cQ : ∀ s ∈ Q, s.card = n + 1) (hd : Disjoint P Q) (hP : InvariantCells G P)
    (hQ : InvariantCells G Q) (j : ℤ) :
    cellGroup E (S := S) B (P ∪ Q) j ≃+
      cellGroup E (S := S) B P j × cellGroup E (S := S) B Q j := by
  have hl := core_left (G := G) hP hQ n cP cQ
  have hr := core_right (G := G) hP hQ n cP cQ
  have sP := coreType_set (G := G) hP n cP
  have sQ := coreType_set (G := G) hQ n cQ
  have sU := core_union (G := G) hP hQ n cP cQ
  have kP : ∀ s ∈ (coreType (G := G) P).set, s.card = n + 1 := by rwa [sP]
  have kQ : ∀ s ∈ (coreType (G := G) Q).set, s.card = n + 1 := by rwa [sQ]
  have kU : ∀ s ∈ (coreType (G := G) (P ∪ Q)).set, s.card = n + 1 := by
    rw [sU]
    exact fun s h => h.elim (cP s) (cQ s)
  have oP (X : Total E (S := S)) := open_part E n hl kP kU X
  have oQ (X : Total E (S := S)) := open_part E n hr kQ kU X
  have dPQ : Disjoint (coreType (G := G) P).set (coreType (G := G) Q).set := by rwa [sP,sQ]
  have hu : (coreType (G := G) (P ∪ Q)).set ⊆
      (coreType (G := G) P).set ∪ (coreType (G := G) Q).set := by rw [sP,sQ,sU]
  have cPc (X : Total E (S := S)) := closed_part E hl hr dPQ hu X (oQ X)
  have cQc (X : Total E (S := S)) :=
    closed_part E hr hl dPQ.symm (hu.trans (union_comm _ _).subset) X (oP X)
  let xP := extension E hl oP
  let xQ := extension E hr oQ
  let rP := restriction E hl cPc
  let rQ := restriction E hr cQc
  let eP (X : Total E (S := S)) := openExtend (G := G) (cellMap E X hl) (fun _ _ => rfl) (oP X)
  let eQ (X : Total E (S := S)) := openExtend (G := G) (cellMap E X hr) (fun _ _ => rfl) (oQ X)
  let pP (X : Total E (S := S)) :=
    closedRestrict (G := G) (cellMap E X hl) (fun _ _ => rfl) (cPc X)
  let pQ (X : Total E (S := S)) :=
    closedRestrict (G := G) (cellMap E X hr) (fun _ _ => rfl) (cQc X)
  have idP (X) : (eP X).comp (pP X) = EquivHom.id _ :=
    EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
      openExtend_value (G := G) (cellMap E X hl) (fun _ _ => rfl) (oP X) a y)
  have idQ (X) : (eQ X).comp (pQ X) = EquivHom.id _ :=
    EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
      openExtend_value (G := G) (cellMap E X hr) (fun _ _ => rfl) (oQ X) a y)
  have out (X : Total E (S := S)) (y : piece E X (coreType P)) :
      cellMap E X hl y ∉ range (cellMap E X hr) := by
    rw [cellMap_range]
    exact fun h => disjoint_left.mp dPQ y.prop h
  have out' (X : Total E (S := S)) (y : piece E X (coreType Q)) :
      cellMap E X hr y ∉ range (cellMap E X hl) := by
    rw [cellMap_range]
    exact fun h => disjoint_left.mp dPQ h y.prop
  have zPQ (X) : (eQ X).comp (pP X) = EquivHom.zero _ _ :=
    EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
      openExtend_value_notMem (G := G) (cellMap E X hr) (fun _ _ => rfl) (oQ X) a _ (out X y))
  have zQP (X) : (eP X).comp (pQ X) = EquivHom.zero _ _ :=
    EquivHom.ext fun a => value_injective (ZeroAtInftyContinuousMap.ext fun y =>
      openExtend_value_notMem (G := G) (cellMap E X hl) (fun _ _ => rfl) (oP X) a _ (out' X y))
  have total (X : Total E (S := S)) :
      ofHom (pP X) ≫ ofHom (eP X) + ofHom (pQ X) ≫ ofHom (eQ X) = 𝟙 _ := by
    let θ : EquivHom (obj E X (coreType (P ∪ Q)))
        (Factorization.prodObj (obj E X (coreType P)) (obj E X (coreType Q))) :=
      ⟨NonUnitalStarAlgHom.prod (pP X).toHom (pQ X).toHom,
        fun g a => Prod.ext ((pP X).equivariant g a) ((pQ X).equivariant g a)⟩
    have hθ : Function.Bijective θ.toHom := by
      constructor
      · intro a b hab
        refine value_injective (ZeroAtInftyContinuousMap.ext fun z => ?_)
        rcases hu z.prop with h|h
        · exact congrArg (fun p => value (G := G) p.1 (⟨z.val,h⟩ : piece E X (coreType P))) hab
        · exact congrArg (fun p => value (G := G) p.2 (⟨z.val,h⟩ : piece E X (coreType Q))) hab
      · rintro ⟨a,b⟩
        refine ⟨(eP X).toHom a + (eQ X).toHom b,Prod.ext ?_ ?_⟩
        · change (pP X).toHom ((eP X).toHom a + (eQ X).toHom b) = a
          rw [map_add]
          refine (congrArg₂ (· + ·) (congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom)
            (idP X)) a) (congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (zPQ X)) b)).trans
            (add_zero a)
        · change (pQ X).toHom ((eP X).toHom a + (eQ X).toHom b) = b
          rw [map_add]
          refine (congrArg₂ (· + ·) (congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom)
            (zQP X)) a) (congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (idQ X)) b)).trans
            (zero_add b)
    let i := KKCone.isoOfBijective θ hθ
    have hp : ofHom (pP X) = i.hom ≫ ofHom (Factorization.prodFst _ _) := by
      change _ = ofHom θ ≫ _
      rw [← ofHom_comp]
      rfl
    have hq : ofHom (pQ X) = i.hom ≫ ofHom (Factorization.prodSnd _ _) := by
      change _ = ofHom θ ≫ _
      rw [← ofHom_comp]
      rfl
    have ha : ofHom (eP X) = ofHom (Factorization.prodInl _ _) ≫ i.inv := by
      rw [Iso.eq_comp_inv]
      change _ ≫ ofHom θ = _
      rw [← ofHom_comp]
      refine congrArg ofHom (EquivHom.ext fun a => Prod.ext ?_ ?_)
      · exact congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (idP X)) a
      · exact congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (zQP X)) a
    have hb : ofHom (eQ X) = ofHom (Factorization.prodInr _ _) ≫ i.inv := by
      rw [Iso.eq_comp_inv]
      change _ ≫ ofHom θ = _
      rw [← ofHom_comp]
      refine congrArg ofHom (EquivHom.ext fun a => Prod.ext ?_ ?_)
      · exact congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (zPQ X)) a
      · exact congrFun (congrArg (fun f : EquivHom _ _ => ⇑f.toHom) (idQ X)) a
    rw [hp,hq,ha,hb]
    simp only [Category.assoc]
    rw [← Preadditive.comp_add]
    simp only [← Category.assoc]
    rw [← Preadditive.add_comp,Factorization.prod_sum,Category.id_comp,i.hom_inv_id]
  have mid (X : Total E (S := S))
      (z : (system E (S := S) (coreType (P ∪ Q))).obj X ⟶ coefficient B j) :
      stab.map (ofHom (pP X)) ≫ stab.map (ofHom (eP X)) ≫ z +
        stab.map (ofHom (pQ X)) ≫ stab.map (ofHom (eQ X)) ≫ z = z := by
    erw [← Category.assoc,← Category.assoc,← Preadditive.add_comp,← Functor.map_comp,
      ← Functor.map_comp,← Functor.map_add,total X]
    exact (congrArg (· ≫ z) (stab.map_id _)).trans (Category.id_comp _)
  refine
    { toFun := fun z => (xP.colim (coefficient B j) z,xQ.colim (coefficient B j) z)
      invFun := fun z => rP.colim (coefficient B j) z.1 + rQ.colim (coefficient B j) z.2
      left_inv := fun z => ?_
      right_inv := fun z => ?_
      map_add' := fun a b => Prod.ext (map_add _ a b) (map_add _ a b) }
  · induction z using AddCommGroup.DirectLimit.induction_on with
    | ih X a =>
      change rP.colim _ (xP.colim _ _) + rQ.colim _ (xQ.colim _ _) = _
      rw [InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,
        InverseSystem.Hom.colim_of,← map_add]
      exact congrArg _ (mid X a)
  · have c {Φ Ψ : CellType G V} (a : InverseSystem.Hom (system E (S := S) Φ) (system E (S := S) Ψ))
        (b : InverseSystem.Hom (system E (S := S) Ψ) (system E (S := S) Φ))
        (f : ∀ X : Total E (S := S), a.app X ≫ b.app X = 𝟙 _)
        (x : (system E (S := S) Φ).Colim (coefficient B j)) :
        a.colim _ (b.colim _ x) = x := by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih X y =>
        rw [InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,← Category.assoc,f,
          Category.id_comp]
    have d {Φ Ψ Ω : CellType G V} (a : InverseSystem.Hom (system E (S := S) Φ)
        (system E (S := S) Ψ))
        (b : InverseSystem.Hom (system E (S := S) Ψ) (system E (S := S) Ω))
        (f : ∀ X : Total E (S := S), a.app X ≫ b.app X = 0)
        (x : (system E (S := S) Ω).Colim (coefficient B j)) :
        a.colim _ (b.colim _ x) = 0 := by
      induction x using AddCommGroup.DirectLimit.induction_on with
      | ih X y =>
        rw [InverseSystem.Hom.colim_of,InverseSystem.Hom.colim_of,← Category.assoc,f,
          zero_comp,map_zero]
    have i₁ (X) : xP.app X ≫ rP.app X = 𝟙 _ := by
      change stab.map (ofHom (eP X)) ≫ stab.map (ofHom (pP X)) = 𝟙 (stab.obj _)
      refine (stab.map_comp _ _).symm.trans ((congrArg stab.map ?_).trans (stab.map_id _))
      rw [← ofHom_comp,idP,ofHom_id]
    have i₂ (X) : xQ.app X ≫ rQ.app X = 𝟙 _ := by
      change stab.map (ofHom (eQ X)) ≫ stab.map (ofHom (pQ X)) = 𝟙 (stab.obj _)
      refine (stab.map_comp _ _).symm.trans ((congrArg stab.map ?_).trans (stab.map_id _))
      rw [← ofHom_comp,idQ,ofHom_id]
    have z₁ (X) : xP.app X ≫ rQ.app X = 0 := by
      change stab.map (ofHom (eP X)) ≫ stab.map (ofHom (pQ X)) = 0
      rw [← Functor.map_comp,← ofHom_comp,zQP,ofHom_zero,Functor.map_zero]
    have z₂ (X) : xQ.app X ≫ rP.app X = 0 := by
      change stab.map (ofHom (eQ X)) ≫ stab.map (ofHom (pP X)) = 0
      rw [← Functor.map_comp,← ofHom_comp,zPQ,ofHom_zero,Functor.map_zero]
    refine Prod.ext ?_ ?_
    · change xP.colim _ (rP.colim _ z.1 + rQ.colim _ z.2) = z.1
      rw [map_add,c xP rP i₁,d xP rQ z₁,add_zero]
    · change xQ.colim _ (rP.colim _ z.1 + rQ.colim _ z.2) = z.2
      rw [map_add,d xQ rP z₂,c xQ rQ i₂,zero_add]

end Theory

end Bost.Simplicial
