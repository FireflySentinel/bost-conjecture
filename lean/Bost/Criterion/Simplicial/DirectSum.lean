module

public import Bost.Criterion.Simplicial.Induction
public import Mathlib.Algebra.DirectSum.Basic

@[expose] public noncomputable section

open scoped Classical DirectSum

namespace Bost.Simplicial

universe v w

theorem directSum_exact {ι : Type} {A B C : ι → Type w} [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)] (f : ∀ i, A i →+ B i)
    (g : ∀ i, B i →+ C i) (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.map f) (DirectSum.map g) := by
  intro y
  constructor
  · intro hy
    have hk (i : ι) : ∃ x : A i, f i x = y i := by
      refine (h i (y i)).mp ?_
      have k := congrArg (fun z : ⨁ i, C i => z i) hy
      simpa only [DirectSum.map_apply,DirectSum.zero_apply] using k
    choose x hx using hk
    refine ⟨∑ i ∈ y.support,DirectSum.of A i (x i),?_⟩
    calc DirectSum.map f (∑ i ∈ y.support,DirectSum.of A i (x i))
        = ∑ i ∈ y.support,DirectSum.of B i (y i) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [DirectSum.map_of,hx]
      _ = y := DirectSum.sum_support_of y
  · rintro ⟨x,rfl⟩
    refine DFinsupp.ext fun i => ?_
    change (DirectSum.map g (DirectSum.map f x)) i = 0
    rw [DirectSum.map_apply,DirectSum.map_apply]
    exact (h i).apply_apply_eq_zero _

variable {G : Type v} {V : Type} [Group G] [MulAction G V] {ι : Type}

def sumTheory (H : ι → SkeletalTheory.{v,w} G V) : SkeletalTheory.{v,w} G V where
  total K j := ⨁ i, (H i).total K j
  cells P j := ⨁ i, (H i).cells P j
  totalGroup _ _ := inferInstance
  cellsGroup _ _ := inferInstance
  incl K n j := DirectSum.map fun i => (H i).incl K n j
  res K n j := DirectSum.map fun i => (H i).res K n j
  bd K n j := DirectSum.map fun i => (H i).bd K n j
  exact_incl K n j := directSum_exact _ _ fun i => (H i).exact_incl K n j
  exact_res K n j := directSum_exact _ _ fun i => (H i).exact_res K n j
  exact_bd K n j := directSum_exact _ _ fun i => (H i).exact_bd K n j
  total_empty K j h := ⟨fun a b => DFinsupp.ext fun i => by
    have := (H i).total_empty K j h
    exact Subsingleton.elim _ _⟩
  cells_empty j := ⟨fun a b => DFinsupp.ext fun i => by
    have := (H i).cells_empty j
    exact Subsingleton.elim _ _⟩
  split n P Q cP cQ hd hP hQ j :=
    { toFun := fun x =>
        (DirectSum.map (fun i => (AddMonoidHom.fst _ _).comp
            ((H i).split n P Q cP cQ hd hP hQ j).toAddMonoidHom) x,
          DirectSum.map (fun i => (AddMonoidHom.snd _ _).comp
            ((H i).split n P Q cP cQ hd hP hQ j).toAddMonoidHom) x)
      invFun := fun z =>
        DirectSum.map (fun i => ((H i).split n P Q cP cQ hd hP hQ j).symm.toAddMonoidHom.comp
            (AddMonoidHom.inl _ _)) z.1 +
          DirectSum.map (fun i => ((H i).split n P Q cP cQ hd hP hQ j).symm.toAddMonoidHom.comp
            (AddMonoidHom.inr _ _)) z.2
      left_inv := fun x => DFinsupp.ext fun i => by
        change ((H i).split n P Q cP cQ hd hP hQ j).symm
            ((((H i).split n P Q cP cQ hd hP hQ j) (x i)).1,0) +
          ((H i).split n P Q cP cQ hd hP hQ j).symm
            (0,(((H i).split n P Q cP cQ hd hP hQ j) (x i)).2) = x i
        rw [← map_add,Prod.mk_add_mk,add_zero,zero_add,Prod.mk.eta,AddEquiv.symm_apply_apply]
      right_inv := fun z => by
        refine Prod.ext (DFinsupp.ext fun i => ?_) (DFinsupp.ext fun i => ?_)
        · change (((H i).split n P Q cP cQ hd hP hQ j)
              (((H i).split n P Q cP cQ hd hP hQ j).symm (z.1 i,0) +
                ((H i).split n P Q cP cQ hd hP hQ j).symm (0,z.2 i))).1 = z.1 i
          rw [map_add,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
          exact add_zero _
        · change (((H i).split n P Q cP cQ hd hP hQ j)
              (((H i).split n P Q cP cQ hd hP hQ j).symm (z.1 i,0) +
                ((H i).split n P Q cP cQ hd hP hQ j).symm (0,z.2 i))).2 = z.2 i
          rw [map_add,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]
          exact zero_add _
      map_add' := fun a b => Prod.ext (map_add _ a b) (map_add _ a b) }

def sumTransformation (H : ι → SkeletalTheory.{v,w} G V) (H' : SkeletalTheory.{v,w} G V)
    (η : ∀ i, SkeletalTransformation (H i) H') : SkeletalTransformation (sumTheory H) H' where
  total K j := DirectSum.toAddMonoid fun i => (η i).total K j
  cells P j := DirectSum.toAddMonoid fun i => (η i).cells P j
  incl_comm K n j x := by
    refine DFunLike.congr_fun (show (DirectSum.toAddMonoid fun i => (η i).total _ j).comp
        (DirectSum.map fun i => (H i).incl K n j) =
      (H'.incl K n j).comp (DirectSum.toAddMonoid fun i => (η i).total _ j) from
        DirectSum.addHom_ext fun i y => ?_) x
    simp only [AddMonoidHom.comp_apply,DirectSum.map_of,DirectSum.toAddMonoid_of]
    exact (η i).incl_comm K n j y
  res_comm K n j x := by
    refine DFunLike.congr_fun (show (DirectSum.toAddMonoid fun i => (η i).cells _ j).comp
        (DirectSum.map fun i => (H i).res K n j) =
      (H'.res K n j).comp (DirectSum.toAddMonoid fun i => (η i).total _ j) from
        DirectSum.addHom_ext fun i y => ?_) x
    simp only [AddMonoidHom.comp_apply,DirectSum.map_of,DirectSum.toAddMonoid_of]
    exact (η i).res_comm K n j y
  bd_comm K n j x := by
    refine DFunLike.congr_fun (show (DirectSum.toAddMonoid fun i => (η i).total _ (j+1)).comp
        (DirectSum.map fun i => (H i).bd K n j) =
      (H'.bd K n j).comp (DirectSum.toAddMonoid fun i => (η i).cells _ j) from
        DirectSum.addHom_ext fun i y => ?_) x
    simp only [AddMonoidHom.comp_apply,DirectSum.map_of,DirectSum.toAddMonoid_of]
    exact (η i).bd_comm K n j y
  split_comm n P Q cP cQ hd hP hQ j x := by
    let a := (DirectSum.toAddMonoid fun i => (η i).cells (P ∪ Q) j)
    let b := H'.split n P Q cP cQ hd hP hQ j
    let c := DirectSum.map fun i => (AddMonoidHom.fst _ _).comp
      ((H i).split n P Q cP cQ hd hP hQ j).toAddMonoidHom
    let d := DirectSum.map fun i => (AddMonoidHom.snd _ _).comp
      ((H i).split n P Q cP cQ hd hP hQ j).toAddMonoidHom
    refine DFunLike.congr_fun (show b.toAddMonoidHom.comp a =
      AddMonoidHom.prod ((DirectSum.toAddMonoid fun i => (η i).cells P j).comp c)
        ((DirectSum.toAddMonoid fun i => (η i).cells Q j).comp d) from
          DirectSum.addHom_ext fun i y => ?_) x
    simp only [a,b,c,d,AddMonoidHom.comp_apply,AddMonoidHom.prod_apply,DirectSum.map_of,
      DirectSum.toAddMonoid_of]
    exact (η i).split_comm n P Q cP cQ hd hP hQ j y

end Bost.Simplicial
