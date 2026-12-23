module

public import Bost.KK.Orbit.Resolution
public import Bost.KK.Descent.Factorization.Product
public import Bost.Analytic.Approximation

@[expose] public noncomputable section

namespace Bost.KK.Orbit

open Analytic Analytic.Approximation MeyerNest CategoryTheory CategoryTheory.Limits

universe u v


variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {𝕜 : Type} [RCLike 𝕜] {A B W N : Obj.{u} 𝕜 G}

open Factorization

inductive FiniteStage : Obj.{u} 𝕜 G → Prop
  | zero : FiniteStage Obj.zero
  | orbit (X : Obj.{u} 𝕜 G) (U : CompactOpenStage G) : FiniteStage (stage X U)
  | pair {X Y} (h : FiniteStage X) (k : FiniteStage Y) : FiniteStage (prodObj X Y)
  | iso {X Y} (e : X ≅ Y) (h : FiniteStage X) : FiniteStage Y
  | cofiber {X Y Q : Obj.{u} 𝕜 G} (f : EquivHom X Y) (e : Q.susp ≅ KKCone.obj f)
      (h : FiniteStage X) (k : FiniteStage Y) : FiniteStage Q

def pair (X Y : Obj.{u} 𝕜 G) : Approximation.Pair X Y where
  obj := prodObj X Y
  l := ofHom (prodInl X Y)
  r := ofHom (prodInr X Y)
  desc f g := ofHom (prodFst X Y) ≫ f + ofHom (prodSnd X Y) ≫ g
  left f g := by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, prod_inl_fst, prod_inl_snd,
      Category.id_comp, zero_comp, add_zero]
  right f g := by
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, prod_inr_fst, prod_inr_snd,
      Category.id_comp, zero_comp, zero_add]

theorem finite_replace (A : Obj.{u} 𝕜 G) (F : Finset (CompactOpenStage G)) :
    ∃ (X : Obj.{u} 𝕜 G) (p : X ⟶ A), FiniteStage X ∧
      ∀ i ∈ F, IsSplitEpi ((restrictions i).map p) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨Obj.zero,0,FiniteStage.zero,fun i hi => (Finset.notMem_empty i hi).elim⟩
  | insert i F _ ih =>
    obtain ⟨X,p,hX,hp⟩ := ih
    let J := pair (stage A i) X
    let q := J.desc (stageMap A i) p
    refine ⟨J.obj,q,FiniteStage.pair (.orbit _ _) hX,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with he|hm
    · subst t
      have h : IsSplitEpi ((restrictions i).map (stageMap A i)) :=
        split_subgroup (liftOpenSubgroup G i.val) A (K := acting i) le_rfl
      refine ⟨⟨⟨section_ ((restrictions i).map (stageMap A i)) ≫ (restrictions i).map J.l,?_⟩⟩⟩
      unfold q
      rw [Category.assoc, ← Functor.map_comp, J.left, IsSplitEpi.id]
    · have := hp t hm
      refine ⟨⟨⟨section_ ((restrictions t).map p) ≫ (restrictions t).map J.r,?_⟩⟩⟩
      unfold q
      rw [Category.assoc, ← Functor.map_comp, J.right, IsSplitEpi.id]

def rank (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] : CompactOpenStage G → ℕ :=
  (Countable.exists_injective_nat (CompactOpenStage G)).choose

theorem initial_stage (A : Obj.{u} 𝕜 G) (n : ℕ) :
    Nonempty (Stage restrictions (rank G) FiniteStage A n) := by
  classical
  have hinj : Function.Injective (rank G) :=
    (Countable.exists_injective_nat (CompactOpenStage G)).choose_spec
  have ht : Set.Finite {i | rank G i ≤ n} := (Set.finite_Iic n).preimage hinj.injOn
  obtain ⟨X,p,hX,hp⟩ := finite_replace A ht.toFinset
  have h : ∀ i, rank G i ≤ n → IsSplitEpi ((restrictions i).map p) :=
    fun i hi => hp i (ht.mem_toFinset.mpr hi)
  let s := fun i => if hi : rank G i ≤ n then
      let := h i hi
      section_ ((restrictions i).map p) else 0
  refine ⟨⟨X,hX,p,s,?_⟩⟩
  intro i hi
  dsimp only [s]
  rw [dite_eq_left hi]
  have := h i hi
  exact IsSplitEpi.id _

def finitePresentation :
    Approximation.Presentation (restrictions.{u} (G := G) (𝕜 := 𝕜)) (rank G) FiniteStage where
  replace A n := Classical.choice (initial_stage A n)
  kernel f := by
    obtain ⟨K,u,hu,hk⟩ := KKCone.relative_kernel f
    exact ⟨K,u,hu,fun i a ha => hk (acting i) a ha⟩
  cofiber := by
    intro E X q hE hX
    obtain ⟨r⟩ := nonempty_skandalisFactorization q
    let B := suspension.objPreimage (KKCone.obj r.η)
    let e : B.susp ≅ KKCone.obj r.η := suspension.objObjPreimageIso _
    have ht := FiniteStage.iso (X := E) ⟨r.inv,ofHom r.θ,r.inv_hom,r.hom_inv⟩ hE
    obtain ⟨v,hv,hl,-⟩ := KKCone.relative_cofiber q r B e
    exact ⟨B,v,FiniteStage.cofiber r.η e ht hX,hv,hl⟩
  pair := pair
  closed h k := FiniteStage.pair h k

end Bost.KK.Orbit
