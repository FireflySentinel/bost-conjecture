module

public import Bost.MeyerNest.ClosedInductionHom
public import Bost.MeyerNest.CoproductTails
public import Bost.MeyerNest.KKCone.Basic

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Set Topology
open scoped BoundedContinuousFunction Classical ENNReal

namespace Bost.MeyerNest.ClosedInduction

open KK Lafforgue.Dirac LocallyCompact

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  (K : Subgroup G) [IsClosed (K : Set G)]
  {ι : Type} [Countable ι] (X : ι → Obj.{max u v} ℂ K)

abbrev coordinate (i : ι) : EquivHom ((Coproduct.obj.{max u v, v} X).ind.{u,v} K) ((X i).ind.{u,v} K) :=
  indHom.{u,v} K (Coproduct.πHom.{max u v, v} X i)

theorem coordinate_tail (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, ∀ i ∉ s, ‖(coordinate K X i).toHom a‖ < ε := by
  obtain ⟨L,hL,hsmall⟩ := a.vanishes (ε/2) (half_pos hε)
  obtain ⟨M,hM,hLM⟩ := exists_isCompact_image_superset K hL
  obtain ⟨s,hs⟩ := exists_uniform_finite_tail (hM.image a.val.continuous) (half_pos hε)
  refine ⟨s,fun i hi => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro g
  change ‖(a.val g).val i‖ ≤ ε/2
  by_cases hg : (g : G ⧸ K) ∈ L
  · obtain ⟨z,hz,hzg⟩ := hLM hg
    obtain ⟨k,rfl⟩ : ∃ k : K, g = z*k :=
      ⟨⟨z⁻¹*g,QuotientGroup.eq.mp hzg⟩,by simp⟩
    rw [a.apply_mul]
    change ‖(X i).alg.action k⁻¹ ((a.val z).val i)‖ ≤ ε/2
    rw [IsometricAction.norm_apply]
    exact (hs _ ⟨z,hz,rfl⟩ i hi).le
  · exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (a.val g).val i).trans (hsmall g hg).le

def sumInduced (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) : (Coproduct.obj.{max u v, v} (fun i => (X i).ind.{u,v} K)).alg.carrier := by
  let y : lp (fun i => ((X i).ind.{u,v} K).alg.carrier) ∞ :=
    ⟨fun i => (coordinate K X i).toHom a,
      memℓp_infty_iff.mpr ⟨‖a‖,by
        rintro _ ⟨i,rfl⟩
        exact (coordinate K X i).norm_le a⟩⟩
  refine ⟨y,mem_c0_of_finite_tails y (fun ε hε => ?_)⟩
  exact coordinate_tail K X a hε

@[simp] theorem sumInduced_apply (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) (i : ι) (g : G) :
    ((sumInduced K X a).val i).val g = (a.val g).val i := rfl

theorem sumInduced_smul (c : ℂ) (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) : sumInduced K X (c • a) = c • sumInduced K X a := by
  apply Subtype.ext
  apply lp.ext
  funext i
  change (coordinate K X i).toHom (c • a) = c • (coordinate K X i).toHom a
  exact map_smul (coordinate K X i).toHom c a

def coproductLift {H : Type v} [Group H] [TopologicalSpace H] {κ : Type} [Countable κ]
    {A : Obj.{max u v} ℂ H} (Z : κ → Obj.{max u v} ℂ H) (f : ∀ i, EquivHom A (Z i))
    (y : A.alg.carrier → (Coproduct.obj.{max u v, v} Z).alg.carrier)
    (hy : ∀ a i, (Coproduct.πHom.{max u v, v} Z i).toHom (y a) = (f i).toHom a) : EquivHom A (Coproduct.obj.{max u v, v} Z) := by
  have hext (x x' : (Coproduct.obj.{max u v, v} Z).alg.carrier)
      (h : ∀ i, (Coproduct.πHom.{max u v, v} Z i).toHom x = (Coproduct.πHom.{max u v, v} Z i).toHom x') :
      x = x' := Subtype.ext (lp.ext (funext h))
  refine ⟨{ toFun := y
            map_zero' := hext _ _ fun i => by rw [hy, map_zero, map_zero]
            map_add' := fun a b => hext _ _ fun i => by rw [hy, map_add, map_add, hy, hy]
            map_mul' := fun a b => hext _ _ fun i => by rw [hy, map_mul, map_mul, hy, hy]
            map_smul' := fun c a => hext _ _ fun i => by
              rw [hy, map_smul, map_smul, hy]
              rfl
            map_star' := fun a => hext _ _ fun i => by rw [hy, map_star, map_star, hy] },
    fun g a => hext _ _ fun i => ?_⟩
  change (Coproduct.πHom.{max u v, v} Z i).toHom (y (A.alg.action g a)) =
    (Coproduct.πHom.{max u v, v} Z i).toHom ((Coproduct.obj.{max u v, v} Z).alg.action g (y a))
  rw [hy, (Coproduct.πHom.{max u v, v} Z i).equivariant, hy, (f i).equivariant]

def sumInducedHom : EquivHom ((Coproduct.obj.{max u v, v} X).ind.{u,v} K) (Coproduct.obj.{max u v, v} (fun i => (X i).ind.{u,v} K)) :=
  coproductLift.{u,v} (fun i => (X i).ind.{u,v} K) (coordinate K X) (sumInduced K X) (fun _ _ => rfl)

theorem norm_le_of_coordinate_le (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i, ‖(coordinate K X i).toHom a‖ ≤ t) : ‖a‖ ≤ t := by
  apply (BoundedContinuousFunction.norm_le ht).mpr
  intro g
  apply lp.norm_le_of_forall_le ht
  intro i
  exact (((coordinate K X i).toHom a).norm_apply_le g).trans (h i)

theorem sumInduced_norm (a : ((Coproduct.obj.{max u v, v} X).ind.{u,v} K).alg.carrier) : ‖sumInduced K X a‖ = ‖a‖ :=
  le_antisymm ((sumInducedHom K X).norm_le a)
    (norm_le_of_coordinate_le K X a (norm_nonneg _) fun i =>
      (Coproduct.πHom.{max u v, v} (fun i => (X i).ind.{u,v} K) i).norm_le (sumInduced K X a))

theorem sumInduced_single (i : ι) (a : ((X i).ind.{u,v} K).alg.carrier) :
    sumInduced K X ((indHom.{u,v} K (Coproduct.ιHom.{max u v, v} X i)).toHom a) =
      (Coproduct.ιHom.{max u v, v} (fun i => (X i).ind.{u,v} K) i).toHom a := by
  apply Subtype.ext
  apply lp.ext
  funext j
  apply Subtype.ext
  apply BoundedContinuousFunction.ext
  intro g
  by_cases h : j = i
  · subst j
    change (lp.single ∞ i ((show Induced K (X i).alg.action from a).val g) : lp (fun j => (X j).alg.carrier) ∞) i =
      ((lp.single ∞ i (show Induced K (X i).alg.action from a) : lp (fun j => Induced K (X j).alg.action) ∞) i).val g
    rw [lp.single_apply_self,lp.single_apply_self]
  · change (lp.single ∞ i ((show Induced K (X i).alg.action from a).val g) : lp (fun j => (X j).alg.carrier) ∞) j =
      ((lp.single ∞ i (show Induced K (X i).alg.action from a) : lp (fun j => Induced K (X j).alg.action) ∞) j).val g
    rw [lp.single_apply_ne _ _ _ h,lp.single_apply_ne _ _ _ h]
    rfl

theorem sumInduced_bijective : Function.Bijective (sumInducedHom K X).toHom := by
  let F := (sumInducedHom K X).toHom
  have hF : Isometry F := AddMonoidHomClass.isometry_of_norm F (sumInduced_norm K X)
  refine ⟨hF.injective,?_⟩
  have hclosed := hF.isClosedEmbedding.isClosed_range
  intro y
  apply closure_minimal _ hclosed (dense_iUnion_c0CoefficientStage y)
  intro b hb
  obtain ⟨s,hs⟩ := mem_iUnion.mp hb
  let a := ∑ i ∈ s, (indHom.{u,v} K (Coproduct.ιHom.{max u v, v} X i)).toHom (b.val i)
  refine ⟨a,?_⟩
  calc
    F a = ∑ i ∈ s, F ((indHom.{u,v} K (Coproduct.ιHom.{max u v, v} X i)).toHom (b.val i)) := by
      dsimp [a]
      rw [map_sum]
    _ = ∑ i ∈ s, (Coproduct.ιHom.{max u v, v} (fun i => (X i).ind.{u,v} K) i).toHom (b.val i) :=
      Finset.sum_congr rfl (fun i _ => sumInduced_single K X i _)
    _ = b := (c0CoefficientStage_eq_sum b hs).symm

def sumInducedIso : (Coproduct.obj.{max u v, v} X).ind.{u,v} K ≅ Coproduct.obj.{max u v, v} (fun i => (X i).ind.{u,v} K) :=
  KKCone.isoOfBijective (sumInducedHom K X) (sumInduced_bijective K X)

theorem sumInducedι (i : ι) :
    (indHom.{u,v} K (Coproduct.ιHom.{max u v, v} X i)).comp (sumInducedHom K X) = Coproduct.ιHom.{max u v, v} (fun i => (X i).ind.{u,v} K) i :=
  EquivHom.ext (sumInduced_single K X i)

end Bost.MeyerNest.ClosedInduction
